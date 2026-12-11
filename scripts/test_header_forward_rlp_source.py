#!/usr/bin/env python3
"""Bounded forward header RLP producer regressions without an EELS installation.

The committed wires stand in for the source observations. The
header_forward_rlp_source.py --eels command produces them through authenticated workers.
"""

import base64
import contextlib
import copy
import importlib.util
import io
import json
from pathlib import Path
import subprocess
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
SPEC = importlib.util.spec_from_file_location(
    "header_forward_rlp_source", ROOT / "STFSpec/Conformance/Block/header_forward_rlp_source.py")
SOURCE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(SOURCE)
COMMITTED = SOURCE.VECTORS.read_bytes()
CLONE = Path("supplied-clone").resolve()
FILES = [{"path": str(CLONE / relative), "size": 1, "sha256": "pinned " + relative}
         for relative in SOURCE.SOURCE_FILES[:2]]
FILES.append({"path": "/venv/ethereum_rlp/__init__.py", "size": 1, "sha256": "installed"})
IDENTITY = {"head": json.loads(COMMITTED)["sourceCommit"],
            "files": FILES[:2] + [{"path": str(CLONE / "uv.lock"), "size": 1,
                                   "sha256": "lock"}]}


def rows():
    return [{"case": vector["case"], "variant": vector["variant"], "wire": vector["wire"]}
            for vector in json.loads(COMMITTED)["vectors"]]


def stream(observations):
    return b"".join(json.dumps(row, separators=(",", ":")).encode() + b"\n"
                    for row in observations)


def authentication(mode):
    return {"executable": {"sha256": "same interpreter"}, "version": "same version",
            "optimize": mode, "isolated": 1, "dont_write_bytecode": True,
            "operation_source": "same pinned headers", "imported_files": copy.deepcopy(FILES),
            "rlp_version": json.loads(COMMITTED)["rlpVersion"], "uv_lock": "same lock",
            "dependencies": ["same installed bytes"],
            "source_loading": {"policy": "compile-source-without-bytecode-cache",
                               "compiled_sources": dict(zip(SOURCE.SOURCE_MODULES,
                                                            copy.deepcopy(FILES),
                                                            strict=True))},
            "limit": "same"}


def envelope(mode, observations=None):
    data = stream(rows() if observations is None else observations)
    return json.dumps({"authentication": authentication(mode),
                       "observations": data.decode()}).encode()


class ProducerTests(unittest.TestCase):
    def rejects(self, data, message=""):
        with self.assertRaisesRegex(ValueError, message):
            SOURCE.parse_observations(data)

    def test_catalogue_and_rendering_give_the_committed_file(self):
        committed = json.loads(COMMITTED)
        observations = SOURCE.parse_observations(stream(rows()))
        self.assertEqual(SOURCE.document(committed["sourceCommit"], committed["rlpVersion"],
                                         observations), COMMITTED)

    def test_changes_name_their_case_and_position(self):
        for case in SOURCE.catalogue():
            self.assertEqual(len(case["values"]), 23 if case["variant"] == "amsterdam" else 21)
            for position, name in case["changes"]:
                self.assertIn("-" + name + "-", case["case"])
                self.assertLess(position, len(case["values"]))

    def test_stream_count_order_and_framing(self):
        good = rows()
        for invalid in [stream(good[:-1]), stream(good + good[:1]), stream(good[::-1]),
                        stream(good)[:-1], stream(good) + b"\n", b"\xff" + stream(good)[1:],
                        "text"]:
            self.rejects(invalid)

    def test_size_bound_on_a_valid_padded_stream(self):
        padded = stream(rows()).replace(b'{"case"', b"{" + b" " * 2**16 + b'"case"', 1)
        self.assertEqual(json.loads(padded.split(b"\n")[0])["case"], "current-valid")
        self.rejects(padded, "oversized")

    def test_fields_and_wire_text(self):
        for change in [lambda row: row.pop("wire"), lambda row: row.update(extra=0),
                       lambda row: row.update(variant="bpo5"),
                       lambda row: row.update(wire=row["wire"].upper()),
                       lambda row: row.update(wire=row["wire"][:-1]),
                       lambda row: row.update(wire=""), lambda row: row.update(wire=1)]:
            changed = copy.deepcopy(rows())
            change(changed[0])
            self.rejects(stream(changed))
        self.rejects(stream(rows()).replace(b'"case":', b'"case":"x","case":', 1), "duplicate")

    def test_non_finite_wire(self):
        wire = ('"wire":"' + rows()[0]["wire"] + '"').encode()
        for token in [b"NaN", b"Infinity", b"-Infinity"]:
            self.rejects(stream(rows()).replace(wire, b'"wire":' + token, 1), "non-finite")


class AuthenticationTests(unittest.TestCase):
    def check(self, before, after):
        SOURCE.check_authentication(before, after, IDENTITY)

    def test_actual_modes_and_unchanged_identity(self):
        self.check(authentication(0), authentication(1))
        for key in authentication(1):
            changed = authentication(1)
            changed[key] = "changed"
            with self.assertRaises(ValueError):
                self.check(authentication(0), changed)
        for key, value in [("optimize", True), ("isolated", True),
                           ("dont_write_bytecode", 1)]:
            changed = authentication(1)
            changed[key] = value
            with self.assertRaises(ValueError):
                self.check(authentication(0), changed)

    def test_both_workers_in_one_mode(self):
        for mode in [0, 1]:
            with self.assertRaisesRegex(ValueError, "runtime flags"):
                self.check(authentication(mode), authentication(mode))

    def test_source_only_policy_compiled_each_import(self):
        def without_policy(auth):
            auth["source_loading"]["compiled_sources"] = {}

        def other_bytes(auth):
            auth["source_loading"]["compiled_sources"]["ethereum_rlp"]["sha256"] = "cached"

        def missing_header(auth):
            del auth["source_loading"]["compiled_sources"]["ethereum.forks.bpo5.blocks"]

        def other_policy(auth):
            auth["source_loading"]["policy"] = "bytecode-cache"

        def outside_clone(auth):
            for entry in (auth["imported_files"][0],
                          auth["source_loading"]["compiled_sources"][
                              "ethereum.forks.amsterdam.blocks"]):
                entry["path"] = "/elsewhere/blocks.py"

        for change in [without_policy, other_bytes, missing_header, other_policy,
                       outside_clone]:
            for mode in [0, 1]:
                auths = [authentication(0), authentication(1)]
                change(auths[mode])
                with self.assertRaisesRegex(ValueError, "policy|compile|pinned clone"):
                    self.check(*auths)

    def test_actual_worker_uses_the_shared_policy(self):
        calls = []
        policy = object()
        output = io.StringIO()

        def install_policy():
            calls.append("install")
            return policy

        def probe():
            calls.append("probe")
            print("observation")

        def authenticate(eels, installed_policy):
            calls.append("authenticate")
            self.assertEqual(eels, CLONE)
            self.assertIs(installed_policy, policy)
            return authentication(0)

        self.assertIs(SOURCE.install_source_only_imports,
                      SOURCE.SOURCE_POLICY.install_source_only_imports)
        with (patch.object(sys, "argv", ["driver", "--worker", "--eels", str(CLONE)]),
              patch.object(SOURCE, "install_source_only_imports", install_policy),
              patch.object(SOURCE, "probe", probe),
              patch.object(SOURCE, "authenticate", authenticate),
              contextlib.redirect_stdout(output)):
            self.assertEqual(SOURCE.main(), 0)
        self.assertEqual(calls, ["install", "probe", "authenticate"])
        self.assertEqual(json.loads(output.getvalue()),
                         {"authentication": authentication(0), "observations": "observation\n"})


class DriverTests(unittest.TestCase):
    def produce(self, *outputs):
        report = {"executions": []}
        with (patch.object(SOURCE, "file_identity", return_value={"same": "input"}),
              patch.object(SOURCE, "source_identity", return_value=IDENTITY),
              patch.object(SOURCE, "run_child", side_effect=list(outputs)) as child):
            return SOURCE.produce(CLONE, report), child, report

    def test_normal_then_optimized_workers(self):
        produced, child, report = self.produce(envelope(0), envelope(1))
        self.assertEqual(produced, COMMITTED)
        worker = [Path(SOURCE.__file__).resolve(), "--worker", "--eels", CLONE]
        executable = CLONE / ".venv/bin/python"
        self.assertEqual([call.args[0] for call in child.call_args_list],
                         [[executable, "-I", "-B", *worker],
                          [executable, "-I", "-B", "-O", *worker]])
        self.assertEqual(report["authentication"], authentication(0))

    def test_modes_must_give_the_same_observations(self):
        changed = rows()
        changed[-1]["wire"] = changed[-1]["wire"][:-2] + "00"
        with self.assertRaisesRegex(ValueError, "differ between Python modes"):
            self.produce(envelope(0), envelope(1, changed))

    def test_probe_without_authentication(self):
        with self.assertRaisesRegex(ValueError, "wrong authenticated probe envelope"):
            self.produce(b'{"observations":"row\\n"}', envelope(1))

    def test_wrong_pin_stops_before_imports(self):
        report = {"executions": []}
        with patch.object(SOURCE, "run_child", return_value=b"wrong head\n") as child:
            with self.assertRaisesRegex(ValueError, "exact pin"):
                SOURCE.source_identity(CLONE, report)
            self.assertEqual(child.call_count, 1)

    def test_dirty_checkout_stops_before_imports(self):
        report = {"executions": []}
        head = (IDENTITY["head"] + "\n").encode()
        with patch.object(SOURCE, "run_child", side_effect=[head, b" M src/x.py\n"]) as child:
            with self.assertRaisesRegex(ValueError, "exact pin"):
                SOURCE.source_identity(CLONE, report)
            self.assertEqual(child.call_count, 2)

    def test_failed_child_retains_original_wait_and_streams(self):
        report = {"executions": []}
        failed = subprocess.CompletedProcess(["probe"], 7, b"out", b"error")
        with patch.object(SOURCE.subprocess, "run", return_value=failed):
            with self.assertRaisesRegex(ValueError, "child failed"):
                SOURCE.run_child(["probe"], report)
        self.assertEqual(len(report["executions"]), 1)
        receipt = report["executions"][0]
        self.assertIs(receipt["wait_consumed"], True)
        self.assertEqual((receipt["returncode"], receipt["stdout"], receipt["stderr"]),
                         (7, "out", "error"))
        self.assertEqual(base64.b64decode(receipt["stdout_base64"]), b"out")
        self.assertEqual(base64.b64decode(receipt["stderr_base64"]), b"error")


if __name__ == "__main__":
    unittest.main()
