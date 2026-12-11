#!/usr/bin/env python3
"""Bounded forward header RLP producer regressions without an EELS installation.

The committed wires stand in for the source observations. The
header_forward_rlp_source.py --eels command produces them through authenticated workers.
"""

import copy
import importlib.util
import json
from pathlib import Path
import unittest

ROOT = Path(__file__).resolve().parents[1]
SPEC = importlib.util.spec_from_file_location(
    "header_forward_rlp_source", ROOT / "STFSpec/Conformance/Block/header_forward_rlp_source.py")
SOURCE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(SOURCE)
COMMITTED = SOURCE.VECTORS.read_bytes()


def rows():
    return [{"case": vector["case"], "variant": vector["variant"], "wire": vector["wire"]}
            for vector in json.loads(COMMITTED)["vectors"]]


def stream(observations):
    return b"".join(json.dumps(row, separators=(",", ":")).encode() + b"\n"
                    for row in observations)


def authentication(mode):
    return {"executable": {"sha256": "same interpreter"}, "version": "same version",
            "optimize": mode, "isolated": 1, "dont_write_bytecode": True,
            "operation_source": "same pinned headers", "imported_files": ["same files"],
            "rlp_version": "0.1.6", "uv_lock": "same lock",
            "dependencies": ["same installed bytes"],
            "source_loading": {"policy": "compile-source-without-bytecode-cache",
                               "compiled_sources": {"module": {"sha256": "same source"}}},
            "limit": "same"}


class ProducerTests(unittest.TestCase):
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
                        b" " * (2**16 + 1), "text"]:
            with self.assertRaises((ValueError, UnicodeError)):
                SOURCE.parse_observations(invalid)

    def test_fields_and_wire_text(self):
        for change in [lambda row: row.pop("wire"), lambda row: row.update(extra=0),
                       lambda row: row.update(variant="bpo5"),
                       lambda row: row.update(wire=row["wire"].upper()),
                       lambda row: row.update(wire=row["wire"][:-1]),
                       lambda row: row.update(wire=""), lambda row: row.update(wire=1)]:
            changed = copy.deepcopy(rows())
            change(changed[0])
            with self.assertRaises(ValueError):
                SOURCE.parse_observations(stream(changed))
        data = stream(rows())
        for invalid in [data.replace(b'"case":', b'"case":"x","case":', 1),
                        data.replace(b'"wire":"', b'"wire":NaN,"x":"', 1)]:
            with self.assertRaises(ValueError):
                SOURCE.parse_observations(invalid)

    def test_actual_modes_and_unchanged_identity(self):
        SOURCE.check_authentication(authentication(0), authentication(1))
        for key in authentication(1):
            changed = authentication(1)
            changed[key] = "changed"
            with self.assertRaises(ValueError):
                SOURCE.check_authentication(authentication(0), changed)
        for key, value in [("optimize", True), ("isolated", True),
                           ("dont_write_bytecode", 1)]:
            changed = authentication(1)
            changed[key] = value
            with self.assertRaises(ValueError):
                SOURCE.check_authentication(authentication(0), changed)


if __name__ == "__main__":
    unittest.main()
