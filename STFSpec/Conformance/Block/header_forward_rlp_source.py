#!/usr/bin/env python3
"""Produce the forward header RLP vectors from a supplied pinned EELS clone.

From the repository root, compare with the committed vectors:
  uv run --no-project --python 3.12 python -B \
    STFSpec/Conformance/Block/header_forward_rlp_source.py --eels EELS --check

Give --write instead of --check to write header_forward_rlp_vectors.json. Then update
FORWARD_VECTORS_SHA256 in header_carrier_cases.py. Give --report REPORT.json to keep the
complete child streams and the source and runtime identities.

EELS must be a clean checkout of reference.toml's release commit with its frozen installed
.venv (uv sync --frozen --no-dev). This driver never installs packages or writes to EELS.
It invokes EELS/.venv/bin/python -I -B directly, normally and with -O, and requires
byte-identical observations from both modes. Each worker uses the shared source-only
import policy. The driver checks that this policy compiled both header modules and
ethereum_rlp from the files that the worker reports, and that the header files are the
pinned clone's files. Each worker checks the installed versions and RECORD integrity of
the pinned Python dependencies, against reference.toml and uv.lock. It does not
authenticate an independently downloaded wheel.

Each worker builds the typed inputs below as the Amsterdam and bpo5 Header dataclasses,
in their field order and through their field types, so a value outside a field type fails.
It encodes each header with ethereum_rlp. The file records the clone commit and the
installed ethereum-rlp version that the workers read. The vectors check encoding only.
Header validation, hashing and execution are outside them.
"""

import argparse
import base64
import contextlib
import csv
import dataclasses
import hashlib
import importlib.metadata
import importlib.util
import inspect
import io
import json
from pathlib import Path
import subprocess
import sys
import time
import tomllib
import typing

ROOT = Path(__file__).resolve().parents[3]
HERE = Path(__file__).resolve().parent
VECTORS = HERE / "header_forward_rlp_vectors.json"
POLICY_SPEC = importlib.util.spec_from_file_location(
    "account_source_import_policy", ROOT / "STFSpec/Conformance/State/pre_state_account_source.py")
SOURCE_POLICY = importlib.util.module_from_spec(POLICY_SPEC)
exec(compile(Path(POLICY_SPEC.origin).read_bytes(), POLICY_SPEC.origin, "exec"),
     SOURCE_POLICY.__dict__)
install_source_only_imports = SOURCE_POLICY.install_source_only_imports
SOURCE_FILES = ["src/ethereum/forks/amsterdam/blocks.py", "src/ethereum/forks/bpo5/blocks.py",
                "uv.lock"]
OBSERVATION_KEYS = {"case", "variant", "wire"}
# The imported modules in imported_files order. The first two are the SOURCE_FILES.
SOURCE_MODULES = ["ethereum.forks.amsterdam.blocks", "ethereum.forks.bpo5.blocks",
                  "ethereum_rlp"]


def word(value):
    return value.to_bytes(32, "big").hex()


# The 21 fields common to both headers, then the two Amsterdam additions.
COMMON = [word(9), word(1), "02" * 20, word(0x400), word(3), word(4), "00" * 256,
          0, 0, 15_000_000, 0, 1000, b"source-check".hex(), word(5), "00" * 8, 7,
          word(8), 0, 0, word(9), word(10)]
AMSTERDAM = [word(11), 2000]
# Each change names its field position and the EELS field name that the worker checks.
EXTRA_DATA = (12, "extra_data", "22" * 33)
CASES = [
    ("current-valid", "amsterdam", []),
    ("current-extra_data-count-33", "amsterdam", [EXTRA_DATA]),
    ("current-slot_number-cap-8", "amsterdam", [(22, "slot_number", 2**64 - 1)]),
    ("previous-valid", "bpo5", []),
    ("previous-extra_data-count-33", "bpo5", [EXTRA_DATA]),
    ("previous-gas_limit-cap-96", "bpo5", [(9, "gas_limit", 2**768 - 1)]),
]


def catalogue():
    """Return the typed inputs in output order, with the fields that each case changes."""
    rows = []
    for case, variant, changes in CASES:
        values = COMMON + AMSTERDAM if variant == "amsterdam" else list(COMMON)
        for position, _, value in changes:
            values[position] = value
        rows.append({"case": case, "variant": variant, "values": values,
                     "changes": [[position, name] for position, name, _ in changes]})
    return rows


def file_identity(path):
    path = Path(path)
    data = path.read_bytes()
    return {"path": str(path), "size": len(data), "sha256": hashlib.sha256(data).hexdigest()}


def reject_constant(token):
    raise ValueError("non-finite JSON number: " + token)


def unique_object(pairs):
    keys = [key for key, _ in pairs]
    if len(keys) != len(set(keys)):
        raise ValueError("duplicate JSON key")
    return dict(pairs)


def decode(data):
    return json.loads(data.decode("utf-8"), parse_constant=reject_constant,
                      object_pairs_hook=unique_object)


def parse_observations(data):
    """Require one canonical lowercase-hex wire per catalogue case, in catalogue order."""
    if type(data) is not bytes or len(data) > 2**16 or not data.endswith(b"\n"):
        raise ValueError("invalid or oversized source stream")
    lines = data[:-1].split(b"\n")
    expected = catalogue()
    if len(lines) != len(expected):
        raise ValueError("wrong source row count")
    rows = []
    for line, case in zip(lines, expected, strict=True):
        row = decode(line)
        if type(row) is not dict or row.keys() != OBSERVATION_KEYS:
            raise ValueError("wrong source row fields")
        if [row["case"], row["variant"]] != [case["case"], case["variant"]]:
            raise ValueError("source row order differs")
        wire = row["wire"]
        if (type(wire) is not str or not wire or len(wire) % 2 or
                any(char not in "0123456789abcdef" for char in wire)):
            raise ValueError("source wire is not lowercase hex")
        rows.append(row)
    return rows


def document(commit, rlp_version, observations):
    """Render the committed vectors file from the catalogue and the source wires."""
    vectors = [{"case": case["case"], "variant": case["variant"], "values": case["values"],
                "wire": row["wire"]}
               for case, row in zip(catalogue(), observations, strict=True)]
    data = {"sourceCommit": commit, "rlpVersion": rlp_version, "vectors": vectors}
    return (json.dumps(data, indent=2) + "\n").encode()


def authenticate(eels, policy):
    """Run inside the supplied source interpreter and report the actual imported bytes."""
    import ethereum.forks.amsterdam.blocks as amsterdam
    import ethereum.forks.bpo5.blocks as bpo5
    import ethereum_rlp

    if not Path(sys.executable).samefile(eels / ".venv/bin/python"):
        raise ValueError("wrong source interpreter")
    for module, relative in zip([amsterdam, bpo5], SOURCE_FILES[:2], strict=True):
        if Path(inspect.getfile(module)).resolve() != (eels / relative).resolve():
            raise ValueError("source import is outside the supplied clone")
    rlp = importlib.metadata.distribution("ethereum-rlp")
    if not Path(inspect.getfile(ethereum_rlp)).resolve().is_relative_to(
            Path(rlp.locate_file("ethereum_rlp")).resolve()):
        raise ValueError("RLP import differs from the authenticated distribution")
    pin = tomllib.loads((ROOT / "reference.toml").read_text())
    lock = tomllib.loads((eels / "uv.lock").read_text())
    packages = {package["name"]: package for package in lock["package"]}
    dependencies = []
    for name, version in pin["release"]["python_dependencies"].items():
        distribution = importlib.metadata.distribution(name)
        if distribution.version != version or packages[name]["version"] != version:
            raise ValueError("installed/locked/pinned version mismatch: " + name)
        files = []
        for path, expected, size in csv.reader(io.StringIO(distribution.read_text("RECORD"))):
            if not expected:
                continue
            scheme, encoded = expected.split("=", 1)
            if scheme != "sha256":
                raise ValueError("unsupported RECORD hash")
            identity = file_identity(distribution.locate_file(path))
            actual = base64.urlsafe_b64encode(bytes.fromhex(identity["sha256"])).rstrip(b"=")
            if actual.decode() != encoded or identity["size"] != int(size):
                raise ValueError("installed RECORD integrity failure: " + path)
            files.append(identity)
        dependencies.append({"name": name, "version": version, "verified_files": files,
                             "locked_wheel_hashes": [wheel["hash"] for wheel in
                                                     packages[name].get("wheels", [])]})
    return {"executable": file_identity(sys.executable), "version": sys.version,
            "optimize": sys.flags.optimize, "isolated": sys.flags.isolated,
            "dont_write_bytecode": sys.dont_write_bytecode,
            "operation_source": (inspect.getsource(amsterdam.Header) +
                                 inspect.getsource(bpo5.Header)),
            "imported_files": [file_identity(Path(inspect.getfile(module)).resolve())
                               for module in [amsterdam, bpo5, ethereum_rlp]],
            "rlp_version": rlp.version,
            "uv_lock": file_identity(eels / "uv.lock"), "dependencies": dependencies,
            "source_loading": {"policy": "compile-source-without-bytecode-cache",
                               "compiled_sources": policy.compiled_sources},
            "limit": ("Installed integrity and pinned versions, "
                      "without downloaded-wheel provenance.")}


def probe():
    """Build each typed input through the source dataclass and print its RLP wire."""
    from ethereum.forks.amsterdam.blocks import Header as AmsterdamHeader
    from ethereum.forks.bpo5.blocks import Header as PreviousHeader
    from ethereum_rlp import rlp

    headers = {"amsterdam": AmsterdamHeader, "bpo5": PreviousHeader}
    for case in catalogue():
        header = headers[case["variant"]]
        fields = dataclasses.fields(header)
        for position, name in case["changes"]:
            if fields[position].name != name:
                raise ValueError("changed field position differs: " + case["case"])
        hints = typing.get_type_hints(header)
        arguments = []
        for field, value in zip(fields, case["values"], strict=True):
            kind = hints[field.name]
            if issubclass(kind, bytes) and type(value) is str:
                arguments.append(kind(bytes.fromhex(value)))
            elif not issubclass(kind, bytes) and type(value) is int:
                arguments.append(kind(value))
            else:
                raise ValueError("value differs from the field type: " + field.name)
        wire = rlp.encode(header(*arguments))
        print(json.dumps({"case": case["case"], "variant": case["variant"],
                          "wire": bytes(wire).hex()}, separators=(",", ":")))


def run_child(argv, report):
    started = time.time_ns()
    clock = time.monotonic()
    result = subprocess.run(argv, stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False)
    receipt = {"argv": [str(arg) for arg in argv], "cwd": str(Path.cwd()),
               "started_ns": started, "elapsed_seconds": time.monotonic() - clock,
               "returncode": result.returncode, "wait_consumed": True,
               "stdout": result.stdout.decode("utf-8", errors="backslashreplace"),
               "stderr": result.stderr.decode("utf-8", errors="backslashreplace"),
               "stdout_base64": base64.b64encode(result.stdout).decode("ascii"),
               "stderr_base64": base64.b64encode(result.stderr).decode("ascii"),
               "stdout_sha256": hashlib.sha256(result.stdout).hexdigest(),
               "stderr_sha256": hashlib.sha256(result.stderr).hexdigest()}
    report["executions"].append(receipt)
    if result.returncode:
        raise ValueError("child failed: " + str(argv))
    return result.stdout


def source_identity(eels, report):
    def git(*args):
        return run_child(["git", "--no-replace-objects", "-C", str(eels), *args], report).decode()
    pin = tomllib.loads((ROOT / "reference.toml").read_text())
    head = git("rev-parse", "HEAD").strip()
    if head != pin["release"]["commit"] or git("--no-optional-locks", "status", "--porcelain"):
        raise ValueError("source must be a clean checkout of the exact pin")
    for relative in SOURCE_FILES:
        committed = run_child(["git", "--no-replace-objects", "-C", str(eels),
                               "show", "HEAD:" + relative], report)
        if committed != (eels / relative).read_bytes():
            raise ValueError("source bytes differ from pinned Git object")
    return {"head": head, "files": [file_identity(eels / relative) for relative in SOURCE_FILES]}


def check_source_loading(auth, identity):
    """Require that the source-only policy compiled each imported module from its file."""
    loading, imported = auth["source_loading"], auth["imported_files"]
    if (type(loading) is not dict or
            loading.keys() != {"policy", "compiled_sources"} or
            loading["policy"] != "compile-source-without-bytecode-cache" or
            type(loading["compiled_sources"]) is not dict):
        raise ValueError("wrong source loading policy")
    if type(imported) is not list or len(imported) != len(SOURCE_MODULES):
        raise ValueError("wrong imported source files")
    for name, file in zip(SOURCE_MODULES, imported, strict=True):
        if loading["compiled_sources"].get(name) != file:
            raise ValueError("the source-only policy did not compile " + name)
    recorded = {entry["path"]: entry for entry in identity["files"]}
    for file in imported[:2]:
        if type(file) is not dict or recorded.get(file.get("path")) != file:
            raise ValueError("compiled source differs from the pinned clone")


def check_authentication(before, after, identity):
    """Keep runtime-mode checks strict and require unchanged authenticated inputs."""
    fields = {"executable", "version", "optimize", "isolated", "dont_write_bytecode",
              "operation_source", "imported_files", "rlp_version", "uv_lock", "dependencies",
              "source_loading", "limit"}
    for auth, mode in [(before, 0), (after, 1)]:
        if type(auth) is not dict or auth.keys() != fields:
            raise ValueError("wrong source authentication fields")
        flags = [auth["optimize"], auth["isolated"], auth["dont_write_bytecode"]]
        if [type(flag) for flag in flags] != [int, int, bool] or flags != [mode, 1, True]:
            raise ValueError("wrong runtime flags")
        check_source_loading(auth, identity)
    if ({key: val for key, val in before.items() if key != "optimize"} !=
            {key: val for key, val in after.items() if key != "optimize"}):
        raise ValueError("source authentication differs between Python modes")


def produce(eels, report):
    paths = [Path(__file__), ROOT / "STFSpec/Conformance/State/pre_state_account_source.py",
             ROOT / "reference.toml", eels / ".venv/bin/python"]
    report["inputs_before"] = [file_identity(path) for path in paths]
    report["source_before"] = source_identity(eels, report)
    executable = eels / ".venv/bin/python"
    script = Path(__file__).resolve()
    workers = []
    for flags in [[], ["-O"]]:
        worker = decode(run_child([executable, "-I", "-B", *flags, script,
                                   "--worker", "--eels", eels], report))
        if type(worker) is not dict or worker.keys() != {"authentication", "observations"}:
            raise ValueError("wrong authenticated probe envelope")
        workers.append(worker)
    normal, optimized = [worker["observations"].encode() for worker in workers]
    if normal != optimized:
        raise ValueError("source observations differ between Python modes")
    observations = parse_observations(normal)
    auth_before, auth_after = [worker["authentication"] for worker in workers]
    check_authentication(auth_before, auth_after, report["source_before"])
    report["source_after"] = source_identity(eels, report)
    report["inputs_after"] = [file_identity(path) for path in paths]
    if (report["source_before"] != report["source_after"] or
            report["inputs_before"] != report["inputs_after"]):
        raise ValueError("source or driver inputs changed during the run")
    report["authentication"] = auth_before
    return document(report["source_after"]["head"], auth_before["rlp_version"], observations)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--eels", type=Path)
    action = parser.add_mutually_exclusive_group()
    action.add_argument("--check", action="store_true",
                        help="compare with the committed vectors file")
    action.add_argument("--write", action="store_true",
                        help="write the committed vectors file")
    parser.add_argument("--report", type=Path)
    parser.add_argument("--worker", action="store_true", help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.eels is None:
        parser.error("--eels is required")
    if args.worker:
        policy = install_source_only_imports()
        observations = io.StringIO()
        with contextlib.redirect_stdout(observations):
            probe()
        print(json.dumps({"authentication": authenticate(args.eels.resolve(), policy),
                          "observations": observations.getvalue()}, separators=(",", ":")))
        return 0
    if not (args.check or args.write):
        parser.error("give --check or --write")
    eels = args.eels.resolve()
    destination = args.report.resolve() if args.report else None
    # Keep the source clone and the conformance sources read-only for the report.
    if destination is not None and (destination.is_relative_to(eels) or
                                    destination.is_relative_to(ROOT / "STFSpec") or
                                    destination == ROOT / "reference.toml"):
        parser.error("report must be outside EELS and the conformance sources")
    report = {"status": "FAILED", "executions": []}
    try:
        produced = produce(eels, report)
        if args.check and produced != VECTORS.read_bytes():
            raise ValueError("committed forward RLP vectors differ from the pinned source")
        if args.write:
            VECTORS.write_bytes(produced)
        report.update(status="PASS", cases=len(CASES), source_modes_byte_equal=True,
                      vectors=file_identity(VECTORS))
    except Exception as error:
        report["error"] = type(error).__name__ + ": " + str(error)
        raise
    finally:
        if destination is not None:
            destination.write_text(json.dumps(report, indent=2) + "\n")
    verb = "match" if args.check else "written"
    print("PASS header forward RLP source:", len(CASES), "vectors", verb,
          "from normal and -O workers")
    return 0


if __name__ == "__main__":
    sys.exit(main())
