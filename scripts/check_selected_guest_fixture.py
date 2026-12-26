#!/usr/bin/env -S uv run --no-project --python 3.12 python
# Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
"""Compare host and Lean extraction of a selected fixture from the pinned archive."""
import argparse
from contextlib import closing
import hashlib
import json
import pathlib
import re
import sys
import tarfile
import tempfile
import tomllib
from typing import Any

from fixture_archive import (FixtureError, archive_members, archive_name, authenticated_source,
                             hex_bytes, strict_json)
from verify_fixture_archive import (artifact_identity, expected_content, lean_session,
                                    request_lean_extraction, same_json_value, sorted_index)


ROOT = pathlib.Path(__file__).resolve().parents[1]
SELECTOR = ROOT / "scripts/fixtures/call_memory_expands_on_early_revert.json"


def read_selection(path: pathlib.Path) -> dict[str, Any]:
    """Read the exact identity and paired byte fingerprints."""
    selection = strict_json(path.read_bytes())
    if not isinstance(selection, dict) or selection.keys() != {
            "id", "inputSha256", "expectedSha256"}:
        raise FixtureError("selector requires id, inputSha256 and expectedSha256")
    identity = selection["id"]
    if not isinstance(identity, dict) or identity.keys() != {
            "file", "testId", "blockIndex", "infoHash"}:
        raise FixtureError("selector requires a complete fixture identity")
    file = identity["file"]
    if not isinstance(file, str) or not file.endswith(".json") or archive_name(file) != file:
        raise FixtureError("selector file must be an archive-relative JSON path")
    if not isinstance(identity["testId"], str):
        raise FixtureError("selector testId must be a string")
    index = identity["blockIndex"]
    if type(index) is not int or index < 0:
        raise FixtureError("selector blockIndex must be a natural number")
    if len(hex_bytes(identity["infoHash"], "selector infoHash")) != 32:
        raise FixtureError("selector infoHash must be 32 bytes")
    for key in ("inputSha256", "expectedSha256"):
        digest = selection[key]
        if not isinstance(digest, str) or not re.fullmatch(r"[0-9a-f]{64}", digest):
            raise FixtureError(f"selector {key} must be a lowercase SHA-256 digest")
    return selection


def select_record(records: list[dict[str, Any]], identity: dict[str, Any]) -> dict[str, Any]:
    """Select the unique record for the complete typed identity."""
    sorted_index([record["id"] for record in records])
    for record in records:
        if same_json_value(record["id"], identity):
            return record
    raise FixtureError("selected fixture identity is absent")


def check_selection(archive: pathlib.Path, fixtures: dict[str, Any], executable: pathlib.Path,
                    selection: dict[str, Any]) -> tuple[dict[str, Any], str]:
    """Authenticate and compare one fixture member, then check the selected pair."""
    name = selection["id"]["file"]
    with authenticated_source(archive, fixtures) as (source, archive_digest), \
            closing(archive_members(source)) as members:
        for member, raw in members:
            if member == name:
                break
        else:
            raise FixtureError(f"selected fixture member is absent: {name}")

    records = expected_content(name, raw, fixtures)
    with tempfile.TemporaryDirectory(prefix="stfspec-selected-fixture-") as directory, \
            lean_session(executable) as process:
        temporary = pathlib.Path(directory) / "fixture.json"
        temporary.write_bytes(raw)
        reply = strict_json(request_lean_extraction(process, name, temporary, content=True))
        if not same_json_value(reply, {"count": len(records), "records": records}):
            raise FixtureError(f"Lean identity/byte-content mismatch: {name}")

    record = select_record(records, selection["id"])
    for field in ("input", "expected"):
        data = hex_bytes(record[field], field)
        if hashlib.sha256(data).hexdigest() != selection[field + "Sha256"]:
            raise FixtureError(f"selected fixture {field} fingerprint mismatch")
    return record, archive_digest


def main() -> int:
    """Check a selector using the existing fixture-records protocol."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=pathlib.Path, help="pinned gzip tar archive")
    parser.add_argument("--lean-parser", required=True, type=pathlib.Path,
                        help="fixture-records executable")
    parser.add_argument("--selector", type=pathlib.Path, default=SELECTOR,
                        help="fixture selector JSON (default: early-revert CALL fixture)")
    args = parser.parse_args()
    try:
        selection = read_selection(args.selector)
        fixtures = tomllib.loads((ROOT / "reference.toml").read_text())["release"]["fixtures"]
        executable = args.lean_parser.resolve(strict=True)
        artifact = artifact_identity(executable, ROOT)
        record, archive_digest = check_selection(args.archive, fixtures, executable, selection)
    except (OSError, ValueError, tarfile.TarError) as error:
        print(f"selected guest fixture: {error}", file=sys.stderr)
        return 1
    print(json.dumps({**selection, "id": record["id"], "archiveSha256": archive_digest,
                      "leanParser": artifact}, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
