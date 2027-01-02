#!/usr/bin/env -S uv run --no-project --python 3.12 python
# Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
"""Pin and archive regressions using small synthetic fixtures; no downloads."""
from contextlib import redirect_stdout
import hashlib
import io
import json
import pathlib
import shutil
import subprocess
import sys
import tarfile
import tempfile
import tomllib
import unittest
from unittest.mock import patch

import check_reference
import fixture_archive
import verify_fixture_archive

ROOT = pathlib.Path(__file__).resolve().parents[1]
PIN = tomllib.loads((ROOT / "reference.toml").read_text())["release"]
FIXTURES = PIN["fixtures"]
PAIR = {"statelessInputBytes": "0x1501", "statelessOutputBytes": "0x" + "00" * 43}
INFO_HASH = "0x" + "17" * 32
AUTHENTICATED = ("fixtures: authenticated archive; 2 JSON files, 1 paired records, "
                 "1 distinct input fingerprints\n")


class ReferenceChecks(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="stfspec-reference-check-")
        self.addCleanup(self.temp.cleanup)
        self.root = pathlib.Path(self.temp.name)
        for name in ("reference.toml", "lean-toolchain", "STFSpecMathlib/lean-toolchain",
                     "STFSpecSecurity/lean-toolchain", "STFSpec/informal/CONTRACT.md",
                     "README.md", "scripts/gen_arch_diagram.py", "scripts/boundaries.toml",
                     "STFSpec/informal/contracts.toml"):
            target = self.root / name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / name, target)

    def run_checker(self, fetch=False):
        args = [sys.executable, str(ROOT / "scripts/check_reference.py"), "--root", str(self.root)]
        if fetch:
            args += ["--fetch", str(self.root)]
        return subprocess.run(args, capture_output=True, text=True)

    def check(self, diagnostic=None, fetch=False):
        result = self.run_checker(fetch)
        self.assertEqual(result.returncode, 0 if diagnostic is None else 1, result.stdout + result.stderr)
        if diagnostic:
            self.assertIn(diagnostic, result.stdout + result.stderr)

    def archive(self, entries=None, *, engine=False, records=1, distinct=1,
                index_hash=INFO_HASH):
        area = "blockchain_tests_engine" if engine else "blockchain_tests"
        fixture_format = "blockchain_test_engine" if engine else "blockchain_test"
        container = "engineNewPayloads" if engine else "blocks"
        name = f"{area}/for_amsterdam/frontier/test/case.json"
        members = [PAIR] if entries is None else entries
        fixture = {"case": {"_info": {"hash": INFO_HASH, "fixture-format": fixture_format},
                            "network": "Amsterdam", container: members}}
        index = {"test_count": 1, "test_cases": [
            {"id": "case", "json_path": name, "fixture_hash": index_hash,
             "format": fixture_format, "fork": "Amsterdam"}]}
        path = self.root / "fixtures_zkevm.tar.gz"
        with tarfile.open(path, "w:gz") as archive:
            for label, value in ((name, fixture), (".meta/index.json", index)):
                data = json.dumps(value).encode()
                member = tarfile.TarInfo(f"fixtures/{label}")
                member.size = len(data)
                archive.addfile(member, io.BytesIO(data))
        self.replace_fixture_pin(size_bytes=path.stat().st_size,
                                 sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                                 json_files=2, guest_records=records,
                                 distinct_guest_inputs=distinct)
        return name

    def fetch_main(self, folder):
        argv = ["check_reference.py", "--root", str(self.root), "--fetch", str(folder)]
        output = io.StringIO()
        with patch.object(sys, "argv", argv), redirect_stdout(output):
            status = check_reference.main()
        return status, output.getvalue()

    def reference_summary(self, problems):
        return f"check_reference: {PIN['tag']} @ {PIN['commit'][:8]}; {problems} problems\n"

    def replace_fixture_pin(self, **updates):
        path = self.root / "reference.toml"
        text = path.read_text()
        current = tomllib.loads(text)["release"]["fixtures"]
        for key, value in updates.items():
            old = f"{key} = {json.dumps(current[key])}"
            self.assertEqual(text.count(old), 1)
            text = text.replace(old, f"{key} = {json.dumps(value)}")
        path.write_text(text)

    def test_valid_cached_archive_reads_source_once(self):
        self.archive()
        path = self.root / FIXTURES["asset"]
        opens, snapshots, parsed = [], [], []
        original_open = pathlib.Path.open
        original_snapshot = tempfile.TemporaryFile
        original_parse = verify_fixture_archive.archive_json

        def capture_open(candidate, mode="r", *args, **kwargs):
            if candidate == path:
                opens.append(mode)
            return original_open(candidate, mode, *args, **kwargs)

        def capture_snapshot(*args, **kwargs):
            snapshot = original_snapshot(*args, **kwargs)
            snapshots.append(snapshot)
            return snapshot

        def capture_parse(source):
            parsed.append(source)
            return original_parse(source)

        with (
            patch.object(pathlib.Path, "open", capture_open),
            patch.object(tempfile, "TemporaryFile", side_effect=capture_snapshot),
            patch.object(verify_fixture_archive, "archive_json", side_effect=capture_parse),
        ):
            status, stdout = self.fetch_main(self.root)

        self.assertEqual(status, 0)
        self.assertEqual(stdout, AUTHENTICATED + self.reference_summary(0))
        self.assertEqual(len(snapshots), 1)
        self.assertEqual(len(parsed), 1)
        self.assertIs(parsed[0], snapshots[0])
        self.assertTrue(snapshots[0].closed)
        self.assertEqual(opens, ["rb"], "the installed archive should be opened for reading once")

    def test_wrong_cached_size_keeps_diagnostic_order_without_snapshot(self):
        self.archive()
        path = self.root / FIXTURES["asset"]
        self.replace_fixture_pin(size_bytes=path.stat().st_size + 1)
        for wrong_digest in (False, True):
            with self.subTest(wrong_digest=wrong_digest):
                diagnostics = "reference: archive size differs from reference.toml\n"
                if wrong_digest:
                    self.replace_fixture_pin(sha256="0" * 64)
                    diagnostics += "reference: archive sha256 differs from reference.toml\n"
                with (
                    patch.object(tempfile, "TemporaryFile",
                                 side_effect=AssertionError("wrong size created a snapshot")),
                    patch.object(check_reference, "digest", wraps=check_reference.digest) as digest,
                    patch.object(verify_fixture_archive, "archive_json") as parse,
                ):
                    self.assertEqual(self.fetch_main(self.root),
                                     (1, diagnostics + self.reference_summary(1 + wrong_digest)))
                digest.assert_called_once_with(path)
                parse.assert_not_called()

    def test_correct_cached_size_wrong_digest_is_rejected_by_snapshot(self):
        self.archive()
        self.replace_fixture_pin(sha256="0" * 64)
        with (
            patch.object(tempfile, "TemporaryFile", wraps=tempfile.TemporaryFile) as snapshot,
            patch.object(check_reference, "digest") as digest,
            patch.object(verify_fixture_archive, "archive_json") as parse,
        ):
            expected = "reference: archive sha256 differs from reference.toml\n" + self.reference_summary(1)
            self.assertEqual(self.fetch_main(self.root), (1, expected))
        snapshot.assert_called_once()
        digest.assert_not_called()
        parse.assert_not_called()

    def test_archive_changed_after_stat_reports_snapshot_size_and_digest(self):
        self.archive()
        path = self.root / FIXTURES["asset"]
        original_authenticate = check_reference.authenticated_source

        def grow_then_authenticate(candidate, fixtures):
            # The cached-size check has already passed, so only the snapshot can see this write.
            with candidate.open("ab") as stream:
                stream.write(b"\0")
            return original_authenticate(candidate, fixtures)

        with (
            patch.object(check_reference, "authenticated_source", side_effect=grow_then_authenticate) as snapshot,
            patch.object(check_reference, "digest") as digest,
            patch.object(verify_fixture_archive, "archive_json") as parse,
        ):
            expected = ("reference: archive size differs from reference.toml\n"
                        "reference: archive sha256 differs from reference.toml\n"
                        + self.reference_summary(2))
            self.assertEqual(self.fetch_main(self.root), (1, expected))
        snapshot.assert_called_once()
        digest.assert_not_called()
        parse.assert_not_called()

    def test_snapshot_authentication_error_keeps_shared_message_and_observations(self):
        self.archive()
        path = self.root / FIXTURES["asset"]
        mismatch = {"size_bytes": path.stat().st_size + 1, "sha256": "0" * 64}
        with self.assertRaises(fixture_archive.FixtureError) as caught:
            with fixture_archive.authenticated_source(path, mismatch):
                self.fail("unexpected authenticated source")
        error = caught.exception
        self.assertIsInstance(error, fixture_archive.ArchiveAuthenticationError)
        self.assertEqual(str(error), "archive fails reference.toml size/sha256 authentication")
        self.assertIs(type(error.size_bytes), int)
        self.assertEqual(error.size_bytes, path.stat().st_size)
        self.assertIs(type(error.sha256), str)
        self.assertEqual(error.sha256, hashlib.sha256(path.read_bytes()).hexdigest())

    def test_authenticated_cache_preserves_all_count_diagnostics(self):
        self.archive()
        self.replace_fixture_pin(json_files=3, guest_records=2, distinct_guest_inputs=2)
        expected = (AUTHENTICATED + "reference: JSON files: 2 != 3\n"
                    "reference: guest records: 1 != 2\n"
                    "reference: distinct inputs (SHA-256 fingerprints): 1 != 2\n"
                    + self.reference_summary(3))
        self.assertEqual(self.fetch_main(self.root), (1, expected))

    def test_cold_fetch_authenticates_before_promotion(self):
        self.archive()
        data = (self.root / FIXTURES["asset"]).read_bytes()
        original_digest = check_reference.digest
        original_replace = pathlib.Path.replace
        for bad_count in (False, True):
            with self.subTest(bad_count=bad_count):
                folder = self.root / ("bad-count" if bad_count else "valid")
                installed = folder / FIXTURES["asset"]
                events = []
                if bad_count:
                    self.replace_fixture_pin(guest_records=2)

                def retrieve(url, temporary):
                    self.assertEqual(url, FIXTURES["url"])
                    self.assertEqual(temporary.parent, folder)
                    self.assertNotEqual(temporary, installed)
                    self.assertFalse(installed.exists())
                    events.append(("retrieve", temporary))
                    temporary.write_bytes(data)

                def digest(temporary):
                    events.append(("digest", temporary))
                    return original_digest(temporary)

                def promote(temporary, destination):
                    self.assertEqual(destination, installed)
                    self.assertFalse(installed.exists())
                    events.append(("promote", temporary))
                    return original_replace(temporary, destination)

                with (
                    patch.object(check_reference.urllib.request, "urlretrieve", side_effect=retrieve),
                    patch.object(check_reference, "digest", side_effect=digest),
                    patch.object(pathlib.Path, "replace", promote),
                ):
                    result = self.fetch_main(folder)
                self.assertEqual([event for event, _ in events], ["retrieve", "digest", "promote"])
                self.assertEqual(len({path for _, path in events}), 1)
                self.assertEqual(installed.read_bytes(), data)
                self.assertEqual(set(folder.iterdir()), {installed})
                expected = f"downloading {FIXTURES['url']}\n" + AUTHENTICATED
                if bad_count:
                    expected += "reference: guest records: 1 != 2\n"
                self.assertEqual(result, (int(bad_count), expected + self.reference_summary(int(bad_count))))

    def test_cold_fetch_does_not_promote_a_pin_mismatch(self):
        self.archive()
        data = (self.root / FIXTURES["asset"]).read_bytes()
        for wrong_size in (True, False):
            with self.subTest(wrong_size=wrong_size):
                folder = self.root / ("bad-size" if wrong_size else "bad-digest")
                if wrong_size:
                    self.replace_fixture_pin(size_bytes=len(data) + 1)
                else:
                    self.replace_fixture_pin(size_bytes=len(data), sha256="0" * 64)

                def retrieve(url, temporary):
                    self.assertEqual(url, FIXTURES["url"])
                    self.assertEqual(temporary.parent, folder)
                    temporary.write_bytes(data)

                with (
                    patch.object(check_reference.urllib.request, "urlretrieve", side_effect=retrieve),
                    patch.object(check_reference, "digest", wraps=check_reference.digest) as digest,
                    patch.object(pathlib.Path, "replace") as promote,
                    patch.object(verify_fixture_archive, "archive_json") as parse,
                ):
                    expected = (f"downloading {FIXTURES['url']}\n"
                                "reference: downloaded archive fails size/sha256 authentication\n")
                    self.assertEqual(self.fetch_main(folder), (1, expected))
                self.assertEqual(digest.call_count, 0 if wrong_size else 1)
                promote.assert_not_called()
                parse.assert_not_called()
                self.assertEqual(list(folder.iterdir()), [])

    def test_baseline(self):
        self.check()

    def test_toolchain_drift(self):
        for name in ("lean-toolchain", "STFSpecMathlib/lean-toolchain", "STFSpecSecurity/lean-toolchain"):
            with self.subTest(name=name):
                path = self.root / name
                old = path.read_text()
                path.write_text("leanprover/lean4:v4.33.0\n")
                self.check("toolchain")
                path.write_text(old)

    def test_schema_version(self):
        path = self.root / "reference.toml"
        path.write_text(path.read_text().replace("schema = 1", "schema = 2", 1))
        self.check("schema")

    def test_schema_version_rejects_equal_nonintegers(self):
        path = self.root / "reference.toml"
        original = path.read_text()
        for value in ("true", "1.0"):
            with self.subTest(value=value):
                path.write_text(original.replace("schema = 1", f"schema = {value}", 1))
                self.check("unsupported reference schema")

    def test_schema_id_rejects_nonintegers(self):
        path = self.root / "reference.toml"
        text = path.read_text()
        schema_id = PIN["spec"]["schema_id"]
        original = f"schema_id = {schema_id:#x}"
        for value in (f"{schema_id}.0", "true"):
            with self.subTest(value=value):
                path.write_text(text.replace(original, f"schema_id = {value}", 1))
                self.check("schema_id must be an integer")

    def test_byte_fields_reject_nonintegers_without_composite_check(self):
        path = self.root / "reference.toml"
        text = path.read_text()
        for key in ("protocol_fork_index", "schema_revision"):
            original = f"{key} = {PIN['spec'][key]:#04x}"
            self.assertEqual(text.count(original), 1, original)
            for value in ("1.0", '"1"'):
                with self.subTest(key=key, value=value):
                    path.write_text(text.replace(original, f"{key} = {value}", 1))
                    result = self.run_checker()
                    self.assertEqual((result.returncode, result.stdout, result.stderr),
                                     (1, f"reference: {key} must be an integer\n"
                                         + self.reference_summary(1), ""))

    def test_byte_fields_must_fit_one_byte(self):
        path = self.root / "reference.toml"
        text = path.read_text()
        composite = "reference: schema_id != protocol_fork_index << 8 | schema_revision\n"
        for key in ("protocol_fork_index", "schema_revision"):
            original = f"{key} = {PIN['spec'][key]:#04x}"
            self.assertEqual(text.count(original), 1, original)
            for value in ("0x100", "-1"):
                with self.subTest(key=key, value=value):
                    path.write_text(text.replace(original, f"{key} = {value}", 1))
                    result = self.run_checker()
                    # An integer outside one byte still reaches the composite comparison.
                    self.assertEqual((result.returncode, result.stdout, result.stderr),
                                     (1, f"reference: {key} must fit one byte\n" + composite
                                         + self.reference_summary(2), ""))

    def test_schema_id_must_match_fork_and_revision(self):
        path = self.root / "reference.toml"
        text = path.read_text()
        schema_id = PIN["spec"]["schema_id"]
        original = f"schema_id = {schema_id:#x}"
        self.assertEqual(text.count(original), 1, original)
        path.write_text(text.replace(original, f"schema_id = {schema_id + 1:#x}", 1))
        result = self.run_checker()
        self.assertEqual((result.returncode, result.stdout, result.stderr),
                         (1, "reference: schema_id != protocol_fork_index << 8 | schema_revision\n"
                             + self.reference_summary(1), ""))

    def test_archive_pair(self):
        for engine in (False, True):
            with self.subTest(engine=engine):
                self.archive(engine=engine)
                self.assertEqual(self.fetch_main(self.root),
                                 (0, AUTHENTICATED + self.reference_summary(0)))

    def test_nested_guest_fields_are_ignored(self):
        nested_pair = {**PAIR, "statelessInputBytes": "0x1502"}
        nested_partial = {"statelessInputBytes": "0x1502"}
        for engine in (False, True):
            for nested in (nested_pair, nested_partial):
                with self.subTest(engine=engine, nested=nested):
                    self.archive([{**PAIR, "executionWitness": nested}], engine=engine)
                    self.assertEqual(self.fetch_main(self.root),
                                     (0, AUTHENTICATED + self.reference_summary(0)))

    def test_index_hash_must_match(self):
        for engine in (False, True):
            with self.subTest(engine=engine):
                name = self.archive(engine=engine, index_hash="0x" + "18" * 32)
                diagnostic = f"reference: metadata hash/format/fork mismatch: {(name, 'case')}\n"
                self.assertEqual(self.fetch_main(self.root), (1, diagnostic))

    def test_separate_fields_are_not_a_pair(self):
        name = self.archive([{"statelessInputBytes": PAIR["statelessInputBytes"]},
                             {"statelessOutputBytes": PAIR["statelessOutputBytes"]}])
        result = self.run_checker(fetch=True)
        # A fixture error after authentication is reported once, without a traceback.
        self.assertEqual((result.returncode, result.stdout, result.stderr),
                         (1, f"reference: {name}:case:blocks[0]: unpaired guest fields\n", ""))

    def test_output_width(self):
        self.archive([{**PAIR, "statelessOutputBytes": "0x00"}])
        self.check("43 bytes", fetch=True)

    def test_distinct_inputs(self):
        self.archive([PAIR, PAIR], records=2, distinct=2)
        self.check("distinct", fetch=True)

    def diagram(self):
        subprocess.run([sys.executable, str(self.root / "scripts/gen_arch_diagram.py")], check=True, capture_output=True)
        return (self.root / "README.md").read_text()

    def test_diagram_pin(self):
        path = self.root / "reference.toml"
        self.assertNotEqual(PIN["tag"], "tests-zkevm@v99.0.0")
        path.write_text(path.read_text().replace(PIN["tag"], "tests-zkevm@v99.0.0"))
        self.assertIn("EEST zkevm fixtures · tests-zkevm@v99.0.0", self.diagram())

    def test_diagram_proof_edges(self):
        text = self.diagram()
        self.assertIn("CurveM --> FieldM", text)
        self.assertIn("PairingM --> CurveM", text)

    def test_fixture_index_archive_prefix(self):
        self.archive()
        result = subprocess.run([sys.executable, str(ROOT / "scripts/gen_fixture_index.py"),
                                 str(self.root / "fixtures_zkevm.tar.gz"), "--root", str(self.root)],
                                capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        text = (self.root / "STFSpec/informal/eest-fixture-index.txt").read_text()
        self.assertIn("blockchain_tests/for_amsterdam/frontier/test\t1\n", text)
        self.assertNotIn("fixtures/blockchain_tests", text)

    def test_corrupt_archive_is_not_parsed(self):
        self.archive()
        (self.root / "fixtures_zkevm.tar.gz").write_bytes(b"not a tar archive")
        self.check("archive", fetch=True)


if __name__ == "__main__":
    unittest.main()
