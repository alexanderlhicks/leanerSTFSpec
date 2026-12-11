#!/usr/bin/env -S uv run --no-project --python 3.12 python
"""Raw header catalogue with a source-derived forward RLP cohort.

The original carrier inputs and projection expectations were frozen before
source and Lean observation. header_forward_rlp_source.py produces the additional
typed inputs and complete wires from the pinned EELS header classes. Run
--write-input PATH before the native or interpreted producer.
"""

import hashlib
import json
from pathlib import Path


FORWARD_VECTORS = Path(__file__).with_name("header_forward_rlp_vectors.json")
FORWARD_VECTORS_SHA256 = "5f080c9792b7c38132a0cec1ab9e782ebfdcd077e919e417e3421a3f2c466f6c"


FIELDS = [
    ("parentHash", "Hash32", 32),
    ("ommersHash", "Hash32", 32),
    ("coinbase", "Address", 20),
    ("stateRoot", "Root", 32),
    ("transactionsRoot", "Root", 32),
    ("receiptRoot", "Root", 32),
    ("bloom", "Bloom", 256),
    ("difficulty", "Nat", None),
    ("number", "Nat", None),
    ("gasLimit", "Nat", None),
    ("gasUsed", "Nat", None),
    ("timestamp", "U256", None),
    ("extraData", "Bytes", None),
    ("prevRandao", "Bytes32", 32),
    ("nonce", "Bytes8", 8),
    ("baseFeePerGas", "Nat", None),
    ("withdrawalsRoot", "Root", 32),
    ("blobGasUsed", "U64", None),
    ("excessBlobGas", "U64", None),
    ("parentBeaconBlockRoot", "Root", 32),
    ("requestsHash", "Hash32", 32),
    ("blockAccessListHash", "Hash32", 32),
    ("slotNumber", "U64", None),
]
ACCESSORS = [
    "gasLimit", "gasUsed", "baseFeePerGas", "timestamp", "number", "stateRoot",
    "excessBlobGas", "blobGasUsed", "parentHash",
]


def marker(position, width):
    return bytes((37 * position + 17 * j + 1) % 256 for j in range(width)).hex()


def profile(kind):
    values = []
    for position, (_, nominal, width) in enumerate(FIELDS):
        if width is not None:
            value = marker(position, width)
            if kind == "zero":
                value = "00" * width
            elif kind == "maximum":
                value = "ff" * width
            elif kind == "leading-zero":
                value = "00" + value[2:]
        elif nominal == "Bytes":
            value = "00010200ff"
            if kind == "zero":
                value = ""
            elif kind == "maximum":
                value = "ff" * 33
            elif kind == "leading-zero":
                value = "0000000100"
        else:
            value = 101 + position * 19
            if kind == "zero":
                value = 0
            elif kind == "maximum":
                value = (1 << (64 if nominal == "U64" else 256)) - 1
            elif kind == "unbounded" and nominal == "Nat":
                value = (1 << (4096 + position)) + position
        values.append(value)
    return values


def catalogue():
    rows = []
    groups = [("Header", "amsterdam", 23), ("PrevHeader", "bpo5", 21),
              ("ParentHeader", "amsterdam", 23), ("ParentHeader", "bpo5", 21)]
    for family, variant, count in groups:
        prefix = family + "/" + variant + "/"

        def add(label, values):
            rows.append({"caseId": prefix + label, "family": family,
                         "variant": variant, "values": values[:count]})

        for kind in ["zero", "maximum", "marker", "leading-zero", "unbounded"]:
            add(kind, profile(kind))
        # Duplicate full values retain independent row identities and positions.
        add("marker-duplicate-a", profile("marker"))
        add("marker-duplicate-b", profile("marker"))
        for position, (_, nominal, width) in enumerate(FIELDS[:count]):
            base = profile("marker")
            if width is not None:
                # Each byte of each field changes alone against the marker record.
                for byte_index in range(width):
                    value = bytearray.fromhex(base[position])
                    value[byte_index] ^= 0x80
                    changed = list(base)
                    changed[position] = value.hex()
                    add("field-%02d-byte-%03d" % (position, byte_index), changed)
                alternatives = ["00" * width, "ff" * width,
                                "00" * (width - 1) + "01"]
            elif nominal == "Bytes":
                alternatives = [bytes((j * 29) % 256 for j in range(length)).hex()
                                for length in [0, 1, 31, 32, 33, 257, 1025]]
                alternatives += ["00", "0000", "00000100", "ff00ff"]
            elif nominal == "Nat":
                alternatives = [0, 1, (1 << 64) - 1, 1 << 64,
                                (1 << 256) - 1, 1 << 256, (1 << 4096) + position]
            else:
                bits = 64 if nominal == "U64" else 256
                alternatives = [0, 1, 255, 256, (1 << (bits - 1)), (1 << bits) - 1]
            for index, alternative in enumerate(alternatives):
                changed = list(base)
                changed[position] = alternative
                add("field-%02d-value-%02d" % (position, index), changed)
    rows.extend(forward_rlp_cases())
    return rows


def forward_rlp_cases():
    raw = FORWARD_VECTORS.read_bytes()
    if hashlib.sha256(raw).hexdigest() != FORWARD_VECTORS_SHA256:
        raise ValueError("frozen forward RLP vectors differ")
    source = json.loads(raw)
    direct_families = {"amsterdam": "Header", "bpo5": "PrevHeader"}
    for vector in source["vectors"]:
        variant = vector["variant"]
        for family in (direct_families[variant], "ParentHeader"):
            yield {"caseId": f"forward-rlp/{family}/{variant}/{vector['case']}",
                   "family": family, "variant": variant,
                   "values": vector["values"], "rlp": vector["wire"]}


def input_bytes():
    return "".join("\t".join([row["caseId"], row["family"], row["variant"]]
                            + [str(value) for value in row["values"]]) + "\n"
                   for row in catalogue()).encode("ascii")


def expected_rows():
    for case in catalogue():
        fields = [{"position": index, "name": name, "type": nominal, "value": value}
                  for index, ((name, nominal, _), value) in
                  enumerate(zip(FIELDS, case["values"]))]
        named = {field["name"]: field for field in fields}
        accessors = [{key: named[name][key] for key in ("name", "type", "value")}
                     for name in ACCESSORS] if case["family"] == "ParentHeader" else []
        observed = {"caseId": case["caseId"], "family": case["family"],
                    "variant": case["variant"], "fields": fields, "commonAccessors": accessors}
        if "rlp" in case:
            observed["rlp"] = case["rlp"]
        yield observed


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-input", required=True, type=Path)
    args = parser.parse_args()
    args.write_input.write_bytes(input_bytes())
    print("PASS: wrote", len(catalogue()), "input-only raw header rows")
