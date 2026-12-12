"""Recompute the finite tables, with a choice of two implementations.

Use --scan and/or --serial and optionally select one part. With neither
binary this lists and hashes the supplied data without recomputing it.
The report on stdout omits machine-specific metadata. Progress and the
verification methods are shown separately on stderr.
"""

import argparse
import hashlib
import subprocess
import sys
import tempfile
from pathlib import Path


def run(cmd, data=None):
    proc = subprocess.run(cmd, check=True, input=data, capture_output=True)
    return proc.stdout.replace(b"\r\n", b"\n"), proc.stderr.decode("ascii").strip()


def lines(base, filename):
    text = (base / filename).read_text(encoding="ascii")
    assert text.endswith("\n")
    return text.splitlines(keepends=True)


def digests(base):
    parts = {}
    groups = {}
    for family in ("small", "pairs", "triples"):
        for line in lines(base, "caps-" + family + ".tsv"):
            code = line.split()[0]
            assert groups.setdefault(code, family) == family
            parts.setdefault(code, []).append(line)
    parts["joint"] = lines(base, "joint.tsv")
    groups["joint"] = "joint"
    return parts, groups


def main():
    if not __debug__:
        sys.exit("Use normal Python assertions for verification.")
    base = Path(__file__).parent
    blocks, families = digests(base)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scan", type=Path, help="Primary table scan binary")
    parser.add_argument("--serial", type=Path, help="Independent serial verifier binary")
    parser.add_argument("--part", choices=sorted(set(blocks) | set(families.values())),
                        help="One family (small, pairs, triples, joint) or partition")
    args = parser.parse_args()
    scan = args.scan.resolve(strict=True) if args.scan else None
    serial = args.serial.resolve(strict=True) if args.serial else None
    if not scan and not serial:
        print("Listing the supplied data only. No recomputation requested.", file=sys.stderr)
    print("partition\tlines\tprofiles\tsha256")
    count = profiles = 0
    for part, rows in blocks.items():
        if args.part and args.part not in (part, families[part]):
            continue
        joint = part == "joint"
        data = "".join(rows).encode("ascii")
        mass = sum(int(row.split("\t")[1 if joint else 4]) for row in rows)
        if scan:
            print("Recomputing", part, "with scan", file=sys.stderr, flush=True)
            if joint:
                inputs = "".join(row.split("\t")[0] + "\n" for row in rows)
                result, _ = run([scan, "joint"], inputs.encode("ascii"))
            else:
                result, _ = run([scan, "caps", part])
            assert result == data, f"Table mismatch on {part}"
        if serial:
            print("Recomputing", part, "with serial", file=sys.stderr, flush=True)
            if joint:
                result, report = run([serial, "joint", base / "joint.tsv"])
                expected = "".join(lines(base, "witness.tsv")).encode("ascii")
                assert result == expected, "Joint witnesses differ"
            else:
                with tempfile.TemporaryDirectory() as folder:
                    path = Path(folder) / "rows.tsv"
                    path.write_bytes(data)
                    result, report = run([serial, "caps", path])
                    assert result == b""
            assert report == f"Verified {mass} priority profiles on {len(rows)} table lines"
        print(part, len(rows), mass, hashlib.sha256(data).hexdigest(), sep="\t", flush=True)
        profiles += mass
        count += len(rows)
    print("total", count, profiles, "-", sep="\t")
    if args.part is None:
        assert (count, profiles) == (117325, 808755314)


if __name__ == "__main__":
    main()
