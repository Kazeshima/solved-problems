"""Verify the finite exclusion of every non-common-triple market.

Use ordinary Python 3.10+ without -O. The Rust executable for terminal
rank bounds and the cap tables are required. No third-party packages.
"""

import argparse
import hashlib
import subprocess
import sys
from collections import Counter
from pathlib import Path

from cases import (
    HIGH, Tables, capped_words, completions2, completions3,
    compositions, encode, joint_mass, leading_pair, multisets, named_key,
    one_initial, partitions, projected_mixed, single_bound, singles, totals,
    words3, threshold,
)


class Ranks:
    def __init__(self, path, cross=None):
        self.binary = str(Path(path).resolve(strict=True))
        self.cross = str(Path(cross).resolve(strict=True)) if cross else None
        self.queries = Counter()
        self.digest = {d: hashlib.sha256() for d in (3, 4)}

    def run(self, d, batch):
        data = "\n".join(encode(words) for words in batch) + "\n"
        proc = subprocess.run([self.binary, str(d)], input=data, text=True,
                              stdout=subprocess.PIPE, check=True)
        if self.cross:
            alternative = subprocess.run([self.cross, str(d)], input=data, text=True,
                                         stdout=subprocess.PIPE, check=True)
            assert alternative.stdout == proc.stdout, "Independent rank check failed"
        lines = proc.stdout.splitlines()
        for row, output in zip(data.splitlines(), lines):
            self.digest[d].update(f"{row}\t{output}\n".encode("ascii"))
        assert len(lines) == len(batch)
        bounds = []
        for line in lines:
            value, *layers = map(int, line.split())
            assert len(layers) == 5 and layers[-1] == 1
            assert value == sum(layers) <= HIGH and min(layers) >= 0
            bounds.append(value)
        self.queries[d] += len(batch)
        return bounds

    def refine(self, candidates, expand):
        """For each pattern take the largest bound over its completions."""
        high = {}
        batch = {}

        def flush():
            if not batch:
                return
            scores = self.run(4, batch)
            for owners, score in zip(batch.values(), scores):
                for i in owners:
                    high[i] = max(score, high.get(i, 0))
            batch.clear()

        for i, pattern in enumerate(candidates):
            for words in expand(pattern):
                batch.setdefault(words, []).append(i)
            if len(batch) >= 60000:
                flush()
        flush()
        assert len(high) == len(candidates)
        return [high[i] for i in range(len(high))]


class Log:
    def __init__(self):
        self.parts = {}
        self.near = []

    def dismiss(self, part, stage, bound, key=()):
        assert bound < threshold(part), (part, stage, bound, key)
        if part not in self.parts:
            self.parts[part] = Counter(), 0
        counts, old = self.parts[part]
        counts[stage] += 1
        self.parts[part] = counts, max(bound, old)
        if bound >= threshold(part) - 15 or stage == "joint":
            self.near.append((part, stage, bound, key))

    def summary(self):
        for part in sorted(self.parts):
            counts, maximum = self.parts[part]
            values = " ".join(f"{k}={counts[k]}" for k in sorted(counts))
            print("".join(map(str, part)), "patterns", counts.total(), "upper", maximum, values)
        print("Maximum upper bound", max(v for _, v in self.parts.values()))


def many_groups(tables, log):
    log.dismiss((8,), "single", one_initial(8))
    for groups in partitions(8):
        if len(groups) >= 5:
            log.dismiss(groups, "uniform", tables.loose(groups) + HIGH)
        elif len(groups) == 4:
            count, best = tables.four(groups)
            print("Four initials", groups, "completions", count, "low", best)
            log.dismiss(groups, "four", best + HIGH)


def three_groups(tables, ranks, log):
    for groups in partitions(8):
        if len(groups) != 3:
            continue
        keys = tuple(tables.data[groups])
        high = ranks.run(3, [words3(key) for key in keys])
        scores = {}
        for key, bound in zip(keys, high):
            low = tables.triple_low(groups, key)
            if low + bound < threshold(groups):
                log.dismiss(groups, "rank3", low + bound, key)
            else:
                scores[key] = low
        last = ranks.refine(scores, completions3)
        print("Three initials", groups, "patterns", len(keys), "refine", len(scores))
        for (key, low), bound in zip(scores.items(), last):
            log.dismiss(groups, "rank4", low + bound, key)


def pair_precompute(ranks):
    keys = [(x, y, (0,) * 5) for a in range(4, 8)
            for x in compositions(a, 5) for y in compositions(8 - a, 5)]
    return dict(zip(keys, ranks.run(3, [words3(key) for key in keys])))


def two_groups(tables, ranks, log):
    high3 = pair_precompute(ranks)
    pending = {}
    for a in range(4, 8):
        g = a, 8 - a
        log.dismiss(g, "pair", leading_pair(*g))
        scores = {}
        for shape in multisets(8):
            p = totals(shape)
            if sum(p[:3]) != a:
                continue
            if p[0] + p[3] == 8:
                continue  # Covered by the common first pair.
            if len(shape) == 1 and p[2] + p[5] == 0:
                continue  # Common triple, companion Theorem 10.
            high = min(high3[named_key(p, q)] for q in shape)
            mixed = tables.colours(shape)
            if singles(g) + mixed + high < threshold(g):
                log.dismiss(g, "rank3", singles(g) + mixed + high, shape)
                continue
            alone = single_bound(shape)
            assert alone <= singles(g)
            mixed = tables.cuts(shape, mixed)
            if alone + mixed + high < threshold(g):
                log.dismiss(g, "cut", alone + mixed + high, shape)
                continue
            mixed = min(mixed, projected_mixed(shape))
            if alone + mixed + high < threshold(g):
                log.dismiss(g, "projection", alone + mixed + high, shape)
                continue
            scores[shape] = alone, mixed, high
        last = ranks.refine(scores, completions2)
        before = len(pending)
        for (shape, (alone, mixed, high)), high4 in zip(scores.items(), last):
            high = min(high, high4)
            if alone + mixed + high < threshold(g):
                log.dismiss(g, "rank4", alone + mixed + high, shape)
            else:
                words = encode(capped_words(shape))
                assert words not in pending
                pending[words] = g, shape, alone, high
        print("Two initials", g, "refine", len(scores), "joint", len(pending) - before)
    return pending


def check_joint(pending, path, log):
    profiles = 0
    with path.open(encoding="ascii") as lines:
        for line in lines:
            words, size, maximum = line.rstrip().split("\t")
            g, shape, alone, high = pending.pop(words)
            assert int(size) == joint_mass(shape)
            assert 0 < int(maximum) <= 4**8
            profiles += int(size)
            total = alone + int(maximum) + high
            print("Joint", words, "profiles", size, "single", alone, "mixed", maximum,
                  "high", high, "upper", total)
            log.dismiss(g, "joint", total, shape)
    assert not pending, sorted(pending)
    print("Joint priority profiles", profiles)


def main():
    if not __debug__:
        sys.exit("Use normal Python assertions for verification.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rank", help="Path to the compiled rank.rs executable")
    parser.add_argument("--cross", help="Compare every rank query with the rerank executable")
    parser.add_argument("--data", type=Path, default=Path(__file__).parent,
                        help="Directory holding the cap and joint tables")
    parser.add_argument("--requests", type=Path,
                        help="Write input for scan joint and stop before checking it")
    parser.add_argument("--detail", action="store_true",
                        help="List all near-threshold and joint priority patterns")
    args = parser.parse_args()
    tables = Tables(args.data)
    ranks = Ranks(args.rank, args.cross)
    log = Log()
    print("Cap profiles", tables.counts)
    many_groups(tables, log)
    three_groups(tables, ranks, log)
    pending = two_groups(tables, ranks, log)
    print("Rank queries", dict(ranks.queries))
    for d, digest in ranks.digest.items():
        print("Rank transcript", d, "SHA256", digest.hexdigest())
    if args.cross:
        print("Independent assignment enumeration agrees on all five layers")
    if args.requests is not None:
        text = "".join(words + "\n" for words in sorted(pending))
        args.requests.write_bytes(text.encode("ascii"))
        print("Wrote", len(pending), "joint requests. Joint bound not checked.")
        return
    check_joint(pending, args.data / "joint.tsv", log)
    log.summary()
    if args.detail:
        for row in sorted(log.near):
            print(*row)
    print("Outside the common-triple case all totals are below 35600")
    print("At splits other than 44 and 53 all such totals are below 35400")


if __name__ == "__main__":
    main()
