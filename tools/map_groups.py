"""Cut the gln library into six groups of about equal lines for the swarm's mapping workers map-1..map-6, from
../index/topics.tsv: whole top-level folders where they fit, a large folder split along its topic prefixes.
Writes ../index/MAP_GROUPS.tsv (group, prefix, lines, files). Main (Claude Opus 5.5 at effort max), 29 Dec 2026."""
import csv
import os

HERE = os.path.dirname(os.path.abspath(__file__))
IDX = os.path.normpath(os.path.join(HERE, "..", "index"))
rows = list(csv.DictReader(open(os.path.join(IDX, "topics.tsv"), encoding="utf-8"), delimiter="\t"))
by_top = {}
for r in rows:
    top = r["prefix"].split(".")[0]
    by_top.setdefault(top, []).append(r)
total = sum(int(r["lines"]) for r in rows)
target = total / 6
units = []
for top, rs in by_top.items():
    lines = sum(int(r["lines"]) for r in rs)
    if lines <= 1.15 * target or len(rs) == 1:
        units.append((lines, top, sum(int(r["files"]) for r in rs)))
    else:
        for r in rs:
            units.append((int(r["lines"]), r["prefix"], int(r["files"])))
units.sort(reverse=True)
groups = [[0, []] for _ in range(6)]
for lines, prefix, files in units:
    g = min(groups, key=lambda x: x[0])
    g[0] += lines
    g[1].append((prefix, lines, files))
with open(os.path.join(IDX, "MAP_GROUPS.tsv"), "w", encoding="utf-8", newline="") as f:
    w = csv.writer(f, delimiter="\t", lineterminator="\n")
    w.writerow(["group", "prefix", "lines", "files"])
    for i, (tot, items) in enumerate(sorted(groups, key=lambda x: -x[0]), 1):
        for prefix, lines, files in sorted(items):
            w.writerow([f"map-{i}", prefix, lines, files])
        print(f"map-{i}: {tot:,} lines, {len(items)} prefixes")
print(f"total {total:,} lines")
