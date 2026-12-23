#!/usr/bin/env python3
"""Count how much of SRKit and GRKit the Lean proofs cover, from Kits/coverage.tsv.

    python3 scripts/kit_coverage.py                       counts, and checks that every theorem named exists
    python3 scripts/kit_coverage.py --kits SRKIT GRKIT    also checks the map against the kits' sources
    python3 scripts/kit_coverage.py --new                 the same count for coverage_new.tsv, the methods on unmerged branches

One row lists public functions of one source file that share a status:
  proved     the mathematics the function computes is a theorem here
  part       some of what it claims is
  open       it could be, and is not yet
  plumbing   constructors, accessors, conversions, drawing, parsing, bindings: nothing to prove
  unsuited   approximations, fits, preview or GPU code: tests are the right check
A function repeated in a file is written name*N. Coverage is proved / (proved + part + open).
"""
import collections, glob, re, sys

ROOT = __file__.rsplit("/", 2)[0]
MAP = "coverage_new.tsv" if "--new" in sys.argv else "coverage.tsv"
ROWS = []
for i, line in enumerate(open(f"{ROOT}/PhysLibRelativity/Kits/{MAP}", encoding="utf-8"), 1):
    if line.strip() and not line.startswith("#"):
        cells = line.rstrip("\n").split("\t")
        if len(cells) != 6:
            sys.exit(f"{MAP}:{i}: {len(cells)} cells, not 6")
        ROWS.append(cells)

def count(fns):
    out = collections.Counter()
    for f in fns.split():
        name, _, n = f.partition("*")
        out[name] += int(n or 1)
    return out

known = set()
for path in glob.glob(f"{ROOT}/PhysLibRelativity/**/*.lean", recursive=True):
    ns = []
    for line in open(path, encoding="utf-8"):
        if m := re.match(r"(?:namespace|section)\s*(\S*)", line):
            ns.append(m[1] if line.startswith("namespace") else "")
        elif re.match(r"end\b", line) and ns:
            ns.pop()
        elif m := re.match(r"(?:@\[.*?\]\s*)?(?:protected |private |nonrec )*(?:theorem|lemma)\s+(\S+)", line):
            known.add(".".join(filter(None, ns + [m[1]])))
bad = 0
for kit, file, fns, status, thms, note in ROWS:
    if status not in ("proved", "part", "open", "plumbing", "unsuited"):
        bad += 1; print("unknown status", status, "in", file)
    if status in ("proved", "part") and not thms.strip():
        bad += 1; print("no theorem named for", file, fns)
    for t in thms.split():
        if not any(k == t or k.endswith("." + t) for k in known):
            bad += 1; print("no such theorem:", t, "for", file)

if "--kits" in sys.argv:
    where = dict(zip(("SRKit", "GRKit"), sys.argv[sys.argv.index("--kits") + 1:][:2]))
    for kit, root in where.items():
        have = collections.defaultdict(collections.Counter)
        for k, file, fns, *_ in ROWS:
            if k == kit:
                have[file] += count(fns)
        for path in sorted(glob.glob(f"{root}/crates/*/src/**/*.rs", recursive=True)):
            file = path[len(root):].lstrip("/").removeprefix("crates/").replace("/src/", "/")
            src = re.findall(r"^ *pub (?:const )?fn (\w+)", open(path, encoding="utf-8").read(), re.M)
            if diff := (collections.Counter(src) - have[file]) + (have[file] - collections.Counter(src)):
                bad += 1; print(f"{kit} {file}: map and source differ on", dict(diff))

total = collections.defaultdict(collections.Counter)
for kit, file, fns, status, *_ in ROWS:
    total[kit][status] += sum(count(fns).values())
total["Both"] = sum(total.values(), collections.Counter())
print(f"{'':8}{'proved':>8}{'part':>8}{'open':>8}{"coverage":>14}{'plumbing':>10}{'unsuited':>10}")
for kit, c in total.items():
    n = c["proved"] + c["part"] + c["open"]
    share = f"{c['proved']}/{n} {100*c['proved']//max(n,1)}%"
    print(f"{kit:8}{c['proved']:8}{c['part']:8}{c['open']:8}{share:>14}"
          + f"{c['plumbing']:10}{c['unsuited']:10}")
sys.exit(1 if bad else 0)
