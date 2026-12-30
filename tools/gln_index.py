"""Zero-token static indexer for the Lean 4 library constantterm/gln (commit 2e2c0bfdd88e).
Reads Lean source files as text; executes nothing from the library.

AI-created indexing tool by Claude Opus 5.5 (Anthropic) at effort max; CLI portability by
Gemini 4 Carbon at high effort. Generated.

Usage:
    python -I -B tools/gln_index.py --repo /path/to/gln [--challenge /path/to/Challenge.lean] [--out index]

Alternatively set GLN_REPO_ROOT=/path/to/gln (and optionally GLN_CHALLENGE_LEAN=/path/to/Challenge.lean).
Runtime on 129,496 Lean files (18.16M lines): ~10-20 minutes; peak RAM < 5 GB.

Writes into the output directory (default: ./index/):
  modules.tsv      module, path, lines, top, second, decls, imports, first line of module docstring
  decls.tsv        module, line, kind, qualified name, short name, refs (other files naming short name), docstring
  imports.tsv      module, imported module
  topics.tsv       topic_id, prefix, files, lines, decls, 40 most-referenced declarations (by short-name count)
  results.tsv      with --challenge, target name and line, proof module and line, explicit names
  results_main.tsv with --challenge, the public table without the target line
"""
import argparse
import collections
import csv
import gzip
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
DEFAULT_REPO = os.environ.get("GLN_REPO_ROOT", os.path.normpath(os.path.join(HERE, "..", "..", "gln")))
DEFAULT_OUT = os.environ.get("GLN_INDEX_DIR", os.path.normpath(os.path.join(HERE, "..", "index")))
DEFAULT_CHALLENGE = os.environ.get("GLN_CHALLENGE_LEAN", "")
MAX_TOPIC_LINES = 450_000

DECL = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe|nonrec|scoped)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|class|instance|inductive|axiom|opaque)\b\s*([^\s:({\[\u2983]*)"
)
NS_OPEN = re.compile(r"^\s*namespace\s+(\S+)")
SEC_OPEN = re.compile(r"^\s*(?:noncomputable\s+)?section\b\s*(\S*)")
END = re.compile(r"^\s*end\b\s*(\S*)")
IMPORT = re.compile(r"^\s*import\s+(\S+)")
IDENT = re.compile(r"[A-Za-z_\u0370-\u03ff][A-Za-z0-9_'!?\u0370-\u03ff\u2080-\u2089]*")


def lean_files(root):
    for dp, dns, fns in os.walk(root):
        dns[:] = [d for d in dns if d not in (".git", ".lake", "lake-packages", "build")]
        for fn in fns:
            if fn.endswith(".lean"):
                yield os.path.join(dp, fn)


def module_of(path, root):
    rel = os.path.relpath(path, root)[:-5]
    return rel.replace(os.sep, ".")


def split_topics(prefix, mods, depth, lines_of, max_lines):
    total = sum(lines_of[m] for m in mods)
    if total <= max_lines or depth > 6:
        return [(prefix, mods)]
    groups = collections.defaultdict(list)
    for m in mods:
        p = m.split(".")
        groups[".".join(p[: depth + 1]) if len(p) > depth + 1 else m].append(m)
    if len(groups) == 1:
        return [(prefix, mods)]
    out = []
    for g, ms in sorted(groups.items()):
        out += split_topics(g, ms, depth + 1, lines_of, max_lines)
    return out


def main():
    ap = argparse.ArgumentParser(description="Build static TSV indexes for constantterm/gln.")
    ap.add_argument("--repo", default=DEFAULT_REPO, help="Path to constantterm/gln checkout (or set GLN_REPO_ROOT).")
    ap.add_argument("--out", default=DEFAULT_OUT, help="Output directory for TSV files (default: ../index).")
    ap.add_argument("--challenge", default=DEFAULT_CHALLENGE, help="Optional path to Challenge.lean.")
    ap.add_argument("--max-topic-lines", type=int, default=MAX_TOPIC_LINES, help="Line ceiling per topic split.")
    args = ap.parse_args()

    root = os.path.abspath(args.repo)
    if not os.path.isdir(root):
        sys.stderr.write(f"error: Lean repository directory not found: {root}\n"
                         "Pass --repo /path/to/gln or set GLN_REPO_ROOT.\n")
        sys.exit(1)
    out_dir = os.path.abspath(args.out)
    os.makedirs(out_dir, exist_ok=True)

    files = sorted(lean_files(root))
    print("files", len(files), flush=True)
    modules, decls, imports = [], [], []
    short_index = collections.defaultdict(list)

    for k, path in enumerate(files):
        mod = module_of(path, root)
        try:
            with open(path, encoding="utf-8", errors="replace") as fh:
                text = fh.read()
        except OSError:
            continue
        lines = text.split("\n")
        stack, n_dec, n_imp, moddoc = [], 0, 0, ""
        m = re.search(r"/-!(.*?)-/", text, re.S)
        if m:
            moddoc = " ".join(m.group(1).split())[:300]
        for i, line in enumerate(lines):
            mi = IMPORT.match(line)
            if mi and i < 200:
                imports.append((mod, mi.group(1)))
                n_imp += 1
                continue
            mn = NS_OPEN.match(line)
            if mn:
                stack.append(("ns", mn.group(1)))
                continue
            ms = SEC_OPEN.match(line)
            if ms and not line.lstrip().startswith("noncomputable def"):
                stack.append(("sec", ms.group(1)))
                continue
            me = END.match(line)
            if me and stack:
                stack.pop()
                continue
            md = DECL.match(line)
            if md:
                kind, name = md.group(1), md.group(2)
                ns = ".".join(x for t, x in stack if t == "ns")
                if name.startswith("_root_."):
                    q = name[7:]
                else:
                    q = (ns + "." + name) if (ns and name) else (name or ns)
                short = name.split(".")[-1] if name else ""
                doc = ""
                for j in range(max(0, i - 8), i):
                    if "/--" in lines[j]:
                        doc = " ".join(lines[j].split("/--", 1)[1].replace("-/", " ").split())[:200]
                decls.append([mod, i + 1, kind, q, short, 0, doc])
                if short and len(short) > 2:
                    short_index[short].append(len(decls) - 1)
                n_dec += 1
        parts = mod.split(".")
        modules.append([
            mod,
            os.path.relpath(path, root).replace(os.sep, "/"),
            len(lines),
            parts[0],
            parts[1] if len(parts) > 2 else "",
            n_dec,
            n_imp,
            moddoc,
        ])
        if k % 10000 == 0:
            print("pass 1", k, flush=True)

    print("decls", len(decls), flush=True)
    refs = collections.Counter()
    for k, path in enumerate(files):
        try:
            with open(path, encoding="utf-8", errors="replace") as fh:
                text = fh.read()
        except OSError:
            continue
        seen = set()
        for tok in IDENT.findall(text):
            for part in tok.split("."):
                if part in short_index:
                    seen.add(part)
        refs.update(seen)
        if k % 10000 == 0:
            print("pass 2", k, flush=True)

    for short, idxs in short_index.items():
        c = max(refs.get(short, 0) - 1, 0)
        for i in idxs:
            decls[i][5] = c

    def write_tsv(name, header, rows):
        with open(os.path.join(out_dir, name), "w", encoding="utf-8", newline="") as f:
            w = csv.writer(f, delimiter="\t", lineterminator="\n")
            w.writerow(header)
            w.writerows(rows)

    write_tsv("modules.tsv", ["module", "path", "lines", "top", "second", "decls", "imports", "moduledoc"], modules)
    mod_names = sorted({m[0] for m in modules})
    with open(os.path.join(out_dir, "modules.txt.gz"), "wb") as raw_f:
        with gzip.GzipFile(filename="modules.txt", mode="wb", fileobj=raw_f, mtime=0, compresslevel=9) as gz:
            gz.write(("\n".join(mod_names) + "\n").encode("utf-8"))
    write_tsv("decls.tsv", ["module", "line", "kind", "name", "short", "refs", "doc"], decls)
    write_tsv("imports.tsv", ["module", "imports"], imports)

    lines_of = {m[0]: m[2] for m in modules}
    decls_by_mod = collections.defaultdict(list)
    for d in decls:
        decls_by_mod[d[0]].append(d)

    by_top = collections.defaultdict(list)
    for m in modules:
        by_top[m[3]].append(m[0])
    topics = []
    for top, mods in sorted(by_top.items()):
        for prefix, ms in split_topics(top, mods, 1, lines_of, args.max_topic_lines):
            ds = [d for m in ms for d in decls_by_mod[m]]
            best = sorted(ds, key=lambda d: -d[5])[:40]
            topics.append([
                prefix,
                len(ms),
                sum(lines_of[m] for m in ms),
                len(ds),
                "; ".join(f"{d[3]} ({d[5]})" for d in best),
            ])
    topics.sort(key=lambda t: -t[2])
    write_tsv(
        "topics.tsv",
        ["topic_id", "prefix", "files", "lines", "decls", "most_referenced"],
        [[f"T{i + 1:03d}"] + t for i, t in enumerate(topics)],
    )

    if args.challenge:
        # Keep the optional full scan and the public proof locations in sync.
        # Isolated Python (-I) does not search the script directory.
        from pathlib import Path
        import runpy
        results = runpy.run_path(os.path.join(HERE, "result_locations.py"))
        results["write_tables"](Path(root), Path(args.challenge), Path(out_dir), include_lines=True)

    print("done", len(modules), "modules", len(decls), "decls", len(topics), "topics", flush=True)


if __name__ == "__main__":
    main()
