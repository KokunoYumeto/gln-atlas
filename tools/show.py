"""Print declarations, full modules, or regex matches from a local checkout of constantterm/gln.
Reads Lean source files as text; executes nothing from the library.

AI-created declaration reader by Claude Opus 5.5 (Anthropic) at effort max; CLI portability by
Gemini 4 Carbon at high effort. Generated.

Usage:
    python -I -B tools/show.py [--repo PATH] [--decls PATH] NAME [NAME ...]
    python -I -B tools/show.py [--repo PATH] --module MODULE
    python -I -B tools/show.py [--repo PATH] --grep REGEX [MAXHITS]

Set GLN_REPO_ROOT=/path/to/gln to avoid passing --repo on each call.
Declaration lookup by NAME requires index/decls.tsv (generated locally by tools/gln_index.py).
Output is capped at 60,000 characters per call (override with --cap).
"""
import csv
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
DEFAULT_REPO = os.environ.get("GLN_REPO_ROOT", os.path.normpath(os.path.join(HERE, "..", "..", "gln")))
DEFAULT_DECLS = os.environ.get("GLN_DECLS_TSV", os.path.normpath(os.path.join(HERE, "..", "index", "decls.tsv")))

DECL = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe|nonrec|scoped)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|class|instance|inductive|axiom|opaque)\b"
)


def main():
    repo = DEFAULT_REPO
    decls_path = DEFAULT_DECLS
    cap = 60_000
    args = sys.argv[1:]
    while args:
        if args[0] == "--repo" and len(args) >= 2:
            repo = args[1]
            args = args[2:]
        elif args[0] == "--decls" and len(args) >= 2:
            decls_path = args[1]
            args = args[2:]
        elif args[0] == "--cap" and len(args) >= 2:
            cap = int(args[1])
            args = args[2:]
        elif args[0] in ("-h", "--help"):
            print(__doc__.strip())
            sys.exit(0)
        else:
            break

    if not args:
        print(__doc__.strip())
        sys.exit(1)

    repo = os.path.abspath(repo)
    if not os.path.isdir(repo):
        sys.stderr.write(f"error: Lean repository directory not found: {repo}\n"
                         "Pass --repo /path/to/gln or set GLN_REPO_ROOT.\n")
        sys.exit(1)

    out = []

    def emit(s):
        out.append(s)
        if sum(map(len, out)) > cap:
            print("".join(out)[:cap] + "\n[cut at the output cap: ask for fewer names or raise --cap]")
            sys.exit(0)

    def path_of(mod):
        return os.path.join(repo, *mod.split(".")) + ".lean"

    if args[:1] == ["--module"]:
        if len(args) < 2:
            sys.stderr.write("error: --module requires a Lean module name.\n")
            sys.exit(1)
        with open(path_of(args[1]), encoding="utf-8", errors="replace") as fh:
            emit(fh.read())
    elif args[:1] == ["--grep"]:
        if len(args) < 2:
            sys.stderr.write("error: --grep requires a regular expression.\n")
            sys.exit(1)
        rx = re.compile(args[1])
        max_hits = int(args[2]) if len(args) > 2 else 80
        n = 0
        for dp, dns, fns in os.walk(repo):
            dns[:] = [d for d in dns if d not in (".git", ".lake", "lake-packages", "build")]
            for fn in fns:
                if not fn.endswith(".lean"):
                    continue
                p = os.path.join(dp, fn)
                with open(p, encoding="utf-8", errors="replace") as fh:
                    for i, line in enumerate(fh):
                        if rx.search(line):
                            rel = os.path.relpath(p, repo).replace(os.sep, "/")
                            emit(f"{rel}:{i + 1}: {line.rstrip()[:240]}\n")
                            n += 1
                            if n >= max_hits:
                                print("".join(out))
                                sys.exit(0)
    else:
        if not os.path.isfile(decls_path):
            sys.stderr.write(
                f"error: declaration index not found: {decls_path}\n"
                "Run `python -I -B tools/gln_index.py --repo /path/to/gln` first to generate index/decls.tsv.\n"
            )
            sys.exit(1)
        want = set(args)
        with open(decls_path, encoding="utf-8") as fh:
            rows = [r for r in csv.DictReader(fh, delimiter="\t") if r["name"] in want or r["short"] in want]
        for r in rows:
            with open(path_of(r["module"]), encoding="utf-8", errors="replace") as fh:
                lines = fh.read().split("\n")
            i = int(r["line"]) - 1
            j = i + 1
            while j < len(lines) and not DECL.match(lines[j]) and j - i < 400:
                j += 1
            emit(f"=== {r['name']}  ({r['module']}:{r['line']}, {r['kind']}, referenced in {r['refs']} files)\n")
            emit("\n".join(lines[max(0, i - 6) : j]) + "\n")
        if not rows:
            emit("no declaration with that name in decls.tsv\n")
    print("".join(out))


if __name__ == "__main__":
    main()
