"""Index the 29 public Results theorems in constantterm/gln at 2e2c0bfdd88e.

The theorem statements must agree with the challenge. The name column is
a reading aid. It lists distinct explicit references spelled with a
qualified name in the proof, and direct aliases of other Results theorems.
It excludes local variables and projections, implicit dependencies and
transitive imports. This is a source comparison, not a Lean proof check.

AI-created by Codex (OpenAI GPT-6.3 Astra, Ultra). The original atlas
indexing tools and maps retain their credits in README.md.
"""
import argparse
import csv
import json
import re
from pathlib import Path


def declarations(text):
    """The three Results blocks in this snapshot use plain theorem declarations."""
    for block in re.finditer(r"(?ms)^namespace Results[ \t]*\n(.*?)^end Results[ \t]*$", text):
        for m in re.finditer(r"(?ms)^theorem (\w+)\b(.*?)(?=^theorem |\Z)", block[1]):
            statement, sep, body = m[2].partition(" :=")
            if not sep or not body.strip():
                raise ValueError(f"Unrecognized declaration of Results.{m[1]}")
            line = text.count("\n", 0, block.start(1) + m.start()) + 1
            yield m[1], line, " ".join(statement.split()), body.strip()


def proof_names(body, expected):
    # A numeral following a name is a projection. Single-letter heads
    # such as B.R.curve and G.inSpectrum_of_tempered are local variables
    # in this snapshot, not global namespaces. Keep Unicode subscripts.
    tokens = re.findall(r"(?<![\w.])(?:[A-Z]\w+(?:\.[^\W\d]\w*)+|@\w+)", body)
    names = []
    for token in tokens:
        if token.startswith("@"):
            if token[1:] not in expected:
                continue
            token = "Results." + token[1:]
        if token not in names:
            names.append(token)
    return "; ".join(names)


def rows(root, challenge):
    config = json.loads((root / "comparator.json").read_text(encoding="utf-8"))
    expected = [n[8:] for n in config["theorem_names"] if n.startswith("Results.")]
    if len(set(expected)) != 29 or len(expected) != 29:
        raise ValueError("Expected the 29 distinct Results theorems in comparator.json")
    solution = config["solution_module"]
    if solution != "Results.All":
        raise ValueError("Unexpected solution module")
    imports = (root / "Results/All.lean").read_text(encoding="utf-8").splitlines()
    spec = list(declarations(challenge.read_text(encoding="utf-8-sig")))
    if len(spec) != 29 or {r[0] for r in spec} != set(expected):
        raise ValueError("Missing or duplicate Results declaration in the challenge")
    proofs = {}
    for module in ("Results.Main", "Results.Definitions", "Results.Beyond"):
        if "import " + module not in imports:
            raise ValueError(f"{module} missing from {solution}")
        text = root.joinpath(*module.split(".")).with_suffix(".lean").read_text(encoding="utf-8")
        for name, line, statement, body in declarations(text):
            if name in proofs or name not in expected:
                raise ValueError(f"Duplicate or unexpected theorem Results.{name}")
            proofs[name] = (module, line, statement, body)
    result = []
    for name, target, statement, placeholder in spec:
        if name not in proofs or placeholder != "sorry":
            raise ValueError(f"Missing proof location or unexpected target for Results.{name}")
        module, line, actual, body = proofs[name]
        if statement != actual or re.search(r"\b(?:sorry|admit)\b", body):
            raise ValueError(f"Check statement and proof of Results.{name}")
        result.append((name, target, module, line, proof_names(body, expected)))
    return result


def write_tables(root, challenge, output, include_lines=False):
    data = rows(root, challenge)
    output.mkdir(parents=True, exist_ok=True)
    with (output / "results_main.tsv").open("w", encoding="utf-8", newline="") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(["theorem", "module", "line", "names_used_in_proof_rough"])
        writer.writerows((n, m, line, names) for n, _, m, line, names in data)
    if include_lines:
        with (output / "results.tsv").open("w", encoding="utf-8", newline="") as stream:
            writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
            writer.writerow(["theorem", "challenge_line", "module", "line", "names_used_in_proof"])
            writer.writerows(data)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, required=True, help="Local checkout of constantterm/gln")
    parser.add_argument("--challenge", type=Path, help="Default is Challenge.lean in the checkout")
    parser.add_argument("--out", type=Path, default=Path(__file__).resolve().parents[1] / "index")
    args = parser.parse_args()
    write_tables(args.repo, args.challenge or args.repo / "Challenge.lean", args.out)
