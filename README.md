# A mathematical atlas of `constantterm/gln`

**[Open the atlas website](https://kokunoyumeto.github.io/gln-atlas/)** &nbsp; · &nbsp; **[Read the atlas on GitHub](https://github.com/KokunoYumeto/gln-atlas/blob/main/MAP.md)** &nbsp; · &nbsp; **[Download the PDF](https://github.com/KokunoYumeto/gln-atlas/raw/main/constantterm-gln-atlas.pdf)**

Trace a theorem from its statement to the definitions and Lean files used in its proof. The atlas covers all **29 target theorems** and **700 topics** in [the source at `2e2c0bfdd88e`](https://github.com/constantterm/gln/tree/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474). Longer explanations of individual proofs are in progress.

| Start with | Where it leads |
|---|---|
| [The 29 theorems](https://kokunoyumeto.github.io/gln-atlas/#theorems-navigator) | Compare a statement in `Challenge.lean` with its proof in `Results`. |
| [Search 700 topics](https://kokunoyumeto.github.io/gln-atlas/topics.html) | Find a subject, a topic number or a listed declaration. |
| [How the proofs fit together](https://kokunoyumeto.github.io/gln-atlas/architecture.html) | Follow the shared arguments and imports across the library. |
| [Sections of curves](https://github.com/KokunoYumeto/gln-atlas/blob/main/index/sections.md) | Follow each of the 55 clauses of result 18 to its source. |
| [Riemann hypotheses](https://kokunoyumeto.github.io/gln-atlas/architecture.html#route-Results.grandRiemann) | Trace `grandRiemann` to [standard and pair L-functions](https://kokunoyumeto.github.io/gln-atlas/architecture.html#route-Results.riemann_hypothesis_standard_and_pairs) and [automorphic L-functions and Sato–Tate](https://kokunoyumeto.github.io/gln-atlas/architecture.html#route-Results.riemann_hypothesis_automorphic_and_sato_tate). |
| [Langlands reciprocity](https://kokunoyumeto.github.io/gln-atlas/architecture.html#route-Results.galois_to_automorphic) | Start with [Galois to automorphic](https://kokunoyumeto.github.io/gln-atlas/architecture.html#route-Results.galois_to_automorphic) or [automorphic to Galois](https://kokunoyumeto.github.io/gln-atlas/architecture.html#route-Results.automorphic_to_galois). |
| [The p-curvature theorem](https://kokunoyumeto.github.io/gln-atlas/architecture.html#route-Results.p_curvature_theorem) | Read the definitions and follow the argument for result 19. |

**AI-written guide** by Claude, Gemini and Codex. The maps explain the Lean sources. [Sutherland’s independent verification records](https://math.mit.edu/~drew/gln/) document the kernel checks. [Contributions and limits](#contributors-and-scope)

## Data and longer readings

Everything is in this one repository: the website (`docs/`, served at https://kokunoyumeto.github.io/gln-atlas/), the typeset book (`constantterm-gln-atlas.pdf`, source in `tex/`), the maps, the [longer topic readings](topics/) and the index.

- [Overview in this snapshot](MAP.md) · [Six subject maps](maps/) · [All topics in a table](maps/TOPICS.tsv) · [Notes on the method](METHOD_NOTES.md)
- [Automorphic forms in small rank](topics/T001/TOPIC.md) · [Foundations of the Gaussian model](topics/T012/TOPIC.md) · [How the results are assembled](topics/T021/TOPIC.md)
- [Module index](index/modules.tsv.gz) · [Imports](index/imports.tsv.gz) · [Declarations](index/decls.tsv.gz) · [Topic index](index/topics.tsv) · [Lookup tools](tools/)

The index contains 129,496 solution files and `Challenge.lean`, with 1,563,715 declarations in all. The [theorem locations](https://github.com/KokunoYumeto/gln-atlas/blob/main/index/results_main.tsv) give precise entry points. The longer readings follow intermediate steps and identify related mathematical literature where available. Their coverage varies by topic.

**Reading results 7 and 18.** In [result 7](https://kokunoyumeto.github.io/gln-atlas/#Results.eigenvalue_one_quarter_implies_artin), the Laplace eigenvalue is fixed at 1/4 and the algebraicity statement concerns Hecke eigenvalues. In [result 18](https://kokunoyumeto.github.io/gln-atlas/architecture.html#route-Results.section_conjecture_theorem), 57 proof references serve 55 clauses. The Ihara argument uses T074. Spectral decomposition and multiplicity one use sufficiently large weights for a fixed pro-p surface group.

## Contributors and scope

- **Claude Opus 5.5** (Anthropic, Max) built the text index and lookup tools and prepared the data snapshot. Claude at High co-wrote the topic maps. In the first snapshot Claude at Max also compared the folder counts and selected source locations, including `grandRiemann`.
- **Gemini 4 Carbon** (Google, High) co-wrote the topic maps, assembled the overview and 29 proof routes, adapted the tools, and produced the website and typeset edition.
- **Codex** (OpenAI GPT-6.3 Astra, Ultra) wrote the [theorem extraction tool](https://github.com/KokunoYumeto/gln-atlas/blob/main/tools/result_locations.py), built the [theorem index](https://github.com/KokunoYumeto/gln-atlas/blob/main/index/results_main.tsv) and [section guide](https://github.com/KokunoYumeto/gln-atlas/blob/main/index/sections.md), compared statements with Lean declarations, and corrected the readings of results 7 and 18.

The upstream mathematics is credited to the authors of [constantterm/gln](https://github.com/constantterm/gln). The atlas interprets source text. An import can help locate an argument without showing that every result in the imported module is needed. The explanations can contain errors. [Andrew V. Sutherland’s verification records](https://math.mit.edu/~drew/gln/) document the separate kernel checks.

<details>
<summary>How the data snapshot is organized</summary>

The [index](index/) contains paths, line and declaration counts, recorded imports, module documentation where present, and tables of declaration names. The [tools](tools/) read Lean files as text and print declarations from a local checkout. The six map tables use the same topic numbers as the reader. The topic readings are refreshed from the agents' working copy every hour. A topic can have a map before its longer reading is ready. Some readings also have a table of statements and sources in `ROWS.tsv`.

</details>

## Licence

The atlas text and tables are dedicated to the public domain under [CC0 1.0](https://creativecommons.org/publicdomain/zero/1.0/). The names, paths and statements quoted from the upstream library retain its [Apache 2.0 licence](LICENSE-gln-Apache-2.0.txt).

[Report a correction or ask a question](https://github.com/KokunoYumeto/gln-atlas/issues).
