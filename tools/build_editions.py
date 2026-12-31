"""Deterministic generator for the GitHub Pages site (docs/) and compiled LaTeX PDF edition
(tex/constantterm-gln-atlas.tex + constantterm-gln-atlas.pdf) of the constantterm/gln mathematical atlas.

AI-created HTML and LaTeX edition builder by Gemini 4 Carbon at high effort.
AI-produced corrections to results 7 and 18 and the file counts by Codex (OpenAI GPT-6.3 Astra, Ultra).
Generated.

Usage:
    python -I -B -X utf8 tools/build_editions.py [--web-only | --tex-only] [--no-pdf]

The website uses the maps, MAP.md, index/sections.md and topics/T*/TOPIC.md with their ROWS.tsv tables.
Runs at most 1 sequential pdflatex process at BELOW_NORMAL_PRIORITY_CLASS on Windows.
"""
import argparse
import collections
import csv
import gzip
import html
import json
import os
import re
import shutil
import subprocess
import sys
import unicodedata

HERE = os.path.dirname(os.path.abspath(__file__))
REPO_ROOT = os.path.normpath(os.path.join(HERE, ".."))
MAPS_DIR = os.path.join(REPO_ROOT, "maps")
INDEX_DIR = os.path.join(REPO_ROOT, "index")
TOPICS_WALK_DIR = os.path.join(REPO_ROOT, "topics")
DOCS_DIR = os.path.join(REPO_ROOT, "docs")
TEX_DIR = os.path.join(REPO_ROOT, "tex")
TEX_BUILD_DIR = os.path.join(TEX_DIR, "build_tmp")

UPSTREAM_COMMIT = "2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474"
UPSTREAM_BLOB = f"https://github.com/constantterm/gln/blob/{UPSTREAM_COMMIT}"
UPSTREAM_TREE = f"https://github.com/constantterm/gln/tree/{UPSTREAM_COMMIT}"
SUTHERLAND_URL = "https://math.mit.edu/~drew/gln/"
GITHUB_REPO_URL = "https://github.com/KokunoYumeto/gln-atlas"
PDF_DOWNLOAD_URL = f"{GITHUB_REPO_URL}/raw/main/constantterm-gln-atlas.pdf"

# Canonical 29 Results.* challenge theorems verified directly against Challenge.lean and Results/{Main,Definitions,Beyond}.lean
RESULTS_29 = [
    {
        "num": 1,
        "name": "words",
        "category": "Automorphic & Langlands Functoriality",
        "challenge_line": 37621,
        "proof_module": "Results.Main",
        "proof_line": 111,
        "summary": "Foundational dictionary and compatibilities: existence of local Langlands data ($\\mathrm{LLC}$), completed $L$-function data, Flath tensor-product decomposition, agreement of local constants with Deligne's, comparison of Fontaine period rings, multiplicity one, and Frobenius elements at every place.",
        "entrypoints": ["MainClauses.ArithmeticGeometry.models", "MainClauses.ArithmeticGeometry.FlathDecomposition.result", "ReciprocityAllWeights.MainTheorems₅.rings", "ArtinSatoTate.sanFrob"],
        "key_topics": ["T021", "T035", "T094", "T113", "T277"],
    },
    {
        "num": 2,
        "name": "cusp_forms_are_covers",
        "category": "Automorphic & Langlands Functoriality",
        "challenge_line": 37627,
        "proof_module": "Results.Main",
        "proof_line": 122,
        "summary": "Every cuspidal eigenform $f$ of rank $n \\ge 1$ over every number field $K$ is realized as an irreducible $n$-dimensional unitary representation of every absolute Gaussian cover group matching Satake parameters almost everywhere ($\\mathrm{FormsAsCovers.Statement.IsCover}\\;f$), with place-by-place cover compatibility.",
        "entrypoints": ["GeneralLinearForms.MainTheorems₃.partial_all_number_fields_of_transfers", "Collection.Top.transfers", "FormsAsCovers.Summit.Main.every_form"],
        "key_topics": ["T006", "T028", "T041", "T045", "T073", "T094", "T643"],
    },
    {
        "num": 3,
        "name": "ramanujan_selberg",
        "category": "Automorphic & Langlands Functoriality",
        "challenge_line": 37630,
        "proof_module": "Results.Main",
        "proof_line": 127,
        "summary": "Generalized Ramanujan--Petersson and archimedean Selberg conjecture in every rank $n \\ge 1$ over every number field $F$ ($\\mathrm{Model.Ramanujan}$: local temperedness at all finite and archimedean places, $|z|=1$ for all unramified Satake roots), together with the Laplace eigenvalue bound $\\lambda_1 \\ge \\tfrac{1}{4}$ for classical weight-$0$ Maass cusp forms on $\\Gamma_0(N)$.",
        "entrypoints": ["MainClauses.ArithmeticGeometry.models", "MainClauses.ArithmeticGeometry.Eigen.result", "MainClauses.ArithmeticGeometry.Infinity.result", "MainClauses.ArithmeticGeometry.Congruence.result"],
        "key_topics": ["T034", "T006", "T001", "T097", "T004", "T021"],
    },
    {
        "num": 4,
        "name": "riemann_hypothesis_standard_and_pairs",
        "category": "L-Functions & Grand Riemann Hypothesis",
        "challenge_line": 37634,
        "proof_module": "Results.Main",
        "proof_line": 132,
        "summary": "Grand Riemann Hypothesis ($\\operatorname{Re}(s) = \\tfrac{1}{2}$ for all nontrivial zeros, entire order $\\le 1$ after clearing known poles at $s \\in \\{i\\tau, 1+i\\tau\\}$) for completed standard $\\mathrm{GL}_n$ and Rankin--Selberg $\\mathrm{GL}_n \\times \\mathrm{GL}_{n'}$ $L$-functions (unitary and non-unitary pairs) over every number field $F$, plus Mathlib's $\\mathrm{\\_root\\_.RiemannHypothesis}$ for $\\zeta(s)$.",
        "entrypoints": ["MainClauses.ArithmeticGeometry.grand_riemann_hypothesis_holds", "SectionsAndComplements.Close.NonUnitaryPairs.top", "MainClauses.ArithmeticGeometry.pairs", "GaussianFoundations.Main.riemann"],
        "key_topics": ["T012", "T028", "T277", "T004", "T035", "T021"],
    },
    {
        "num": 5,
        "name": "base_change_induction_strong_artin",
        "category": "Automorphic & Langlands Functoriality",
        "challenge_line": 37639,
        "proof_module": "Results.Main",
        "proof_line": 139,
        "summary": "Automorphic base change and automorphic induction for $\\mathrm{GL}_n$ along every finite extension $K/F$ of number fields (without solvability restrictions), strong Artin conjecture with GRH and image characterization ($\\mathrm{Model.StrongArtin}$), cyclic descent, and Clifford theory for $L$-group representations.",
        "entrypoints": ["MainClauses.ArithmeticGeometry.transfers_holds", "MainClauses.ArithmeticGeometry.descents", "ArtinAllFields.EF.heads"],
        "key_topics": ["T011", "T016", "T488", "T513", "T094", "T021"],
    },
    {
        "num": 6,
        "name": "purity_and_riemann_hypothesis",
        "category": "Galois, Motives & p-Adic Hodge Theory",
        "challenge_line": 37643,
        "proof_module": "Results.Main",
        "proof_line": 146,
        "summary": "Weight decomposition, entire order-$1$ completion, functional equation $\\xi(s) = \\eta\\overline{\\xi(w+1-\\bar s)}$, and Riemann Hypothesis ($\\operatorname{Re}(s) = \\tfrac{w+1}{2}$) for $\\ell$-adic Galois representations with $\\mathbb{Z}$-integral Frobenius characteristic polynomials ($\\mathrm{IntegralRep.Main}$), including true ramified inertia-invariant Euler factors at all primes $\\mathfrak{p} \\nmid \\ell$ ($\\mathrm{HasseWeilWithTrueFactors}$).",
        "entrypoints": ["MainClauses.IntegralRep.main", "FontaineMazurTheory.hasseWeilTrue", "MainClauses.ArithmeticGeometry.Purity.result"],
        "key_topics": ["T010", "T012", "T025", "T021"],
    },
    {
        "num": 7,
        "name": "eigenvalue_one_quarter_implies_artin",
        "definitions": [
            ("Maass forms and Hecke eigenvalues", 24885, 24898),
            ("Exponent condition", 18001, 18006),
            ("Artin polynomials away from the level", 18033, 18035),
        ],
        "category": "Automorphic & Langlands Functoriality",
        "challenge_line": 37647,
        "proof_module": "Results.Main",
        "proof_line": 152,
        "summary": "For a nonzero classical Maass cusp form of weight zero on $\\Gamma_0(N)$ with Laplace eigenvalue $1/4$ and simultaneous Hecke eigenvalues $a_n$, every $a_n$ with $n>0$ is algebraic over $\\mathbb{Q}$. The theorem also contains a rank-two converse and an Artin representation criterion. Under the exponent hypothesis in the latter, one irreducible two-dimensional representation with finite image matches the prescribed polynomials at all finite places away from the level.",
        "entrypoints": ["MainClauses.ArithmeticGeometry.MaassFormsAdelic.more", "MainClauses.ArithmeticGeometry.MaassFormsAdelic.result", "FiniteCoverTheory.Main.artin_at_every_prime", "MainClauses.ArithmeticGeometry.Congruence.result"],
        "key_topics": ["T037", "T080", "T047", "T021"],
    },
    {
        "num": 8,
        "name": "cusp_forms_equiv_irreducible_representations",
        "category": "Automorphic & Langlands Functoriality",
        "challenge_line": 37650,
        "proof_module": "Results.Main",
        "proof_line": 157,
        "summary": "Existence, uniqueness up to Frobenius-preserving isogeny, and Borel--Jacquet / Weil--Deligne compatibility of the global Langlands group over every number field $K$, inducing a bijection between cuspidal automorphic representations of $\\mathrm{GL}_n(\\mathbb{A}_K)$ and irreducible $n$-dimensional representations of the Langlands group.",
        "entrypoints": ["GeneralLinearForms.MainTheorems₃.all_number_fields_of_transfers", "GeneralLinearForms.MainStatements₂.theorem_and_complements_of_transfers", "ModelCorollaries.Statement.notEmpty"],
        "key_topics": ["T191", "T450", "T006", "T035", "T097", "T021"],
    },
    {
        "num": 9,
        "name": "functoriality_all_representations",
        "category": "Automorphic & Langlands Functoriality",
        "challenge_line": 37658,
        "proof_module": "Results.Main",
        "proof_line": 170,
        "summary": "General Langlands functoriality ($\\mathrm{LawsOfLifts}$, $\\mathrm{FunctorialLifts}$, Weil-form lifts, $\\ell$-adic lifts, and block lifts) along arbitrary continuous $L$-homomorphisms of $L$-groups over number fields.",
        "entrypoints": ["SectionsAndComplements.Close.LawsOfLifts.result", "MainClauses.ArithmeticGeometry.lGroups", "SectionsAndComplements.Close.FunctorialLifts.result"],
        "key_topics": ["T178", "T251", "T488", "T513", "T277", "T021"],
    },
    {
        "num": 10,
        "name": "galois_to_automorphic",
        "category": "Galois, Motives & p-Adic Hodge Theory",
        "challenge_line": 37661,
        "proof_module": "Results.Main",
        "proof_line": 174,
        "summary": "Fontaine--Mazur--Langlands Galois-to-automorphic reciprocity over every number field $F$: every geometric (almost everywhere unramified, de Rham above $\\ell$) $\\ell$-adic representation $\\rho : \\mathrm{Gal}(\\overline{F}/F) \\to \\mathrm{GL}_r(\\overline{\\mathbb{Q}}_\\ell)$ corresponds to a unique algebraic isobaric automorphic representation with local--global compatibility at all places and pure irreducible constituents.",
        "entrypoints": ["MainClauses.ArithmeticGeometry.Field.result", "MainClauses.ArithmeticGeometry.Place.result", "SectionsAndComplements.Close.Gs.automorphy"],
        "key_topics": ["T010", "T015", "T225", "T011", "T021"],
    },
    {
        "num": 11,
        "name": "riemann_hypothesis_automorphic_and_sato_tate",
        "category": "L-Functions & Grand Riemann Hypothesis",
        "challenge_line": 37664,
        "proof_module": "Results.Main",
        "proof_line": 178,
        "summary": "Grand Riemann Hypothesis for all functorial Langlands $L$-functions $L(s, r \\circ \\pi)$ and Weil-form lifts over every number field $F$, together with generalized Sato--Tate equidistribution in compact Sato--Tate subgroups of $\\mathrm{U}(r)$ for all geometric Galois and algebraic isobaric automorphic representations.",
        "entrypoints": ["MainClauses.ArithmeticGeometry.grand_riemann_langlands_lFunctions_holds", "SectionsAndComplements.Close.Gb.satoTate", "MainClauses.ArithmeticGeometry.Joint.result"],
        "key_topics": ["T012", "T025", "T488", "T564", "T021"],
    },
    {
        "num": 12,
        "name": "automorphic_to_galois",
        "category": "Galois, Motives & p-Adic Hodge Theory",
        "challenge_line": 37672,
        "proof_module": "Results.Main",
        "proof_line": 190,
        "summary": "Automorphic-to-Galois reciprocity in all weights (regular and irregular) over every number field $F$: attachment of compatible $\\ell$-adic Galois representations $\\rho_{\\pi,\\iota}$ to algebraic isobaric automorphic representations of $\\mathrm{GL}_r(\\mathbb{A}_F)$, with unramified, semistable, and crystalline local--global compatibility away from and above $\\ell$.",
        "entrypoints": ["MainClauses.ArithmeticGeometry.modelsAdic", "Collection.Top.reciprocity", "Collection.Top.semistablePlaces", "Collection.Top.conjugates"],
        "key_topics": ["T094", "T225", "T015", "T027", "T006", "T097", "T021"],
    },
    {
        "num": 13,
        "name": "arithmetic_representations_de_rham",
        "category": "Galois, Motives & p-Adic Hodge Theory",
        "challenge_line": 37677,
        "proof_module": "Results.Main",
        "proof_line": 198,
        "summary": "Pure-semisimple converse to Fontaine--Mazur ($\\mathrm{GlobalDeRham.ArithmeticRepresentationsAreDeRham}$): every continuous, semisimple, finitely ramified $\\overline{\\mathbb{Q}}_\\ell$-representation of $\\mathrm{Gal}(\\overline{F}/F)$ whose Frobenius characteristic polynomials outside $S$ have $\\mathbb{Z}$-integral coefficients and pure weight-$w$ Weil-number roots is de Rham at all places above $\\ell$.",
        "entrypoints": ["GlobalDeRham.arithmeticRepresentationsAreDeRham", "MainClauses.ArithmeticGeometry.WeightMonodromyEveryPrime.result"],
        "key_topics": ["T113", "T010", "T027", "T021"],
    },
    {
        "num": 14,
        "name": "weight_monodromy_theorem",
        "category": "Galois, Motives & p-Adic Hodge Theory",
        "challenge_line": 37681,
        "proof_module": "Results.Main",
        "proof_line": 203,
        "summary": "Deligne's weight--monodromy theorem ($\\ell \\ne p$) and Jannsen's $p$-adic potentially semistable weight--monodromy theorem ($\\ell = p$) for the étale cohomology $H^i_{\\mathrm{\\acute{e}t}}(X_{\\overline{F}}, \\overline{\\mathbb{Q}}_\\ell)$ of every smooth proper variety $X$ over $p$-adic fields and at all places of every number field.",
        "entrypoints": ["MainClauses.ArithmeticGeometry.Proper.weightMonodromy", "ReciprocityAllWeights.EtaleCohomologyOfVarieties.WeightMonodromyCohomology.whole"],
        "key_topics": ["T094", "T031", "T010", "T032", "T021"],
    },
    {
        "num": 15,
        "name": "artin_type_implies_artin",
        "category": "Galois, Motives & p-Adic Hodge Theory",
        "challenge_line": 37684,
        "proof_module": "Results.Main",
        "proof_line": 208,
        "summary": "Weight-zero finiteness ($\\mathrm{FontaineMazurTheory.WeightZeroImpliesFiniteImage}$) and Sen-theory classification: every geometric / Hodge--Tate weight-zero Artin-type $\\ell$-adic Galois representation over a number field has finite image.",
        "entrypoints": ["FontaineMazurTheory.weightZeroImpliesFiniteImage", "MainClauses.ArithmeticGeometry.artin_correspondence_holds", "SectionsAndComplements.Close.SenTheory.result"],
        "key_topics": ["T010", "T113", "T011", "T021"],
    },
    {
        "num": 16,
        "name": "weights_zero_one_iff_abelian_varieties",
        "category": "Galois, Motives & p-Adic Hodge Theory",
        "challenge_line": 37686,
        "proof_module": "Results.Main",
        "proof_line": 211,
        "summary": "Fontaine--Mazur and Langlands classification in weights $\\{0,1\\}$ ($\\mathrm{WeightsZeroOneIffAbelianVarieties}$): semisimple weight-$1$ $\\ell$-adic representations over a number field $K$ coincide up to isogeny with constituents of $\\ell$-adic Tate modules of abelian varieties over $K$ (via Faltings's theorem), in bijection with cuspidal automorphic forms of archimedean infinitesimal character entries $\\pm \\tfrac{1}{2}$.",
        "entrypoints": ["AbelianMotives.ClassicalResults₂.PeriodTheorem.faltings", "AbelianMotives.ClassicalResults₂.MainTheorems₄.abelian_main_theorem_ell_two", "AbelianMotives.ClassicalResults₂.WeightOneSystems.result"],
        "key_topics": ["T025", "T005", "T002", "T018", "T026", "T021"],
    },
    {
        "num": 17,
        "name": "hasse_weil_smooth_proper",
        "category": "Galois, Motives & p-Adic Hodge Theory",
        "challenge_line": 37692,
        "proof_module": "Results.Main",
        "proof_line": 223,
        "summary": "Hasse--Weil--Serre conjecture for every smooth proper variety $X$ over every number field $F$ (automorphy, meromorphic continuation, Serre archimedean $\\Gamma$-factors, functional equation $\\Lambda(s) = \\pm \\Lambda(i+1-s)$, and RH for $H^i_{\\mathrm{\\acute{e}t}}(X_{\\overline{F}}, \\overline{\\mathbb{Q}}_\\ell)$), together with Chow motives, Künneth projectors, and tensor motive properties.",
        "entrypoints": ["MainClauses.ArithmeticGeometry.Proper.lFunctions", "MainClauses.ArithmeticGeometry.Projector.result", "MainClauses.ArithmeticGeometry.Chow.motiveResult"],
        "key_topics": ["T094", "T031", "T025", "T013", "T021"],
    },
    {
        "num": 18,
        "name": "section_conjecture_theorem",
        "definitions": [
            ("Proper sections", 29493, 29501),
            ("Open sections", 35066, 35083),
            ("Birational sections", 35089, 35104),
            ("Geometric kernel and cusps", 36429, 36438),
            ("Layers", 37022, 37024),
            ("Reciprocity", 37127, 37136),
            ("Ihara isomorphism", 30478, 30485),
        ],
        "category": "Anabelian Geometry & Differential Equations",
        "challenge_line": 37699,
        "proof_module": "Results.Main",
        "proof_line": 234,
        "summary": "Over a number field, rational points on a smooth proper geometrically connected curve of genus $g \\ge 2$ correspond to sections up to geometric conjugacy. Such curves exist over every number field. On an open hyperbolic curve, a section determines a rational point or a rational cusp. A birational section of a smooth proper geometrically connected curve determines a rational point and a valuation above it. For each prime $p$, the geometrically pro-$p$ reciprocity criteria ask whether an extension comes from a curve. They test all layers at all levels. The theorem also includes a spectral decomposition and the Drinfeld-Ihara isomorphism $\\mathrm{Gal}(\\overline{\\mathbb{Q}}/\\mathbb{Q}) \\cong \\widehat{\\mathrm{GT}}$.",
        "entrypoints": ["SectionsAndComplements.sectionConjecture", "SectionsAndComplements.openConjecture", "SectionsAndComplements.birationalConjecture", "MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.iharaIsomorphism", "MainClauses.AnabelianReciprocity.ProP.proPReciprocityAtEveryPrime"],
        "key_topics": ["T159", "T040", "T044", "T068", "T069", "T074", "T005", "T002", "T026", "T021"],
    },
    {
        "num": 19,
        "name": "p_curvature_theorem",
        "category": "Anabelian Geometry & Differential Equations",
        "challenge_line": 37725,
        "proof_module": "Results.Main",
        "proof_line": 280,
        "summary": "Grothendieck's $p$-curvature conjecture ($\\mathrm{GrothendieckKatz.GrothendieckConjecture}$) and Katz's generic differential Galois Lie-algebra conjecture ($\\mathrm{KatzConjecture}$) for vector bundles with integrable connection on smooth integral schemes over characteristic-$0$ fields, together with affine-line, coordinate, and function-field forms.",
        "entrypoints": ["GrothendieckKatz.grothendieck", "GrothendieckKatz.katz", "PCurvatureTheory.grothendieck"],
        "key_topics": ["T071", "T047", "T021"],
    },
    {
        "num": 20,
        "name": "ramanujan",
        "category": "Composite Alias Theorems",
        "challenge_line": 37730,
        "proof_module": "Results.Main",
        "proof_line": 288,
        "summary": "Composite `type_of%` alias identical to `Results.ramanujan_selberg`.",
        "entrypoints": ["Results.ramanujan_selberg"],
        "key_topics": ["T034", "T006", "T021"],
    },
    {
        "num": 21,
        "name": "riemannForMotives",
        "category": "Composite Alias Theorems",
        "challenge_line": 37732,
        "proof_module": "Results.Main",
        "proof_line": 289,
        "summary": "Composite `type_of%` conjunction of `Results.purity_and_riemann_hypothesis`, `Results.galois_to_automorphic`, and `Results.hasse_weil_smooth_proper`.",
        "entrypoints": ["Results.purity_and_riemann_hypothesis", "Results.galois_to_automorphic", "Results.hasse_weil_smooth_proper"],
        "key_topics": ["T010", "T094", "T031", "T021"],
    },
    {
        "num": 22,
        "name": "automorphyOfMotives",
        "category": "Composite Alias Theorems",
        "challenge_line": 37734,
        "proof_module": "Results.Main",
        "proof_line": 290,
        "summary": "Composite `type_of%` conjunction of `Results.galois_to_automorphic` and `Results.hasse_weil_smooth_proper`.",
        "entrypoints": ["Results.galois_to_automorphic", "Results.hasse_weil_smooth_proper"],
        "key_topics": ["T010", "T094", "T031", "T021"],
    },
    {
        "num": 23,
        "name": "grandRiemann",
        "category": "Composite Alias Theorems",
        "challenge_line": 37736,
        "proof_module": "Results.Main",
        "proof_line": 291,
        "summary": "Composite `type_of%` conjunction of `Results.riemann_hypothesis_standard_and_pairs` and `Results.riemann_hypothesis_automorphic_and_sato_tate`.",
        "entrypoints": ["Results.riemann_hypothesis_standard_and_pairs", "Results.riemann_hypothesis_automorphic_and_sato_tate"],
        "key_topics": ["T012", "T028", "T277", "T021"],
    },
    {
        "num": 24,
        "name": "eigenvalueOneQuarter",
        "category": "Composite Alias Theorems",
        "challenge_line": 37738,
        "proof_module": "Results.Main",
        "proof_line": 292,
        "summary": "Composite `type_of%` conjunction of `Results.eigenvalue_one_quarter_implies_artin` and `Results.artin_type_implies_artin`.",
        "entrypoints": ["Results.eigenvalue_one_quarter_implies_artin", "Results.artin_type_implies_artin"],
        "key_topics": ["T037", "T010", "T021"],
    },
    {
        "num": 25,
        "name": "points_are_zeros_definition",
        "category": "Framework Non-Vacuity Validations",
        "challenge_line": 37753,
        "proof_module": "Results.Definitions",
        "proof_line": 59,
        "summary": "Spectral dictionary and non-vacuity validation ($\\mathrm{HardExampleExists}$, $\\mathrm{PresentationsExist}$) identifying Néron--Tate Hilbert-space eigenspaces of synthetic rational points of $y^2 = x^3 - x$ over Lie covers of the Gaussian field of integers with the critical-line zeros (with multiplicity) of $\\xi_{\\mathbb{Q}}(s)$ and unitary cover $L$-functions.",
        "entrypoints": ["GaussianFoundations.Points.main", "MainClauses.ArithmeticGeometry.Zeros.presentationsExist_holds"],
        "key_topics": ["T053", "T012", "T021"],
    },
    {
        "num": 26,
        "name": "shtukas_definition",
        "category": "Framework Non-Vacuity Validations",
        "challenge_line": 37755,
        "proof_module": "Results.Definitions",
        "proof_line": 62,
        "summary": "Existence and non-vacuity validation ($\\mathrm{NeBot}$, $\\mathrm{Crossings.\\kappa\\_spec}$) of synthetic number-field shtukas ($\\mathrm{AbelianMotives.Shtukas}$) on a measure-heighted flag system ($\\mathrm{HeightedPlaceSystem}$) satisfying Frobenius scaling, Galois-representation shtuka attachment, integral Lang spanning, and motivic positivity.",
        "entrypoints": ["AbelianMotives.shtukas", "GaussianFoundations.Crossings.κ_spec"],
        "key_topics": ["T025", "T012", "T021"],
    },
    {
        "num": 27,
        "name": "periodRings",
        "category": "Framework Non-Vacuity Validations",
        "challenge_line": 37757,
        "proof_module": "Results.Definitions",
        "proof_line": 65,
        "summary": "Construction and functorial comparison validation of Fontaine's $p$-adic Hodge period rings ($B_{\\mathrm{dR}}, B_{\\mathrm{cris}}, B_{\\mathrm{st}}$) and their comparison functors ($\\mathrm{Ring.Rings}$, $\\mathrm{Ring.Functors}$).",
        "entrypoints": ["MainClauses.ArithmeticGeometry.Ring.rings", "MainClauses.ArithmeticGeometry.Ring.functors"],
        "key_topics": ["T113", "T021"],
    },
    {
        "num": 28,
        "name": "arthurForm",
        "category": "Split Reductive Groups",
        "challenge_line": 37770,
        "proof_module": "Results.Beyond",
        "proof_line": 9,
        "summary": "Arthur-form unramified spectral parameter localization ($\\mathrm{ArthurRamanujanSplitReductive}$) and Langlands dual Lie-algebra existence and non-vacuity for Chevalley and split reductive groups over number fields.",
        "entrypoints": ["ArthurParameters.ramanujan_conjecture_arthur_form", "SectionsAndComplements.Close.SplitReductiveGroups.result", "ArthurParameters.DualLieAlgebra.exists_dual"],
        "key_topics": ["T049", "T021"],
    },
    {
        "num": 29,
        "name": "genericTempered",
        "category": "Split Reductive Groups",
        "challenge_line": 37775,
        "proof_module": "Results.Beyond",
        "proof_line": 15,
        "summary": "Shahidi's generic Ramanujan conjecture at Iwahori level ($\\mathrm{GenericIwahoriTemperedness}$): every generic Iwahori-spherical irreducible unitary representation of $G(E_v)$ weakly contained in $L^2(G(E)\\backslash G(\\mathbb{A}_E))$ for a split reductive group $G$ over a number field $E$ is tempered.",
        "entrypoints": ["ArthurParameters.generic_tempered_of_iwahori_fixed"],
        "key_topics": ["T049", "T021"],
    },
]


# ---------------------------------------------------------------------------
# Data Loading & Module Deep-Link Resolver
# ---------------------------------------------------------------------------

def load_valid_modules():
    gz_path = os.path.join(INDEX_DIR, "modules.txt.gz")
    tsv_path = os.path.join(INDEX_DIR, "modules.tsv")
    mods = set()
    if os.path.isfile(gz_path):
        with gzip.open(gz_path, "rt", encoding="utf-8") as fh:
            for line in fh:
                s = line.strip()
                if s:
                    mods.add(s)
    elif os.path.isfile(tsv_path):
        with open(tsv_path, encoding="utf-8") as fh:
            r = csv.reader(fh, delimiter="\t")
            next(r, None)
            for row in r:
                if row:
                    mods.add(row[0])
    return mods


def build_suffix_index(valid_mods):
    """Map last-2-segments suffix -> list of full module names for prefix-scoped resolution."""
    by_tail2 = collections.defaultdict(list)
    by_tail1 = collections.defaultdict(list)
    for m in valid_mods:
        parts = m.split(".")
        by_tail1[parts[-1]].append(m)
        if len(parts) >= 2:
            by_tail2[".".join(parts[-2:])].append(m)
    return by_tail1, by_tail2


def find_global_map_path():
    for p in (os.path.join(REPO_ROOT, "MAP.md"), os.path.join(MAPS_DIR, "MAP.md")):
        if os.path.isfile(p):
            return p
    return None


def find_sections_guide_path():
    p = os.path.join(INDEX_DIR, "sections.md")
    return p if os.path.isfile(p) else None


def discover_walkthroughs():
    """Return sorted list of completed Phase 2 walkthrough dicts from topics/<Txxx>/TOPIC.md (or topics/Txxx.md)."""
    items = []
    if not os.path.isdir(TOPICS_WALK_DIR):
        return items
    for entry in sorted(os.listdir(TOPICS_WALK_DIR)):
        sub = os.path.join(TOPICS_WALK_DIR, entry)
        if os.path.isdir(sub) and re.match(r"^T\d{3}$", entry):
            md_p = os.path.join(sub, "TOPIC.md")
            tsv_p = os.path.join(sub, "ROWS.tsv")
            if os.path.isfile(md_p):
                rows = []
                if os.path.isfile(tsv_p):
                    with open(tsv_p, encoding="utf-8") as fh:
                        rows = list(csv.DictReader(fh, delimiter="\t"))
                items.append({
                    "topic_id": entry,
                    "md_path": md_p,
                    "tsv_path": tsv_p if os.path.isfile(tsv_p) else None,
                    "html_file": f"topics/{entry}.html",
                    "gh_md": f"topics/{entry}/TOPIC.md",
                    "gh_tsv": f"topics/{entry}/ROWS.tsv" if os.path.isfile(tsv_p) else "",
                    "rows": rows,
                })
        elif entry.endswith(".md"):
            m = re.match(r"^(T\d{3})\b", entry)
            if m:
                tid = m.group(1)
                items.append({
                    "topic_id": tid,
                    "md_path": os.path.join(TOPICS_WALK_DIR, entry),
                    "tsv_path": None,
                    "html_file": f"topics/{entry[:-3]}.html",
                    "gh_md": f"topics/{entry}",
                    "gh_tsv": "",
                    "rows": [],
                })
    items.sort(key=lambda x: int(x["topic_id"][1:]))
    return items


def discover_maps():
    """Discover all maps/MAP_*.md (and optional maps/MAP.md) in canonical order."""
    entries = []
    for fn in sorted(os.listdir(MAPS_DIR)):
        if fn.startswith("MAP_") and fn.endswith(".md"):
            m = re.match(r"^MAP_(\d+)_(.*)\.md$", fn)
            num = int(m.group(1)) if m else 99
            label = m.group(2).replace("_", " / ") if m else fn[:-3]
            base = fn[:-3]
            tsv_fn = base + ".tsv"
            entries.append({
                "num": num,
                "md_file": fn,
                "tsv_file": tsv_fn if os.path.isfile(os.path.join(MAPS_DIR, tsv_fn)) else None,
                "html_file": f"maps/{base}.html",
                "base": base,
                "label": label,
            })
    entries.sort(key=lambda e: (e["num"], e["md_file"]))
    return entries


def load_topics_and_maps(map_entries):
    with open(os.path.join(INDEX_DIR, "topics.tsv"), encoding="utf-8") as fh:
        r = list(csv.DictReader(fh, delimiter="\t"))
    topics = {}
    for row in r:
        tid = row["topic_id"]
        topics[tid] = {
            "topic_id": tid,
            "prefix": row["prefix"],
            "top": row["prefix"].split(".")[0],
            "files": int(row["files"]),
            "lines": int(row["lines"]),
            "decls": int(row["decls"]),
            "most_referenced": row["most_referenced"],
            "mapped": False,
            "description": "",
            "main_declarations": "",
            "results_fed": "",
            "priority": "",
            "map_html": "",
            "map_base": "",
            "walkthrough_html": "",
        }

    for me in map_entries:
        if not me["tsv_file"]:
            continue
        p = os.path.join(MAPS_DIR, me["tsv_file"])
        with open(p, encoding="utf-8") as fh:
            for row in csv.DictReader(fh, delimiter="\t"):
                tid = row["topic_id"]
                if tid in topics:
                    t = topics[tid]
                    t["mapped"] = True
                    t["description"] = row["description"]
                    t["main_declarations"] = row["main_declarations"]
                    t["results_fed"] = row["results_fed"]
                    t["priority"] = row["priority"]
                    t["map_html"] = f"{me['html_file']}#{tid}"
                    t["map_base"] = me["base"]

    for wk in discover_walkthroughs():
        tid = wk["topic_id"]
        if tid in topics:
            topics[tid]["walkthrough_html"] = wk["html_file"]
            topics[tid]["walkthrough_rows"] = len(wk["rows"])

    return topics


def resolve_module_ref(mod_token, current_prefix, current_top_prefixes, valid_mods, by_tail1, by_tail2):
    """Resolve a module token (e.g. 'Results.Main', 'Results/Main.lean', '...EveryField.Main',
    'Statement.Codes', 'Challenge') to a verified path in constantterm/gln, or None if not unique/valid."""
    if not valid_mods:
        return None
    cand = mod_token.strip()
    if cand.startswith("..."):
        cand = cand[3:].lstrip(".")
    if cand.endswith(".lean"):
        cand = cand[:-5]
    cand = cand.replace("/", ".")
    if not cand or not re.match(r"^[A-Za-z_][A-Za-z0-9_.'\u2080-\u2089]*$", cand):
        return None

    # 1. Exact module match
    if cand in valid_mods:
        return cand.replace(".", "/") + ".lean"

    # 2. Direct child of current topic prefix
    if current_prefix:
        p_cand = f"{current_prefix}.{cand}"
        if p_cand in valid_mods:
            return p_cand.replace(".", "/") + ".lean"
        # Try parent prefixes of current_prefix
        parts = current_prefix.split(".")
        for k in range(len(parts) - 1, 0, -1):
            anc = ".".join(parts[:k]) + "." + cand
            if anc in valid_mods:
                return anc.replace(".", "/") + ".lean"

    # 3. Direct child of current map's top-level prefix(es)
    for top in current_top_prefixes:
        t_cand = f"{top}.{cand}"
        if t_cand in valid_mods:
            return t_cand.replace(".", "/") + ".lean"

    # 4. Suffix match strictly scoped within current_prefix (or current_top_prefixes) if unique
    parts = cand.split(".")
    pool = by_tail2.get(".".join(parts[-2:]), []) if len(parts) >= 2 else by_tail1.get(parts[-1], [])
    suffix_dot = "." + cand
    if current_prefix:
        scoped = [m for m in pool if m.startswith(current_prefix + ".") and (m == cand or m.endswith(suffix_dot))]
        if len(scoped) == 1:
            return scoped[0].replace(".", "/") + ".lean"
    if current_top_prefixes:
        scoped_top = [
            m for m in pool
            if any(m.startswith(tp + ".") for tp in current_top_prefixes) and (m == cand or m.endswith(suffix_dot))
        ]
        if len(scoped_top) == 1:
            return scoped_top[0].replace(".", "/") + ".lean"
    return None


# ---------------------------------------------------------------------------
# Unicode -> Pure-ASCII LaTeX Mapper (for zero missing-character pdflatex)
# ---------------------------------------------------------------------------

TEXT_UNICODE_MAP = {
    "\u2013": "--",
    "\u2014": "---",
    "\u2018": "`",
    "\u2019": "'",
    "\u201c": "``",
    "\u201d": "''",
    "\u2022": r"\textbullet{}",
    "\u2026": r"\ldots{}",
    "\u00a7": r"\S{}",
    "\u00a0": "~",
    "\u00b7": r"\textperiodcentered{}",
    "\u00e9": r"\'e",
    "\u00c9": r"\'E",
    "\u00e8": r"\`e",
    "\u00e0": r"\`a",
    "\u00e1": r"\'a",
    "\u00e4": r"\"a",
    "\u00c4": r"\"A",
    "\u00f3": r"\'o",
    "\u00f6": r"\"o",
    "\u00fc": r"\"u",
    "\u00ef": r"\"{\i}",
    "\u00ea": r"\^e",
    "\u00f4": r"\^o",
    "\u00df": r"\ss{}",
    "\u010c": r"\v{C}",
    "\u010d": r"\v{c}",
    "\u0141": r"\L{}",
    "\u0142": r"\l{}",
    "\u0150": r"\H{O}",
    "\u0151": r"\H{o}",
    "\u015b": r"\'s",
    "\u0101": r"\=a",
    "\u012b": r"\={\i}",
    "\u016b": r"\=u",
}

MATH_UNICODE_MAP = {
    # Greek lowercase
    "α": r"\alpha", "β": r"\beta", "γ": r"\gamma", "δ": r"\delta",
    "ε": r"\varepsilon", "ζ": r"\zeta", "η": r"\eta", "θ": r"\theta",
    "ι": r"\iota", "κ": r"\kappa", "λ": r"\lambda", "μ": r"\mu",
    "ν": r"\nu", "ξ": r"\xi", "π": r"\pi", "ρ": r"\rho",
    "σ": r"\sigma", "τ": r"\tau", "υ": r"\upsilon", "φ": r"\varphi",
    "χ": r"\chi", "ψ": r"\psi", "ω": r"\omega", "ϖ": r"\varpi",
    "ϑ": r"\vartheta", "ς": r"\varsigma", "ϵ": r"\epsilon", "ϕ": r"\phi",
    # Greek uppercase
    "Γ": r"\Gamma", "Δ": r"\Delta", "Θ": r"\Theta", "Λ": r"\Lambda",
    "Ξ": r"\Xi", "Π": r"\Pi", "Σ": r"\Sigma", "Υ": r"\Upsilon",
    "Φ": r"\Phi", "Ψ": r"\Psi", "Ω": r"\Omega",
    # Double-struck / blackboard
    "ℕ": r"\mathbb{N}", "ℤ": r"\mathbb{Z}", "ℚ": r"\mathbb{Q}",
    "ℝ": r"\mathbb{R}", "ℂ": r"\mathbb{C}", "ℍ": r"\mathbb{H}",
    "𝔸": r"\mathbb{A}", "𝔹": r"\mathbb{B}", "𝔽": r"\mathbb{F}",
    "𝔾": r"\mathbb{G}", "𝕂": r"\mathbb{K}", "𝕍": r"\mathbb{V}", "𝕜": r"\mathbf{k}",
    # Script / miscellaneous letterforms
    "ℓ": r"\ell", "ℛ": r"\mathcal{R}", "ℑ": r"\operatorname{Im}", "ℜ": r"\operatorname{Re}",
    # Subscripts & superscripts
    "₀": "_0", "₁": "_1", "₂": "_2", "₃": "_3", "₄": "_4",
    "₅": "_5", "₆": "_6", "₇": "_7", "₈": "_8", "₉": "_9",
    "₊": "_+", "₋": "_-", "ₐ": "_a", "ₑ": "_e", "ᵢ": "_i",
    "ⱼ": "_j", "ₖ": "_k", "ₗ": "_l", "ₘ": "_m", "ₙ": "_n",
    "ₒ": "_o", "ₚ": "_p", "ᵣ": "_r", "ₛ": "_s", "ₜ": "_t",
    "ᵤ": "_u", "ᵥ": "_v", "ₓ": "_x",
    "⁰": "^0", "¹": "^1", "²": "^2", "³": "^3", "⁴": "^4",
    "⁵": "^5", "⁶": "^6", "⁷": "^7", "⁸": "^8", "⁹": "^9",
    "⁻": "^-", "⁺": "^+", "ˣ": r"^{\times}", "ᵀ": r"^{\mathsf{T}}",
    "ᵐ": "^m", "ᵒ": "^o", "ᵖ": "^p", "ᶜ": "^c", "ᶠ": "^f",
    # Operators, relations, delimiters
    "→": r"\to", "←": r"\leftarrow", "↔": r"\leftrightarrow",
    "⟶": r"\longrightarrow", "⟵": r"\longleftarrow", "⟷": r"\longleftrightarrow",
    "⟹": r"\Longrightarrow", "⟸": r"\Longleftarrow", "⟺": r"\Longleftrightarrow",
    "↦": r"\mapsto", "↪": r"\hookrightarrow", "↠": r"\twoheadrightarrow",
    "⇒": r"\Rightarrow", "⇔": r"\Leftrightarrow", "⇑": r"\Uparrow",
    "⥤": r"\Rightarrow", "∀": r"\forall", "∃": r"\exists",
    "∧": r"\land", "∨": r"\lor", "¬": r"\neg",
    "∈": r"\in", "∉": r"\notin", "⊆": r"\subseteq", "⊇": r"\supseteq",
    "⊂": r"\subset", "⊃": r"\supset", "∪": r"\cup", "∩": r"\cap",
    "∅": r"\emptyset", "×": r"\times", "⊕": r"\oplus", "⊗": r"\otimes",
    "±": r"\pm", "⋀": r"\bigwedge",
    "⊓": r"\sqcap", "⊔": r"\sqcup", "∘": r"\circ", "∙": r"\bullet", "⬝": r"\bullet",
    "≃": r"\simeq", "≅": r"\cong", "≈": r"\approx", "≡": r"\equiv",
    "≠": r"\neq", "≤": r"\le", "≥": r"\ge", "≪": r"\ll", "≫": r"\gg",
    "∣": r"\mid", "∤": r"\nmid", "⧸": "/",
    "∞": r"\infty", "∑": r"\sum", "∏": r"\prod", "∫": r"\int",
    "⊥": r"\bot", "⊤": r"\top", "⊢": r"\vdash", "⊨": r"\models",
    "◁": r"\triangleleft", "▷": r"\triangleright",
    "‖": r"\|", "⟨": r"\langle", "⟩": r"\rangle", "·": r"\cdot",
}

CODE_TEX_MACRO_TO_UNICODE = {
    r"\alpha": "α", r"\beta": "β", r"\gamma": "γ", r"\delta": "δ",
    r"\varepsilon": "ε", r"\epsilon": "ϵ", r"\zeta": "ζ", r"\eta": "η",
    r"\theta": "θ", r"\vartheta": "ϑ", r"\iota": "ι", r"\kappa": "κ",
    r"\lambda": "λ", r"\mu": "μ", r"\nu": "ν", r"\xi": "ξ",
    r"\pi": "π", r"\varpi": "ϖ", r"\rho": "ρ", r"\sigma": "σ",
    r"\tau": "τ", r"\upsilon": "υ", r"\varphi": "φ", r"\phi": "ϕ",
    r"\chi": "χ", r"\psi": "ψ", r"\omega": "ω",
    r"\Gamma": "Γ", r"\Delta": "Δ", r"\Theta": "Θ", r"\Lambda": "Λ",
    r"\Xi": "Ξ", r"\Pi": "Π", r"\Sigma": "Σ", r"\Upsilon": "Υ",
    r"\Phi": "Φ", r"\Psi": "Ψ", r"\Omega": "Ω",
    r"\ell": "ℓ", r"\to": "→", r"\twoheadrightarrow": "↠", r"\implies": "⟹",
    r"\leftrightarrow": "↔", r"\cap": "∩", r"\cup": "∪", r"\cdot": "·",
    r"\circ": "∘", r"\bullet": "∙", r"\emptyset": "∅", r"\exists": "∃",
    r"\forall": "∀", r"\ge": "≥", r"\le": "≤", r"\in": "∈", r"\notin": "∉",
    r"\infty": "∞", r"\int": "∫", r"\land": "∧", r"\lor": "∨",
    r"\neq": "≠", r"\pm": "±", r"\prod": "∏", r"\simeq": "≃", r"\cong": "≅",
    r"\sum": "∑", r"\times": "×", r"\top": "⊤", r"\bot": "⊥", r"\bigwedge": "⋀",
    r"\mathbb{A}": "𝔸", r"\mathbb{C}": "ℂ", r"\mathbb{F}": "𝔽", r"\mathbb{K}": "𝕂",
    r"\mathbb{N}": "ℕ", r"\mathbb{Q}": "ℚ", r"\mathbb{R}": "ℝ", r"\mathbb{Z}": "ℤ",
    r"\mathcal{O}": "𝒪", r"\mathcal{U}": "𝒰",
}
CODE_TEX_MACRO_RE = re.compile(
    "|".join(re.escape(k) + r"(?![A-Za-z])" for k in sorted(CODE_TEX_MACRO_TO_UNICODE, key=len, reverse=True))
)


def normalize_lean_code_tex(s):
    if "\\" not in s:
        return s
    s = s.replace(r"\overline{\mathbb{Q}}", "ℚ\u0304")
    s = re.sub(r"\\(?:bar|overline)\{([A-Za-z])\}", lambda m: m.group(1) + "\u0304", s)
    s = re.sub(r"\\bar\s+([A-Za-z])\b", lambda m: m.group(1) + "\u0304", s)
    s = re.sub(r"\\mathrm\{([A-Za-z0-9_]+)\}", r"\1", s)
    return CODE_TEX_MACRO_RE.sub(lambda m: CODE_TEX_MACRO_TO_UNICODE[m.group(0)], s)


def math_alnum_to_latex(ch):
    """Map Unicode Mathematical Alphanumeric Symbols (U+1D400..U+1D7FF) to \\mathbf, \\mathcal, \\mathfrak, \\mathbb."""
    cp = ord(ch)
    if not (0x1D400 <= cp <= 0x1D7FF):
        return None
    norm = unicodedata.normalize("NFKD", ch)
    if not norm or not norm.isascii() or not norm.isalnum():
        return None
    # Bold: 1D400..1D433
    if 0x1D400 <= cp <= 0x1D433:
        return rf"\mathbf{{{norm}}}"
    # Script / Bold script: 1D49C..1D503
    if 0x1D49C <= cp <= 0x1D503:
        return rf"\mathcal{{{norm.upper()}}}" if norm.isupper() else rf"\mathcal{{{norm}}}"
    # Fraktur / Bold Fraktur: 1D504..1D537, 1D56C..1D59F
    if (0x1D504 <= cp <= 0x1D537) or (0x1D56C <= cp <= 0x1D59F):
        return rf"\mathfrak{{{norm}}}"
    # Double-struck: 1D538..1D56B
    if 0x1D538 <= cp <= 0x1D56B:
        return rf"\mathbb{{{norm}}}" if norm.isupper() else rf"\mathbf{{{norm}}}"
    return norm


def escape_latex_ascii_char(ch, in_code=False):
    if ch == "\\":
        return r"\textbackslash{}"
    if ch == "{":
        return r"\{"
    if ch == "}":
        return r"\}"
    if ch == "$":
        return r"\$"
    if ch == "&":
        return r"\&"
    if ch == "#":
        return r"\#"
    if ch == "%":
        return r"\%"
    if ch == "_":
        return r"\_\allowbreak{}" if in_code else r"\_"
    if ch == "^":
        return r"\textasciicircum{}"
    if ch == "~":
        return r"\textasciitilde{}"
    if not in_code:
        if ch == "/":
            return r"\slash{}"
    if in_code:
        if ch == "-":
            return "{-}"
        if ch == "`":
            return "{`}"
        if ch in (".", "/", ",", ";", ":"):
            return ch + r"\allowbreak{}"
        if ch in ("(", "["):
            return r"\allowbreak{}" + ch
    return ch


def text_or_code_to_latex(s, in_code=False):
    # Pre-compose combining macron U+0304 if attached to preceding letter or ℚ
    s = s.replace("ℚ\u0304", r"$\overline{\mathbb{Q}}$")
    s = re.sub(r"([A-Za-z])\u0304", lambda m: f"$\\bar{{{m.group(1)}}}$", s)
    if not in_code:
        # Convert paired straight ASCII double quotes in prose to typographic LaTeX quotes
        s = re.sub(r'"([^"\n]+)"', r"``\1''", s)
    out = []
    prev_ascii_lower_or_digit = False
    for ch in s:
        cp = ord(ch)
        if cp < 128:
            if in_code and prev_ascii_lower_or_digit and ("A" <= ch <= "Z"):
                out.append(r"\allowbreak{}")
            out.append(escape_latex_ascii_char(ch, in_code=in_code))
            prev_ascii_lower_or_digit = ("a" <= ch <= "z") or ("0" <= ch <= "9")
            continue
        prev_ascii_lower_or_digit = False
        if ch in TEXT_UNICODE_MAP:
            rep = TEXT_UNICODE_MAP[ch]
            if in_code and ch in ("\u2013", "\u2014"):
                rep = "{-}{-}"
            out.append(rep)
            continue
        if ch in MATH_UNICODE_MAP:
            mrep = MATH_UNICODE_MAP[ch]
            if mrep.startswith(("_", "^")):
                out.append(f"${{}}{mrep}$")
            else:
                out.append(f"${mrep}$")
            if in_code:
                out.append(r"\allowbreak{}")
            continue
        mal = math_alnum_to_latex(ch)
        if mal is not None:
            out.append(f"${mal}$")
            continue
        # Fallback NFKD decomposition for rare accented Latin characters
        nfkd = unicodedata.normalize("NFKD", ch)
        ascii_only = "".join(c for c in nfkd if ord(c) < 128)
        if ascii_only:
            out.append("".join(escape_latex_ascii_char(c, in_code=in_code) for c in ascii_only))
        else:
            out.append(f"[U+{cp:04X}]")
    return "".join(out)


def _break_long_mathrm(m):
    cmd = m.group(1)
    body = m.group(2)
    if len(body) <= 14 or "\\" in body.replace(r"\_", ""):
        return m.group(0)
    # Split long qualified/CamelCase \mathrm{Foo.BarBaz_qux} into breakable \mathrm{...}\allowbreak segments
    tokens = re.findall(r"[A-Z]?[a-z0-9']+|[A-Z]+(?=[A-Z][a-z]|\b)|\\_|[^A-Za-z0-9\\]+|\\.", body)
    if len(tokens) <= 1:
        return m.group(0)
    return r"\allowbreak{}".join(rf"\{cmd}{{{t}}}" for t in tokens if t)


def _text_backtick_to_mathtt(m):
    tokens = m.group(1).strip().split()
    parts = []
    for tok in tokens:
        if tok == "Ω":
            parts.append(r"\Omega")
        elif tok.endswith("₂"):
            parts.append(rf"\mathtt{{{tok[:-1]}}}_2")
        elif len(tok) == 1 and tok.isalpha():
            parts.append(tok)
        else:
            parts.append(rf"\mathtt{{{tok.replace('_', r'\_')}}}")
    return r"\;".join(parts)


def sanitize_math_span_for_latex(math_inner, is_display=False):
    """Clean non-ASCII glyphs inside $...$ or $$...$$ and add gentle breakpoints on ultra-long identifiers."""
    math_inner = re.sub(r"\\text\{`([^`]+)`\}", _text_backtick_to_mathtt, math_inner)
    math_inner = math_inner.replace(r"\text{ét}", r"\text{\'et}")
    math_inner = math_inner.replace(r"\text{Čech}", r"\text{\v{C}ech}")
    math_inner = re.sub(r"([A-Za-z])\u0304", lambda m: rf"\bar{{{m.group(1)}}}", math_inner)
    out = []
    for ch in math_inner:
        cp = ord(ch)
        if cp < 128:
            out.append(ch)
        elif ch in ("\u2013", "\u2014", "\u2212"):
            out.append("-")
        elif ch == "\u2019":
            out.append("'")
        elif ch == "\u00a0":
            out.append(" ")
        elif ch in MATH_UNICODE_MAP:
            mrep = MATH_UNICODE_MAP[ch]
            out.append(mrep + (" " if mrep.startswith("\\") and mrep[-1].isalpha() else ""))
        elif ch in TEXT_UNICODE_MAP:
            out.append(rf"\text{{{TEXT_UNICODE_MAP[ch]}}}")
        else:
            mal = math_alnum_to_latex(ch)
            if mal is not None:
                out.append(mal + " ")
            else:
                nfkd = unicodedata.normalize("NFKD", ch)
                out.append("".join(c for c in nfkd if ord(c) < 128))
    res = "".join(out)
    # Move trailing subscript _k (from Unicode ₀..₉) outside \mathtt{...}/\mathrm{...}, and escape any internal bare _
    res = re.sub(r"\\(mathrm|mathtt|operatorname|mathsf)\{([^{}]+?)(?<!\\)_([0-9a-z])\}", r"\\\1{\2}_\3", res)
    res = re.sub(
        r"\\(mathrm|mathtt|operatorname|mathsf)\{([^{}]+)\}",
        lambda m: f"\\{m.group(1)}{{" + re.sub(r"(?<!\\)_", r"\_", m.group(2)) + "}",
        res,
    )
    if not is_display:
        res = re.sub(r"\\(mathrm|mathtt|operatorname)\{([^{}]+)\}", _break_long_mathrm, res)
        res = re.sub(r"(?<!\\)/", r"/\\allowbreak{}", res)
    return res


# ---------------------------------------------------------------------------
# Inline Markdown Scanner (Shared Tokenization Logic for HTML and LaTeX)
# ---------------------------------------------------------------------------

INLINE_TOKEN_RE = re.compile(
    r"(?P<code>`+[^`]+`+)"
    r"|(?P<dmath>\$\$[\s\S]+?\$\$)"
    r"|(?P<imath>(?<!\\)\$[^$\n]+?(?<!\\)\$)"
    r"|(?P<link>\[(?P<ltxt>[^\]]+)\]\((?P<lurl>[^)\s]+)\))"
    r"|(?P<boldital>\*\*\*(?=\S)([\s\S]+?)(?<=\S)\*\*\*)"
    r"|(?P<bold>\*\*(?=\S)([\s\S]+?)(?<=\S)\*\*)"
    r"|(?P<ital>\*(?=\S)([^*\n]+?)(?<=\S)\*)"
)


def inline_md_to_latex(text):
    out = []
    pos = 0
    for m in INLINE_TOKEN_RE.finditer(text):
        if m.start() > pos:
            out.append(text_or_code_to_latex(text[pos : m.start()], in_code=False))
        if m.group("code"):
            raw_c = normalize_lean_code_tex(m.group("code").strip("`"))
            out.append(rf"\leancode{{{text_or_code_to_latex(raw_c, in_code=True)}}}")
        elif m.group("dmath"):
            inner = sanitize_math_span_for_latex(m.group("dmath")[2:-2].strip(), is_display=True)
            out.append(rf"\fitdisplay{{{inner}}}")
        elif m.group("imath"):
            inner = sanitize_math_span_for_latex(m.group("imath")[1:-1], is_display=False)
            out.append(f"${inner}$")
        elif m.group("link"):
            ltxt = inline_md_to_latex(m.group("ltxt"))
            lurl = m.group("lurl")
            if lurl.startswith(("http://", "https://")):
                safe_url = lurl.replace("%", r"\%").replace("#", r"\#")
                out.append(rf"\href{{{safe_url}}}{{{ltxt}}}")
            else:
                out.append(ltxt)
        elif m.group("boldital"):
            inner = m.group("boldital")[3:-3]
            out.append(rf"\textbf{{\textit{{{inline_md_to_latex(inner)}}}}}")
        elif m.group("bold"):
            inner = m.group("bold")[2:-2]
            out.append(rf"\textbf{{{inline_md_to_latex(inner)}}}")
        elif m.group("ital"):
            inner = m.group("ital")[1:-1]
            out.append(rf"\textit{{{inline_md_to_latex(inner)}}}")
        pos = m.end()
    if pos < len(text):
        out.append(text_or_code_to_latex(text[pos:], in_code=False))
    return "".join(out)


CODE_MOD_LINE_RE = re.compile(
    r"^(?P<mod>(?:\.\.\.)?[A-Za-z_][A-Za-z0-9_./'\u2080-\u2089]*(?:\.lean)?)"
    r"(?::(?P<l1>\d+)(?:[-–]+(?P<l2>\d+))?(?:,\s*\d+)*)?$"
)
TOPIC_CODE_RE = re.compile(r"^(?P<tid>T\d{3})(?:\s+(?P<rest>.+))?$")
PLAIN_TOPIC_RE = re.compile(r"\b(T[0-6]\d{2}|T700)\b")


def format_code_span_html(raw_c, current_prefix, current_top_prefixes, topics, valid_mods, by_tail1, by_tail2, rel_root):
    disp_c = normalize_lean_code_tex(raw_c)
    esc = html.escape(disp_c)
    # 1. Check `T012` or `T012 Foundations`
    mt = TOPIC_CODE_RE.match(raw_c.strip())
    if mt and mt.group("tid") in topics:
        tid = mt.group("tid")
        tinfo = topics[tid]
        href = f"{rel_root}{tinfo['map_html']}" if tinfo["mapped"] else f"{rel_root}topics.html?q={tid}"
        return f'<a class="code-link topic-ref" href="{html.escape(href)}" title="{html.escape(tinfo["prefix"])}"><code>{esc}</code></a>'

    # 2. Check `Module.Path:line` or `Module/Path.lean:line` or exact `Module.Path`
    mm = CODE_MOD_LINE_RE.match(raw_c.strip())
    if mm:
        mod_tok = mm.group("mod")
        l1 = mm.group("l1")
        l2 = mm.group("l2")
        # Require either explicit :line, .lean suffix, or >= 2 dot/slash segments so short names like `Lin` don't link
        if l1 or mod_tok.endswith(".lean") or ("." in mod_tok) or ("/" in mod_tok) or mod_tok == "Challenge":
            rel_lean = resolve_module_ref(
                mod_tok, current_prefix, current_top_prefixes, valid_mods, by_tail1, by_tail2
            )
            if rel_lean:
                frag = ""
                if l1 and l2:
                    frag = f"#L{l1}-L{l2}"
                elif l1:
                    frag = f"#L{l1}"
                url = f"{UPSTREAM_BLOB}/{rel_lean}{frag}"
                return f'<a class="code-link lean-src-link" href="{html.escape(url)}" target="_blank" rel="noopener" title="{html.escape(rel_lean + frag)}"><code>{esc}</code></a>'

    return f"<code>{esc}</code>"


def linkify_plain_topics_html(escaped_text, topics, rel_root):
    def repl(m):
        tid = m.group(1)
        if tid not in topics:
            return tid
        tinfo = topics[tid]
        href = f"{rel_root}{tinfo['map_html']}" if tinfo["mapped"] else f"{rel_root}topics.html?q={tid}"
        return f'<a class="topic-pill-inline" href="{html.escape(href)}" title="{html.escape(tinfo["prefix"])}">{tid}</a>'

    return PLAIN_TOPIC_RE.sub(repl, escaped_text)


def inline_md_to_html(text, current_prefix, current_top_prefixes, topics, valid_mods, by_tail1, by_tail2, rel_root):
    out = []
    pos = 0
    for m in INLINE_TOKEN_RE.finditer(text):
        if m.start() > pos:
            out.append(linkify_plain_topics_html(html.escape(text[pos : m.start()]), topics, rel_root))
        if m.group("code"):
            raw_c = m.group("code").strip("`")
            out.append(
                format_code_span_html(
                    raw_c, current_prefix, current_top_prefixes, topics, valid_mods, by_tail1, by_tail2, rel_root
                )
            )
        elif m.group("dmath"):
            out.append(f'<span class="math-display">{html.escape(m.group("dmath"))}</span>')
        elif m.group("imath"):
            out.append(f'<span class="math-inline">{html.escape(m.group("imath"))}</span>')
        elif m.group("link"):
            ltxt = inline_md_to_html(
                m.group("ltxt"), current_prefix, current_top_prefixes, topics, valid_mods, by_tail1, by_tail2, rel_root
            )
            ltxt = re.sub(r"</?a\b[^>]*>", "", ltxt)
            lurl = m.group("lurl")
            if lurl.endswith(".md"):
                lurl = lurl[:-3] + ".html"
            elif ".md#" in lurl:
                lurl = lurl.replace(".md#", ".html#")
            ext = ' target="_blank" rel="noopener"' if lurl.startswith(("http://", "https://")) else ""
            out.append(f'<a href="{html.escape(lurl)}"{ext}>{ltxt}</a>')
        elif m.group("boldital"):
            inner = inline_md_to_html(
                m.group("boldital")[3:-3],
                current_prefix,
                current_top_prefixes,
                topics,
                valid_mods,
                by_tail1,
                by_tail2,
                rel_root,
            )
            out.append(f"<strong><em>{inner}</em></strong>")
        elif m.group("bold"):
            inner = inline_md_to_html(
                m.group("bold")[2:-2],
                current_prefix,
                current_top_prefixes,
                topics,
                valid_mods,
                by_tail1,
                by_tail2,
                rel_root,
            )
            out.append(f"<strong>{inner}</strong>")
        elif m.group("ital"):
            inner = inline_md_to_html(
                m.group("ital")[1:-1],
                current_prefix,
                current_top_prefixes,
                topics,
                valid_mods,
                by_tail1,
                by_tail2,
                rel_root,
            )
            out.append(f"<em>{inner}</em>")
        pos = m.end()
    if pos < len(text):
        out.append(linkify_plain_topics_html(html.escape(text[pos:]), topics, rel_root))
    return "".join(out)


# ---------------------------------------------------------------------------
# Block-Level Markdown AST Parser (Headings, Paragraphs, Lists, Tables, $$)
# ---------------------------------------------------------------------------

def split_table_row(line):
    s = line.strip()
    if s.startswith("|"):
        s = s[1:]
    if s.endswith("|"):
        s = s[:-1]
    cells = []
    cur = []
    in_code = False
    in_math = False
    i = 0
    while i < len(s):
        ch = s[i]
        if ch == "`":
            in_code = not in_code
            cur.append(ch)
        elif ch == "$" and not in_code and (i == 0 or s[i - 1] != "\\"):
            in_math = not in_math
            cur.append(ch)
        elif ch == "|" and not in_code and not in_math:
            cells.append("".join(cur).strip())
            cur = []
        else:
            cur.append(ch)
        i += 1
    cells.append("".join(cur).strip())
    return cells


def parse_markdown_blocks(md_text):
    """Parse clean Markdown into a sequence of block dicts:
    heading, hr, math, table, list, para."""
    lines = md_text.splitlines()
    blocks = []
    i = 0
    n = len(lines)

    while i < n:
        line = lines[i]
        stripped = line.strip()

        if not stripped:
            i += 1
            continue

        # Horizontal rule
        if re.match(r"^-{3,}\s*$", stripped):
            blocks.append({"type": "hr"})
            i += 1
            continue

        # Heading
        mh = re.match(r"^(#{1,6})\s+(.*)$", line)
        if mh:
            blocks.append({"type": "heading", "level": len(mh.group(1)), "text": mh.group(2).strip()})
            i += 1
            continue

        # Display math block $$ ... $$
        if stripped.startswith("$$"):
            if stripped.endswith("$$") and len(stripped) > 4:
                blocks.append({"type": "math", "math": stripped[2:-2].strip()})
                i += 1
                continue
            math_lines = [stripped[2:]]
            i += 1
            while i < n:
                sl = lines[i].strip()
                if sl.endswith("$$"):
                    math_lines.append(sl[:-2])
                    i += 1
                    break
                math_lines.append(lines[i])
                i += 1
            blocks.append({"type": "math", "math": "\n".join(math_lines).strip()})
            continue

        # Table block
        if stripped.startswith("|") and i + 1 < n and re.match(r"^\s*\|[\s:\-|]+\|\s*$", lines[i + 1]):
            header_cells = split_table_row(lines[i])
            align_cells = split_table_row(lines[i + 1])
            aligns = []
            for ac in align_cells:
                ac = ac.strip()
                if ac.startswith(":") and ac.endswith(":"):
                    aligns.append("center")
                elif ac.endswith(":"):
                    aligns.append("right")
                else:
                    aligns.append("left")
            i += 2
            rows = []
            while i < n and lines[i].strip().startswith("|"):
                rows.append(split_table_row(lines[i]))
                i += 1
            blocks.append({"type": "table", "header": header_cells, "aligns": aligns, "rows": rows})
            continue

        # List block (supports 1-level nested sublists via indentation >= 2 spaces)
        ml = re.match(r"^(?P<indent>\s*)(?P<marker>[-*]|\d+\.)\s+(?P<body>.*)$", line)
        if ml:
            base_indent = len(ml.group("indent"))
            ordered = ml.group("marker").endswith(".")
            items = []
            while i < n:
                l_cur = lines[i]
                if not l_cur.strip():
                    # Look ahead to see if next non-blank line continues list at >= base_indent
                    k = i + 1
                    while k < n and not lines[k].strip():
                        k += 1
                    if k < n and re.match(r"^\s*(?:[-*]|\d+\.)\s+", lines[k]):
                        m_next = re.match(r"^(\s*)(?:[-*]|\d+\.)\s+", lines[k])
                        if len(m_next.group(1)) >= base_indent:
                            i = k
                            continue
                    break
                m_item = re.match(r"^(?P<indent>\s*)(?P<marker>[-*]|\d+\.)\s+(?P<body>.*)$", l_cur)
                if m_item:
                    ind = len(m_item.group("indent"))
                    if ind == base_indent:
                        items.append({"text_lines": [m_item.group("body")], "subitems": [], "sub_ordered": False})
                        i += 1
                        continue
                    elif ind > base_indent and items:
                        items[-1]["sub_ordered"] = m_item.group("marker").endswith(".")
                        items[-1]["subitems"].append([m_item.group("body")])
                        i += 1
                        continue
                    else:
                        break
                elif l_cur.startswith(" " * (base_indent + 2)) and items:
                    if items[-1]["subitems"]:
                        items[-1]["subitems"][-1].append(l_cur.strip())
                    else:
                        items[-1]["text_lines"].append(l_cur.strip())
                    i += 1
                    continue
                else:
                    break
            blocks.append({"type": "list", "ordered": ordered, "items": items})
            continue

        # Paragraph block (Watch for inline $$ display math embedded inside a paragraph line)
        para_lines = []
        while i < n:
            l_cur = lines[i]
            sc = l_cur.strip()
            if not sc:
                break
            if (
                sc.startswith("#")
                or re.match(r"^-{3,}\s*$", sc)
                or sc.startswith("$$")
                or (sc.startswith("|") and i + 1 < n and re.match(r"^\s*\|[\s:\-|]+\|\s*$", lines[i + 1]))
                or re.match(r"^\s*(?:[-*]|\d+\.)\s+", l_cur)
            ):
                break
            para_lines.append(sc)
            i += 1
        if para_lines:
            blocks.append({"type": "para", "text": " ".join(para_lines)})

    return blocks


ARTIN_BOOKMARKS = {
    "4-1-artinconjecture-allfields-18-topics-4-579-files-603-796-line": "4-1-artinconjecture-allfields-18-topics-4-879-files-603-796-line",
    "4-3-artinconjecture-galoisfields-33-topics-11-867-files-1-160-49": "4-3-artinconjecture-galoisfields-33-topics-13-200-files-1-160-49",
    "4-4-artinconjecture-allfieldsproofs-36-topics-4-070-files-496-40": "4-4-artinconjecture-allfieldsproofs-36-topics-3-737-files-496-40"
}


def slugify(text):
    clean = re.sub(r"[`*$\\{}]", "", text)
    slug = re.sub(r"[^a-zA-Z0-9]+", "-", clean).strip("-").lower()
    return slug[:64] or "section"


# ---------------------------------------------------------------------------
# TSV Formula Helper for Web Cards & LaTeX Tables
# ---------------------------------------------------------------------------

_PROSE_ACCENT_PAIRS = [
    (r"\'e", "é"), (r"\'E", "É"), (r"\`e", "è"), (r"\`a", "à"), (r"\'a", "á"),
    (r"\^e", "ê"), (r"\^o", "ô"), (r"\"o", "ö"), (r"\"u", "ü"), (r"\"a", "ä"),
    (r"\"A", "Ä"), (r"\'o", "ó"), (r"\'c", "ć"), (r"\'s", "ś"), (r"\aa{}", "å"),
    (r"\v{C}", "Č"), (r"\v{c}", "č"), (r"\v{s}", "š"), (r"\v{z}", "ž"),
    (r"\H{o}", "ő"), (r"\H{O}", "Ő"), (r"\l{}", "ł"), (r"\L{}", "Ł"), (r"\ss{}", "ß"),
]


_HYBRID_SPAN_TOKEN_RE = re.compile(
    r"(?P<math>(?<!\\)\$[^$\n]+?(?<!\\)\$)"
    r"|(?P<code>`[^`\n$]+?`)"
    r"|(?P<hybrid>`(?P<hbody>[^`\n$]*\\[A-Za-z]+[^`\n$]*)\$)"
)


def _fix_hybrid_code_math_lines(md_text):
    """Repair rare single-line typos where a math span opened with ` and closed with $ (e.g. T221, T263)."""
    fixed_lines = []
    for line in md_text.split("\n"):
        if line.count("`") % 2 == 1 and len(re.findall(r"(?<!\\)\$", line)) % 2 == 1:
            out = []
            pos = 0
            repaired = False
            for m in _HYBRID_SPAN_TOKEN_RE.finditer(line):
                out.append(line[pos : m.start()])
                if m.group("hybrid") and not repaired:
                    out.append("$" + m.group("hbody") + "$")
                    repaired = True
                else:
                    out.append(m.group(0))
                pos = m.end()
            out.append(line[pos:])
            candidate = "".join(out)
            if repaired and candidate.count("`") % 2 == 0 and len(re.findall(r"(?<!\\)\$", candidate)) % 2 == 0:
                line = candidate
        fixed_lines.append(line)
    return "\n".join(fixed_lines)


def _normalize_prose_accents_for_web(md_text):
    """Convert raw LaTeX prose quotes/accents (such as ``...'', \\`a, \\`e) outside $...$ math before Markdown scanning."""
    md_text = _fix_hybrid_code_math_lines(md_text)
    parts = re.split(r"(\$\$[\s\S]+?\$\$|(?<!\\)\$[^$\n]+?(?<!\\)\$)", md_text)
    out = []
    for idx, part in enumerate(parts):
        if idx % 2 == 1:
            out.append(part)
        else:
            s = re.sub(r"``([^`\n']+?)''", r'"\1"', part)
            for src, dst in _PROSE_ACCENT_PAIRS:
                s = s.replace(src, dst)
            out.append(s)
    return "".join(out)


def tsv_cell_to_html(s):
    """Convert TSV cell containing \\texttt{...}, \\_, and $...$ math to clean HTML for KaTeX."""
    s = _normalize_prose_accents_for_web(s)
    # Replace \texttt{...} outside $...$ with <code>...</code>
    parts = re.split(r"(\$[^$]+\$)", s)
    out = []
    for idx, pt in enumerate(parts):
        if idx % 2 == 1:
            out.append(html.escape(pt))
        else:
            pos = 0
            for m in re.finditer(r"\\texttt\{([^{}]*(?:\{[^{}]*\}[^{}]*)*)\}", pt):
                if m.start() > pos:
                    raw_t = pt[pos : m.start()].replace(r"\&", "&").replace(r"\_", "_")
                    out.append(html.escape(raw_t))
                code_inner = m.group(1).replace(r"\_", "_").replace("$_2$", "₂").replace("$_3$", "₃").replace("$_4$", "₄").replace("$_5$", "₅")
                out.append(f"<code>{html.escape(code_inner)}</code>")
                pos = m.end()
            if pos < len(pt):
                raw_t = pt[pos:].replace(r"\&", "&").replace(r"\_", "_")
                out.append(html.escape(raw_t))
    return "".join(out)


# ---------------------------------------------------------------------------
# Part A: Build GitHub Pages Static Site (docs/)
# ---------------------------------------------------------------------------

STYLE_CSS = """/* Academic Mathematical Typography & Responsive Layout for constantterm-gln-atlas */
:root {
  --bg: #fcfbf9;
  --bg-alt: #f3f1ec;
  --bg-card: #ffffff;
  --fg: #1b1e23;
  --fg-muted: #57606a;
  --border: #d8d4cb;
  --accent: #1a4b84;
  --accent-soft: #e8eff7;
  --code-bg: #f1efe9;
  --code-fg: #1f2937;
  --link-src: #0f5394;
  --badge-p1-bg: #fde8e8; --badge-p1-fg: #9b1c1c;
  --badge-p2-bg: #fef3c7; --badge-p2-fg: #92400e;
  --badge-p3-bg: #e0f2fe; --badge-p3-fg: #075985;
  --badge-p4-bg: #f3f4f6; --badge-p4-fg: #374151;
  --badge-ok-bg: #dcfce7; --badge-ok-fg: #166534;
  --badge-wip-bg: #f3e8ff; --badge-wip-fg: #6b21a8;
  --shadow: 0 1px 3px rgba(0, 0, 0, 0.06);
}
[data-theme="dark"] {
  --bg: #121417;
  --bg-alt: #1a1d22;
  --bg-card: #181b20;
  --fg: #e5e7eb;
  --fg-muted: #9ca3af;
  --border: #2e343d;
  --accent: #7ab3ef;
  --accent-soft: #1e2a3a;
  --code-bg: #22262e;
  --code-fg: #e2e8f0;
  --link-src: #82baff;
  --badge-p1-bg: #3b1818; --badge-p1-fg: #fca5a5;
  --badge-p2-bg: #3a2a10; --badge-p2-fg: #fcd34d;
  --badge-p3-bg: #132c3d; --badge-p3-fg: #7dd3fc;
  --badge-p4-bg: #262a32; --badge-p4-fg: #d1d5db;
  --badge-ok-bg: #133120; --badge-ok-fg: #86efac;
  --badge-wip-bg: #2e1a42; --badge-wip-fg: #d8b4fe;
  --shadow: 0 1px 4px rgba(0, 0, 0, 0.35);
}
* { box-sizing: border-box; }
html { font-size: 16px; }
body {
  margin: 0;
  background: var(--bg);
  color: var(--fg);
  font-family: "Libertinus Serif", "Palatino Linotype", "Book Antiqua", Palatino, Georgia, serif;
  line-height: 1.64;
}
a { color: var(--accent); text-decoration: none; }
a:hover { text-decoration: underline; }
code, pre, .mono {
  font-family: "JetBrains Mono", "Fira Code", "Inconsolata", Consolas, "Liberation Mono", monospace;
  font-size: 0.86em;
}
code {
  background: var(--code-bg);
  color: var(--code-fg);
  padding: 0.12em 0.35em;
  border-radius: 4px;
  overflow-wrap: anywhere;
}
a.code-link code {
  color: var(--link-src);
  border-bottom: 1px dotted var(--accent);
}
a.code-link:hover { text-decoration: none; }
a.code-link:hover code { background: var(--accent-soft); border-bottom-style: solid; }
.topic-pill-inline {
  font-family: system-ui, -apple-system, sans-serif;
  font-size: 0.82em;
  font-weight: 600;
  padding: 0.05em 0.38em;
  border-radius: 4px;
  background: var(--accent-soft);
  color: var(--accent);
}

/* Top Navigation Header */
.atlas-start {
  display: flex;
  gap: .55rem;
  flex-wrap: wrap;
  margin: 1rem 0 1.4rem;
  font: 600 .9rem/1.35 system-ui, sans-serif;
}
.atlas-start a {
  padding: .6rem .85rem;
  border: 1px solid currentColor;
  border-radius: .45rem;
  background: var(--bg-card);
}
.atlas-start a:hover, .atlas-start a:focus-visible { text-decoration: underline; }
#theorems-navigator, .topic-card, .assembly-step { scroll-margin-top: var(--reader-offset, 8rem); }
.assembly-step:target, .topic-heading:target {
  border-inline-start: .22rem solid var(--accent, #248380);
  padding-inline-start: .65rem;
}
.site-header {  position: sticky;
  top: 0;
  z-index: 100;
  background: var(--bg-card);
  border-bottom: 1px solid var(--border);
  box-shadow: var(--shadow);
  font-family: system-ui, -apple-system, "Segoe UI", Roboto, sans-serif;
}
.header-inner {
  max-width: 1440px;
  margin: 0 auto;
  padding: 0.6rem 1.25rem;
  display: flex;
  flex-wrap: wrap;
  align-items: center;
  justify-content: space-between;
  gap: 0.75rem;
}
.brand {
  font-weight: 700;
  font-size: 1.02rem;
  color: var(--fg);
  display: flex;
  align-items: center;
  gap: 0.5rem;
}
.brand:hover { text-decoration: none; color: var(--accent); }
.brand-sub { font-weight: 400; font-size: 0.82rem; color: var(--fg-muted); }
.nav-links {
  display: flex;
  flex-wrap: wrap;
  align-items: center;
  gap: 0.4rem;
}
.nav-links a, .btn-header {
  font-size: 0.86rem;
  padding: 0.36rem 0.68rem;
  border-radius: 5px;
  color: var(--fg);
  border: 1px solid transparent;
  background: transparent;
  cursor: pointer;
}
.nav-links a:hover, .nav-links a.active {
  background: var(--accent-soft);
  color: var(--accent);
  text-decoration: none;
}
.btn-pdf {
  background: var(--accent) !important;
  color: #ffffff !important;
  font-weight: 600;
}
[data-theme="dark"] .btn-pdf { color: #0e1116 !important; }
.btn-pdf:hover { opacity: 0.92; }
.btn-theme {
  border: 1px solid var(--border) !important;
  color: var(--fg-muted) !important;
}

/* Main Containers */
.page-wrap {
  max-width: 1260px;
  margin: 0 auto;
  padding: 1.75rem 1.25rem 4rem;
}
.reader-layout {
  max-width: 1440px;
  margin: 0 auto;
  display: grid;
  grid-template-columns: 300px minmax(0, 1fr);
  gap: 2rem;
  padding: 1.5rem 1.25rem 4rem;
}
@media (max-width: 980px) {
  .reader-layout { grid-template-columns: 1fr; }
  .toc-sidebar { position: static !important; max-height: 300px !important; }
  /* in a narrow window the menu wraps onto several lines; a sticky header would cover the page and take its clicks */
  .site-header { position: static; }
}

/* Sticky TOC Sidebar */
.toc-sidebar {
  position: sticky;
  top: var(--reader-offset, 8rem);
  align-self: start;
  max-height: calc(100vh - var(--reader-offset, 8rem) - 1rem);
  overflow-y: auto;
  background: var(--bg-card);
  border: 1px solid var(--border);
  border-radius: 8px;
  padding: 0.9rem;
  font-family: system-ui, -apple-system, sans-serif;
  font-size: 0.83rem;
}
.toc-title {
  font-weight: 700;
  font-size: 0.85rem;
  text-transform: uppercase;
  letter-spacing: 0.04em;
  color: var(--fg-muted);
  margin: 0 0 0.55rem;
}
.toc-filter {
  width: 100%;
  padding: 0.35rem 0.55rem;
  margin-bottom: 0.6rem;
  border: 1px solid var(--border);
  border-radius: 5px;
  background: var(--bg);
  color: var(--fg);
  font-size: 0.82rem;
}
.toc-list { list-style: none; padding: 0; margin: 0; }
.toc-list li { margin: 0.14rem 0; }
.toc-list a {
  display: block;
  padding: 0.22rem 0.45rem;
  border-radius: 4px;
  color: var(--fg-muted);
  line-height: 1.35;
  overflow-wrap: anywhere;
}
.toc-list a:hover, .toc-list a.active {
  background: var(--accent-soft);
  color: var(--accent);
  text-decoration: none;
}
.toc-lvl-3 { padding-left: 0.75rem !important; }
.toc-lvl-4 { padding-left: 1.35rem !important; font-size: 0.8rem; }

/* Reader Prose Content */
.reader-content {
  background: var(--bg-card);
  border: 1px solid var(--border);
  border-radius: 8px;
  padding: 2rem 2.4rem;
  box-shadow: var(--shadow);
  min-width: 0;
}
@media (max-width: 640px) {
  .reader-content { padding: 1.2rem 1rem; }
}
.reader-content h1 { font-size: 1.85rem; margin-top: 0; line-height: 1.25; border-bottom: 2px solid var(--border); padding-bottom: 0.6rem; }
.reader-content h2 { font-size: 1.42rem; margin-top: 2.2rem; border-bottom: 1px solid var(--border); padding-bottom: 0.35rem; }
.reader-content h3 { font-size: 1.18rem; margin-top: 1.85rem; color: var(--fg); }
.reader-content h4 { font-size: 1.06rem; margin-top: 1.6rem; color: var(--fg); }
.heading-anchor {
  margin-left: 0.4rem;
  font-size: 0.85em;
  opacity: 0.35;
  font-weight: 400;
}
h2:hover .heading-anchor, h3:hover .heading-anchor, h4:hover .heading-anchor { opacity: 1; }
.topic-heading {
  scroll-margin-top: var(--reader-offset, 8rem);
  padding-top: 0.35rem;
}
.math-display {
  display: block;
  overflow-x: auto;
  margin: 0.9rem 0;
  padding: 0.25rem 0;
}

/* Hero & Metric Cards */
.hero-box {
  background: var(--bg-card);
  border: 1px solid var(--border);
  border-radius: 8px;
  padding: 1.6rem 1.9rem;
  box-shadow: var(--shadow);
  margin-bottom: 1.5rem;
}
.hero-box h1 { margin: 0 0 0.5rem; font-size: 1.85rem; line-height: 1.25; }
.hero-meta { font-family: system-ui, -apple-system, sans-serif; font-size: 0.88rem; color: var(--fg-muted); }
.metrics-grid {
  display: grid;
  grid-template-columns: repeat(auto-fit, minmax(210px, 1fr));
  gap: 0.9rem;
  margin: 1.2rem 0;
  font-family: system-ui, -apple-system, sans-serif;
}
.metric-card {
  background: var(--bg-alt);
  border: 1px solid var(--border);
  border-radius: 7px;
  padding: 0.85rem 1rem;
}
.metric-val { font-size: 1.38rem; font-weight: 700; color: var(--fg); }
.metric-lbl { font-size: 0.8rem; color: var(--fg-muted); margin-top: 0.15rem; }

/* Tables */
.table-wrap { overflow-x: auto; margin: 1.1rem 0; }
table {
  width: 100%;
  border-collapse: collapse;
  font-size: 0.92rem;
}
th, td {
  border: 1px solid var(--border);
  padding: 0.5rem 0.7rem;
  vertical-align: top;
}
th {
  background: var(--bg-alt);
  font-family: system-ui, -apple-system, sans-serif;
  font-weight: 600;
  font-size: 0.83rem;
  text-align: left;
}
td.num, th.num { text-align: right; font-variant-numeric: tabular-nums; white-space: nowrap; }

/* Badges */
.badge {
  display: inline-block;
  font-family: system-ui, -apple-system, sans-serif;
  font-size: 0.75rem;
  font-weight: 600;
  padding: 0.12rem 0.48rem;
  border-radius: 4px;
  white-space: nowrap;
}
.badge-p1 { background: var(--badge-p1-bg); color: var(--badge-p1-fg); }
.badge-p2 { background: var(--badge-p2-bg); color: var(--badge-p2-fg); }
.badge-p3 { background: var(--badge-p3-bg); color: var(--badge-p3-fg); }
.badge-p4 { background: var(--badge-p4-bg); color: var(--badge-p4-fg); }
.badge-ok { background: var(--badge-ok-bg); color: var(--badge-ok-fg); }
.badge-wip { background: var(--badge-wip-bg); color: var(--badge-wip-fg); }

/* Controls & Route Cards */
.controls-bar {
  display: grid;
  grid-template-columns: 2fr repeat(4, minmax(140px, 1fr));
  gap: 0.65rem;
  background: var(--bg-card);
  border: 1px solid var(--border);
  border-radius: 8px;
  padding: 0.9rem;
  margin-bottom: 1rem;
  font-family: system-ui, -apple-system, sans-serif;
}
@media (max-width: 960px) {
  .controls-bar { grid-template-columns: 1fr 1fr; }
}
.controls-bar input, .controls-bar select {
  width: 100%;
  padding: 0.48rem 0.65rem;
  border: 1px solid var(--border);
  border-radius: 5px;
  background: var(--bg);
  color: var(--fg);
  font-size: 0.86rem;
}
.results-grid {
  display: grid;
  grid-template-columns: 1fr;
  gap: 0.95rem;
  margin-top: 1rem;
}
.result-card, .topic-card {
  background: var(--bg-card);
  border: 1px solid var(--border);
  border-radius: 8px;
  padding: 1.05rem 1.25rem;
  box-shadow: var(--shadow);
  scroll-margin-top: var(--reader-offset, 8rem);
}
.card-head {
  display: flex;
  flex-wrap: wrap;
  align-items: baseline;
  justify-content: space-between;
  gap: 0.5rem;
  margin-bottom: 0.45rem;
}
.card-title { font-weight: 700; font-size: 1.06rem; font-family: system-ui, -apple-system, sans-serif; }
.card-links { font-family: system-ui, -apple-system, sans-serif; font-size: 0.82rem; display: flex; flex-wrap: wrap; gap: 0.55rem; }
.card-meta-row {
  margin-top: 0.55rem;
  font-size: 0.85rem;
  color: var(--fg-muted);
  display: flex;
  flex-wrap: wrap;
  gap: 0.4rem;
  align-items: center;
}
.cat-tabs {
  display: flex;
  flex-wrap: wrap;
  gap: 0.4rem;
  margin: 0.8rem 0;
  font-family: system-ui, -apple-system, sans-serif;
}
.cat-tab {
  font-size: 0.8rem;
  padding: 0.32rem 0.65rem;
  border-radius: 999px;
  border: 1px solid var(--border);
  background: var(--bg-card);
  color: var(--fg-muted);
  cursor: pointer;
}
.cat-tab.active, .cat-tab:hover {
  background: var(--accent);
  color: #fff;
  border-color: var(--accent);
}
[data-theme="dark"] .cat-tab.active { color: #111; }
.site-footer {
  margin-top: 3rem;
  padding-top: 1.2rem;
  border-top: 1px solid var(--border);
  font-size: 0.86rem;
  color: var(--fg-muted);
}
"""

APP_JS = """(function () {
  const root = document.documentElement;
  let saved;
  try { saved = localStorage.getItem('gln_atlas_theme'); } catch (_) {}
  if (saved === 'dark' || saved === 'light') {
    root.setAttribute('data-theme', saved);
  } else if (window.matchMedia && window.matchMedia('(prefers-color-scheme: dark)').matches) {
    root.setAttribute('data-theme', 'dark');
  }

  window.addEventListener('DOMContentLoaded', function () {
    const header = document.querySelector('.site-header');
    function measureHeader() {
      const height = header && getComputedStyle(header).position === 'sticky'
        ? header.getBoundingClientRect().height : 0;
      root.style.setProperty('--reader-offset', Math.ceil(height + 14) + 'px');
    }
    measureHeader();
    if (header && 'ResizeObserver' in window) new ResizeObserver(measureHeader).observe(header);
    const btn = document.getElementById('theme-toggle');
    if (btn) {
      const syncLabel = () => {
        const dark = root.getAttribute('data-theme') === 'dark';
        btn.textContent = dark ? 'Light theme' : 'Dark theme';
      };
      syncLabel();
      btn.addEventListener('click', function () {
        const next = root.getAttribute('data-theme') === 'dark' ? 'light' : 'dark';
        root.setAttribute('data-theme', next);
        localStorage.setItem('gln_atlas_theme', next);
        syncLabel();
      });
    }

    // Render KaTeX formulas. A long page is typeset block by block as it comes near the screen,
    // so that it answers at once; a short page is typeset whole.
    if (window.renderMathInElement) {
      const KOPT = {
        delimiters: [
          { left: '$$', right: '$$', display: true },
          { left: '$', right: '$', display: false }
        ],
        ignoredTags: ['script', 'noscript', 'style', 'textarea', 'pre', 'code'],
        throwOnError: false
      };
      const BLOCKS = 'p, li, td, th, h1, h2, h3, h4, h5, h6, dd, dt, blockquote, figcaption, .topic-desc, .card-meta-row';
      const main = document.querySelector('main') || document.body;
      const big = (main.textContent || '').length > 300000;
      if (!big || !('IntersectionObserver' in window)) {
        window.renderMathInElement(document.body, KOPT);
      } else {
        const outside = Array.from(document.body.children).filter(el => el !== main && !el.contains(main));
        outside.forEach(el => window.renderMathInElement(el, KOPT));
        const blocks = Array.from(main.querySelectorAll(BLOCKS)).filter(el => !el.parentElement.closest(BLOCKS));
        const obs = new IntersectionObserver(entries => {
          entries.forEach(en => {
            if (en.isIntersecting) {
              obs.unobserve(en.target);
              window.renderMathInElement(en.target, KOPT);
            }
          });
        }, { rootMargin: '1200px 0px' });
        blocks.forEach(el => obs.observe(el));
      }
    }

    // Re-align a deep link once the initial math layout and fonts have settled.
    const arrival = location.hash;
    let interrupted = false;
    function cancelAlignment() { interrupted = true; }
    for (const event of ['pointerdown', 'keydown', 'wheel', 'touchstart']) {
      window.addEventListener(event, cancelAlignment, {once:true, passive:true});
    }
    if (arrival) {
      const align = () => {
        if (interrupted || location.hash !== arrival) return;
        const target = document.getElementById(arrival.slice(1));
        if (target && target.matches('.topic-heading, .assembly-step')) {
          measureHeader();
          target.scrollIntoView({block:'start', behavior:'instant'});
        }
      };
      window.addEventListener('load', () => {
        align();
        if (document.fonts) document.fonts.ready.then(align);
      }, {once:true});
    }

    // TOC sidebar live filter + scroll spy
    const tocFilter = document.getElementById('toc-filter');
    const tocLinks = Array.from(document.querySelectorAll('.toc-list a'));
    if (tocFilter && tocLinks.length) {
      tocFilter.addEventListener('input', function () {
        const q = tocFilter.value.trim().toLowerCase();
        tocLinks.forEach(a => {
          a.parentElement.style.display = (!q || a.textContent.toLowerCase().includes(q)) ? '' : 'none';
        });
      });
    }
    if (tocLinks.length && 'IntersectionObserver' in window) {
      const byId = new Map();
      tocLinks.forEach(a => {
        const h = a.getAttribute('href');
        if (h && h.startsWith('#')) byId.set(h.slice(1), a);
      });
      const obs = new IntersectionObserver(entries => {
        entries.forEach(en => {
          if (en.isIntersecting) {
            tocLinks.forEach(x => x.classList.remove('active'));
            const hit = byId.get(en.target.id);
            if (hit) hit.classList.add('active');
          }
        });
      }, { rootMargin: '-80px 0px -75% 0px' });
      byId.forEach((_, id) => {
        const el = document.getElementById(id);
        if (el) obs.observe(el);
      });
    }

    // Category filter on index.html 29 Results cards
    const catTabs = Array.from(document.querySelectorAll('.cat-tab'));
    const resCards = Array.from(document.querySelectorAll('.result-card'));
    const resSearch = document.getElementById('results-search');
    let activeCat = 'ALL';
    function filterResults() {
      const q = resSearch ? resSearch.value.trim().toLowerCase() : '';
      resCards.forEach(c => {
        const catOk = activeCat === 'ALL' || c.dataset.cat === activeCat;
        const qOk = !q || c.textContent.toLowerCase().includes(q);
        c.style.display = (catOk && qOk) ? '' : 'none';
      });
    }
    catTabs.forEach(t => {
      t.addEventListener('click', function () {
        catTabs.forEach(x => x.classList.remove('active'));
        t.classList.add('active');
        activeCat = t.dataset.cat;
        filterResults();
      });
    });
    if (resSearch) resSearch.addEventListener('input', filterResults);
  });
})();
"""

TOPICS_PAGE_JS = """(function () {
  // The directory shows the topics in batches, so that the page answers at once:
  // only the cards on screen are built and typeset, the next batch comes as the reader scrolls.
  const BATCH = 60;
  window.addEventListener('DOMContentLoaded', function () {
    const data = window.GLN_TOPICS_DATA || [];
    const elSearch = document.getElementById('f-search');
    const elPrefix = document.getElementById('f-prefix');
    const elStatus = document.getElementById('f-status');
    const elPrio = document.getElementById('f-prio');
    const elResult = document.getElementById('f-result');
    const elSummary = document.getElementById('dir-summary');
    const elList = document.getElementById('dir-list');

    const params = new URLSearchParams(window.location.search);
    if (params.get('q')) elSearch.value = params.get('q');
    if (params.get('prefix')) elPrefix.value = params.get('prefix');
    if (params.get('status')) elStatus.value = params.get('status');
    if (params.get('prio')) elPrio.value = params.get('prio');
    if (params.get('result')) elResult.value = params.get('result');


    function prioBadge(p) {
      if (!p) return '';
      return '<span class="badge badge-p' + p + '">Priority ' + p + '</span>';
    }

    function card(t) {
      const statusBadge = t.mapped
        ? '<span class="badge badge-ok">Mapped</span>'
        : '<span class="badge badge-wip">In progress (MAP_1)</span>';
      const titleLink = t.mapped
        ? '<a href="' + t.map_html + '">' + t.id + ' <code>' + t.prefix + '</code></a>'
        : '<span>' + t.id + ' <code>' + t.prefix + '</code></span>';
      const upstreamPath = t.source_url;
      let body = '';
      if (t.mapped) {
        body += '<div class="topic-desc" style="margin-top:0.45rem;">' + t.desc_html + '</div>';
        if (t.decls_html) body += '<div class="card-meta-row"><strong>Main declarations:</strong> <span>' + t.decls_html + '</span></div>';
        if (t.fed_html) body += '<div class="card-meta-row"><strong>Results fed:</strong> <span>' + t.fed_html + '</span></div>';
      } else {
        body += '<div class="card-meta-row"><strong>Top referenced short names in index:</strong> <span><code>' + t.top_refs + '</code></span></div>';
      }
      return (
        '<article class="topic-card" id="' + t.id + '">' +
          '<div class="card-head">' +
            '<div class="card-title">' + titleLink + '</div>' +
            '<div class="card-links">' +
              prioBadge(t.prio) + ' ' + statusBadge +
              ' <span class="mono" style="color:var(--fg-muted);">' +
                t.files.toLocaleString() + ' files · ' +
                t.lines.toLocaleString() + ' lines · ' +
                t.decls.toLocaleString() + ' decls' +
              '</span>' +
              (t.mapped ? ' · <a href="' + t.map_html + '">Read map section →</a>' : '') +
              (t.walk_html ? ' · <a href="' + t.walk_html + '">Walkthrough →</a>' : '') +
              ' · <a href="' + upstreamPath + '" target="_blank" rel="noopener">Lean source ↗</a>' +
            '</div>' +
          '</div>' +
          body +
        '</article>'
      );
    }

    function typeset(node) {
      if (window.renderMathInElement) {
        window.renderMathInElement(node, {
          delimiters: [
            { left: '$$', right: '$$', display: true },
            { left: '$', right: '$', display: false }
          ],
          ignoredTags: ['script', 'noscript', 'style', 'textarea', 'pre', 'code'],
          throwOnError: false
        });
      }
    }

    let filtered = [];
    let shown = 0;
    const more = document.createElement('button');
    more.type = 'button';
    more.className = 'cat-tab';
    more.style.margin = '1rem auto';
    more.style.display = 'block';
    more.addEventListener('click', function () { appendBatch(BATCH); });

    function appendBatch(n) {
      const next = filtered.slice(shown, shown + n);
      if (!next.length) { updateMore(); return; }
      const box = document.createElement('div');
      box.innerHTML = next.map(card).join('\\n');
      typeset(box);
      while (box.firstChild) elList.insertBefore(box.firstChild, more.parentNode === elList ? more : null);
      shown += next.length;
      updateMore();
    }

    function updateMore() {
      const left = filtered.length - shown;
      if (left > 0) {
        more.textContent = 'Show ' + Math.min(BATCH, left) + ' more (' + left.toLocaleString() + ' not shown yet)';
        if (more.parentNode !== elList) elList.appendChild(more);
      } else if (more.parentNode === elList) {
        elList.removeChild(more);
      }
    }

    function render() {
      const q = elSearch.value.trim().toLowerCase();
      const pref = elPrefix.value;
      const st = elStatus.value;
      const pr = elPrio.value;
      const res = elResult.value;
      filtered = data.filter(t => {
        if (pref && t.top !== pref) return false;
        if (st === 'walkthrough' && !t.walk_html) return false;
        if (st === 'mapped' && !t.mapped) return false;
        if (st === 'wip' && t.mapped) return false;
        if (pr && t.prio !== pr) return false;
        if (res && !t.res_tokens.includes(res)) return false;
        if (q && !t.search_blob.includes(q)) return false;
        return true;
      });
      let sumFiles = 0, sumLines = 0, sumDecls = 0;
      filtered.forEach(t => { sumFiles += t.files; sumLines += t.lines; sumDecls += t.decls; });
      elSummary.textContent =
        'Showing ' + filtered.length.toLocaleString() + ' of ' + data.length.toLocaleString() +
        ' topics (' + sumFiles.toLocaleString() + ' files, ' +
        sumLines.toLocaleString() + ' indexed lines, ' +
        sumDecls.toLocaleString() + ' declarations)';
      elList.innerHTML = '';
      shown = 0;
      appendBatch(BATCH);
    }

    // a link to topics.html#T123 opens at that topic
    function goToHash() {
      const m = /^#(T\\d{3})$/.exec(window.location.hash);
      if (!m) return;
      const i = filtered.findIndex(t => t.id === m[1]);
      if (i < 0) return;
      if (i >= shown) appendBatch(i - shown + 1);
      const el = document.getElementById(m[1]);
      if (el) el.scrollIntoView();
    }

    let timer = null;
    function later() { clearTimeout(timer); timer = setTimeout(render, 200); }
    [elSearch].forEach(el => el.addEventListener('input', later));
    [elPrefix, elStatus, elPrio, elResult].forEach(el => el.addEventListener('change', render));

    if ('IntersectionObserver' in window) {
      new IntersectionObserver(entries => {
        entries.forEach(en => { if (en.isIntersecting) appendBatch(BATCH); });
      }, { rootMargin: '600px 0px' }).observe(more);
    }

    render();
    goToHash();
    window.addEventListener('hashchange', goToHash);
  });
})();
"""


def html_page_shell(title, body_html, map_entries, rel_root="", active_nav="", extra_scripts=""):
    nav_items = [
        ("index", f"{rel_root}index.html", "Overview & 29 Theorems"),
        ("topics", f"{rel_root}topics.html", "700-Topic Directory"),
    ]
    if os.path.isdir(TOPICS_WALK_DIR) and any(
            os.path.isfile(os.path.join(TOPICS_WALK_DIR, d, "TOPIC.md"))
            for d in os.listdir(TOPICS_WALK_DIR)):
        nav_items.append(("walkthroughs", f"{rel_root}walkthroughs.html", "Walkthroughs"))
    if find_sections_guide_path():
        nav_items.append(("sections", f"{rel_root}sections.html", "Section guide"))
    if find_global_map_path():
        nav_items.append(("architecture", f"{rel_root}architecture.html", "Architecture & 29 Routes"))
    for me in map_entries:
        short_lbl = f"MAP {me['num']}"
        nav_items.append((me["base"], f"{rel_root}{me['html_file']}", short_lbl))

    nav_html = "\n".join(
        f'<a href="{html.escape(href)}" class="{"active" if key == active_nav else ""}">{html.escape(lbl)}</a>'
        for key, href, lbl in nav_items
    )

    return f"""<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <title>{html.escape(title)} — constantterm/gln Mathematical Atlas</title>
  <link rel="stylesheet" href="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/katex.min.css" crossorigin="anonymous">
  <link rel="stylesheet" href="{rel_root}assets/style.css">
  <script defer src="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/katex.min.js" crossorigin="anonymous"></script>
  <script defer src="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/contrib/auto-render.min.js" crossorigin="anonymous"></script>
  <script defer src="{rel_root}assets/app.js"></script>
  {extra_scripts}
</head>
<body>
  <header class="site-header">
    <div class="header-inner">
      <a class="brand" href="{rel_root}index.html">
        <span>constantterm/gln Atlas</span>
        <span class="brand-sub">commit 2e2c0bfdd88e</span>
      </a>
      <nav class="nav-links" aria-label="Main navigation">
        {nav_html}
        <a class="btn-header btn-pdf" href="{PDF_DOWNLOAD_URL}">PDF Edition</a>
        <a class="btn-header" href="{GITHUB_REPO_URL}" target="_blank" rel="noopener">GitHub ↗</a>
        <button id="theme-toggle" class="btn-header btn-theme" type="button">Dark theme</button>
      </nav>
    </div>
  </header>
  {body_html}
</body>
</html>
"""


def render_markdown_to_html_body(md_text, map_top_prefixes, topics, valid_mods, by_tail1, by_tail2, rel_root):
    blocks = parse_markdown_blocks(_normalize_prose_accents_for_web(md_text))
    toc = []
    html_out = []
    used_ids = set()
    current_prefix = ""
    result_label = ""

    for blk in blocks:
        btype = blk["type"]
        if btype == "hr":
            html_out.append("<hr>")
        elif btype == "heading":
            lvl = blk["level"]
            raw_t = blk["text"]
            mt = re.match(r"^(T\d{3})\b", raw_t)
            m_route = re.match(r"^3\.(\d+)\s+`?(Results\.[A-Za-z0-9_]+)`?", raw_t)
            if mt and mt.group(1) in topics:
                hid = mt.group(1)
                current_prefix = topics[hid]["prefix"]
            elif m_route:
                hid = f"route-{m_route.group(2)}"
                result_label = m_route.group(2)
                current_prefix = ""
            else:
                if lvl <= 2:
                    current_prefix = ""
                base_id = slugify(raw_t)
                # Retain the reader's existing bookmarks for the Artin chapters.
                base_id = ARTIN_BOOKMARKS.get(base_id, base_id)
                hid = base_id
                k = 2
                while hid in used_ids:
                    hid = f"{base_id}-{k}"
                    k += 1
            used_ids.add(hid)
            rendered = inline_md_to_html(
                raw_t, current_prefix, map_top_prefixes, topics, valid_mods, by_tail1, by_tail2, rel_root
            )
            if result_label and raw_t.startswith("(b) Complete Proof Route"):
                rendered = f'Proof outline for <code>{html.escape(result_label)}</code>'
            cls = ' class="topic-heading"'
            html_out.append(
                f'<h{lvl} id="{html.escape(hid)}"{cls}>{rendered}'
                f'<a class="heading-anchor" href="#{html.escape(hid)}" aria-label="Permalink">#</a></h{lvl}>'
            )
            if mt and map_top_prefixes:
                reading = topics.get(mt.group(1), {}).get("walkthrough_html")
                if reading and lvl >= 2:
                    html_out.append(f'<p><a href="{rel_root}{html.escape(reading)}">Read the longer discussion of {mt.group(1)} →</a></p>')
            if 2 <= lvl <= 4:
                toc_lbl = re.sub(r"[`*$]", "", raw_t)
                if len(toc_lbl) > 78:
                    toc_lbl = toc_lbl[:75] + "..."
                toc.append((lvl, hid, toc_lbl))
        elif btype == "math":
            html_out.append(f'<div class="math-display">$${html.escape(blk["math"])}$$</div>')
        elif btype == "para":
            p_html = inline_md_to_html(
                blk["text"], current_prefix, map_top_prefixes, topics, valid_mods, by_tail1, by_tail2, rel_root
            )
            html_out.append(f"<p>{p_html}</p>")
        elif btype == "list":
            tag = "ol" if blk["ordered"] else "ul"
            html_out.append(f"<{tag}>")
            for it in blk["items"]:
                item_txt = " ".join(it["text_lines"])
                item_html = inline_md_to_html(
                    item_txt, current_prefix, map_top_prefixes, topics, valid_mods, by_tail1, by_tail2, rel_root
                )
                if it["subitems"]:
                    stag = "ol" if it["sub_ordered"] else "ul"
                    sub_html = "".join(
                        "<li>"
                        + inline_md_to_html(
                            " ".join(sl),
                            current_prefix,
                            map_top_prefixes,
                            topics,
                            valid_mods,
                            by_tail1,
                            by_tail2,
                            rel_root,
                        )
                        + "</li>"
                        for sl in it["subitems"]
                    )
                    html_out.append(f"<li>{item_html}<{stag}>{sub_html}</{stag}></li>")
                else:
                    html_out.append(f"<li>{item_html}</li>")
            html_out.append(f"</{tag}>")
        elif btype == "table":
            ncols = len(blk["header"])
            aligns = blk["aligns"] + ["left"] * max(0, ncols - len(blk["aligns"]))
            ths = "".join(
                f'<th class="{"num" if aligns[c] == "right" else ""}">'
                + inline_md_to_html(
                    blk["header"][c], current_prefix, map_top_prefixes, topics, valid_mods, by_tail1, by_tail2, rel_root
                )
                + "</th>"
                for c in range(ncols)
            )
            trs = []
            for row in blk["rows"]:
                padded = row + [""] * max(0, ncols - len(row))
                tds = "".join(
                    f'<td class="{"num" if aligns[c] == "right" else ""}">'
                    + inline_md_to_html(
                        padded[c], current_prefix, map_top_prefixes, topics, valid_mods, by_tail1, by_tail2, rel_root
                    )
                    + "</td>"
                    for c in range(ncols)
                )
                trs.append(f"<tr>{tds}</tr>")
            html_out.append(f'<div class="table-wrap"><table><thead><tr>{ths}</tr></thead><tbody>{"".join(trs)}</tbody></table></div>')

    return "\n".join(html_out), toc


def build_web_site(map_entries, topics, valid_mods, by_tail1, by_tail2):
    os.makedirs(os.path.join(DOCS_DIR, "assets"), exist_ok=True)
    os.makedirs(os.path.join(DOCS_DIR, "maps"), exist_ok=True)

    def write_doc(rel, content):
        full = os.path.join(DOCS_DIR, *rel.split("/"))
        os.makedirs(os.path.dirname(full), exist_ok=True)
        with open(full, "w", encoding="utf-8", newline="\n") as fh:
            if rel.endswith(".html"):
                content = re.sub(r"(?m)^[ \t]+$", "", content)
            fh.write(content.replace("\r\n", "\n").replace("\r", "\n"))

    write_doc(".nojekyll", "")
    write_doc("assets/style.css", STYLE_CSS)
    write_doc("assets/app.js", APP_JS)
    write_doc("assets/topics_page.js", TOPICS_PAGE_JS)

    # Compute exact live coverage stats
    all_topics = sorted(topics.values(), key=lambda x: int(x["topic_id"][1:]))
    total_topics = len(all_topics)
    total_files = sum(t["files"] for t in all_topics)
    total_lines = sum(t["lines"] for t in all_topics)
    total_decls = sum(t["decls"] for t in all_topics)

    mapped_list = [t for t in all_topics if t["mapped"]]
    mapped_topics = len(mapped_list)
    mapped_files = sum(t["files"] for t in mapped_list)
    mapped_lines = sum(t["lines"] for t in mapped_list)
    mapped_decls = sum(t["decls"] for t in mapped_list)
    pct_lines = (100.0 * mapped_lines / total_lines) if total_lines else 0.0

    # Group by top-level prefix
    by_top = collections.defaultdict(lambda: {"topics": 0, "mapped": 0, "files": 0, "lines": 0, "decls": 0, "map_html": "", "map_base": ""})
    for t in all_topics:
        bt = by_top[t["top"]]
        bt["topics"] += 1
        bt["files"] += t["files"]
        bt["lines"] += t["lines"]
        bt["decls"] += t["decls"]
        if t["mapped"]:
            bt["mapped"] += 1
            if not bt["map_html"]:
                bt["map_html"] = t["map_html"].split("#")[0]
                bt["map_base"] = t["map_base"]

    # Map each of the 29 Results.* theorems to all mapped topics mentioning it in results_fed (or 29/29 / all 29)
    all_res_names = [r["name"] for r in RESULTS_29]
    topics_feeding_result = collections.defaultdict(list)
    topic_res_tokens = {}
    for t in all_topics:
        fed_str = t["results_fed"].replace(r"\_", "_")
        matched_res = []
        if t["mapped"]:
            feeds_all = bool(re.search(r"\b(?:all 29|29/29)\b", fed_str, re.I))
            for rname in all_res_names:
                if rname in fed_str:
                    matched_res.append(rname)
                    topics_feeding_result[rname].append(t["topic_id"])
                elif feeds_all:
                    matched_res.append(rname)
        topic_res_tokens[t["topic_id"]] = matched_res

    # A topic can stand for one .lean file or for a directory, even
    # when the directory contains only one module. A prefix can be both.
    def topic_source(t):
        prefix = t["prefix"]
        path = prefix.replace(".", "/")
        if t["files"] == 1 and prefix in valid_mods:
            return f"{UPSTREAM_BLOB}/{path}.lean"
        return f"{UPSTREAM_TREE}/{path}"

    # Write docs/assets/topics_data.js
    js_records = []
    for t in all_topics:
        tid = t["topic_id"]
        top_refs_short = "; ".join(t["most_referenced"].split("; ")[:6])
        desc_html = tsv_cell_to_html(t["description"]) if t["mapped"] else ""
        decls_html = tsv_cell_to_html(t["main_declarations"]) if t["mapped"] else ""
        fed_html = tsv_cell_to_html(t["results_fed"]) if t["mapped"] else ""
        blob = " ".join([
            tid, t["prefix"], t["description"], t["main_declarations"], t["results_fed"], top_refs_short
        ]).replace(r"\_", "_").lower()
        js_records.append({
            "id": tid,
            "prefix": t["prefix"],
            "top": t["top"],
            "files": t["files"],
            "lines": t["lines"],
            "decls": t["decls"],
            "mapped": t["mapped"],
            "prio": t["priority"],
            "map_html": t["map_html"],
            "source_url": topic_source(t),
            "walk_html": t["walkthrough_html"],
            "desc_html": desc_html,
            "decls_html": decls_html,
            "fed_html": fed_html,
            "top_refs": top_refs_short,
            "res_tokens": topic_res_tokens[tid],
            "search_blob": blob,
        })
    write_doc("assets/topics_data.js", "window.GLN_TOPICS_DATA = " + json.dumps(js_records, ensure_ascii=False) + ";\n")

    folder_sections = {}
    proof_sections = {}
    # 1. Build Map Reader HTML pages (docs/maps/MAP_*.html + optional MAP.html)
    for me in map_entries:
        md_raw = open(os.path.join(MAPS_DIR, me["md_file"]), encoding="utf-8").read()
        map_tops = sorted({
            t["top"] for t in all_topics if t["map_base"] == me["base"]
        })
        content_html, toc = render_markdown_to_html_body(
            md_raw, map_tops, topics, valid_mods, by_tail1, by_tail2, rel_root="../"
        )
        # Each row on the homepage must reach its own section of a shared map.
        for top in map_tops:
            destinations = [hid for level, hid, label in toc if level == 2 and
                            (label.startswith("1. What the folder") if len(map_tops) == 1
                             else re.search(r"\bFolder " + re.escape(top) + r"\b", label))]
            if len(destinations) != 1:
                raise ValueError(f"{top} needs one map heading, found {destinations}")
            folder_sections[top] = destinations[0]
        toc_items = "\n".join(
            f'<li><a class="toc-lvl-{lvl}" href="#{html.escape(hid)}">{html.escape(lbl)}</a></li>'
            for lvl, hid, lbl in toc
        )
        reader_body = f"""
  <div class="reader-layout">
    <aside class="toc-sidebar" aria-label="Section navigation">
      <div class="toc-title">Contents ({len(toc)})</div>
      <input id="toc-filter" class="toc-filter" type="search" placeholder="Filter sections or T001...">
      <ul class="toc-list">
        {toc_items}
      </ul>
    </aside>
    <main class="reader-content">
      {content_html}
      <footer class="site-footer">

        AI-written mathematical map by <code>Claude Opus 5.5 (Anthropic) at effort high</code> and <code>Gemini 4 Carbon at high effort</code>;
        web reader by <code>Gemini 4 Carbon at high effort</code>.
        Dedicated to the public domain under <a href="{GITHUB_REPO_URL}/blob/main/LICENSE">CC0 1.0</a>.
      </footer>
    </main>
  </div>
"""
        write_doc(
            me["html_file"],
            html_page_shell(f"MAP {me['num']}: {me['label']}", reader_body, map_entries, rel_root="../", active_nav=me["base"]),
        )

    global_map_path = find_global_map_path()
    has_global_map = global_map_path is not None
    if has_global_map:
        md_raw = open(global_map_path, encoding="utf-8").read()
        for out_rel, r_root in (("architecture.html", ""), ("maps/MAP.html", "../")):
            content_html, toc = render_markdown_to_html_body(
                md_raw, [], topics, valid_mods, by_tail1, by_tail2, rel_root=r_root
            )
            current_result = None
            for level, hid, label in toc:
                if level <= 3:
                    current_result = hid[len("route-Results."):] if hid.startswith("route-Results.") else None
                if current_result and level == 4 and label.startswith("(b) Complete Proof Route"):
                    proof_sections[current_result] = hid
            if set(proof_sections) != set(all_res_names):
                raise ValueError("Check proof outline headings against the 29 named theorems")
            toc_items = "\n".join(
                f'<li><a class="toc-lvl-{lvl}" href="#{html.escape(hid)}">{html.escape(lbl)}</a></li>'
                for lvl, hid, lbl in toc
            )
            reader_body = f"""
  <div class="reader-layout">
    <aside class="toc-sidebar" aria-label="Section navigation">
      <div class="toc-title">Contents ({len(toc)})</div>
      <input id="toc-filter" class="toc-filter" type="search" placeholder="Filter sections or Results.*...">
      <ul class="toc-list">
        {toc_items}
      </ul>
    </aside>
    <main class="reader-content">
      {content_html}
      <footer class="site-footer">

        AI-written by <code>Gemini 4 Carbon at high effort</code>, synthesizing topic maps by
        <code>Claude Opus 5.5 (Anthropic) at effort high</code> and <code>Gemini 4 Carbon at high effort</code>;
        web reader by <code>Gemini 4 Carbon at high effort</code>.
        Dedicated to the public domain under <a href="{GITHUB_REPO_URL}/blob/main/LICENSE">CC0 1.0</a>.
      </footer>
    </main>
  </div>
"""
            write_doc(
                out_rel,
                html_page_shell(
                    "Architecture & 29 Results.* Proof Routes",
                    reader_body,
                    map_entries,
                    rel_root=r_root,
                    active_nav="architecture",
                ),
            )

    # Section Conjecture 55-Clause Guide (index/sections.md -> docs/sections.html)
    sections_guide_path = find_sections_guide_path()
    has_sections_guide = sections_guide_path is not None
    if has_sections_guide:
        sec_md_raw = open(sections_guide_path, encoding="utf-8").read()
        sec_md_web = sec_md_raw.replace("(results_main.tsv)", f"({GITHUB_REPO_URL}/blob/main/index/results_main.tsv)")
        content_html, toc = render_markdown_to_html_body(
            sec_md_web, ["AnabelianGeometry", "Results"], topics, valid_mods, by_tail1, by_tail2, rel_root=""
        )
        toc_items = "\n".join(
            f'<li><a class="toc-lvl-{lvl}" href="#{html.escape(hid)}">{html.escape(lbl)}</a></li>'
            for lvl, hid, lbl in toc
        )
        sec_body = f"""
  <div class="reader-layout">
    <aside class="toc-sidebar" aria-label="Section navigation">
      <div class="toc-title">55 Clauses ({len(toc)})</div>
      <input id="toc-filter" class="toc-filter" type="search" placeholder="Filter clauses or T040...">
      <ul class="toc-list">
        {toc_items}
      </ul>
    </aside>
    <main class="reader-content">
      {content_html}
      <footer class="site-footer">

        AI-written by <code>Codex (OpenAI GPT-6.3 Astra, Ultra)</code>;
        web reader by <code>Gemini 4 Carbon (Google DeepMind) at high effort</code>.
        Dedicated to the public domain under <a href="{GITHUB_REPO_URL}/blob/main/LICENSE">CC0 1.0</a>.
      </footer>
    </main>
  </div>
"""
        write_doc(
            "sections.html",
            html_page_shell(
                "Section Conjecture 55-Clause Guide (Result 18)",
                sec_body,
                map_entries,
                rel_root="",
                active_nav="sections",
            ),
        )

    # Web walkthroughs adapted from the reader by Gemini 4 Carbon.
    # Phase 2 Worked Topic Proof Walkthroughs (topics/<Txxx>/TOPIC.md + ROWS.tsv -> docs/topics/<Txxx>.html + docs/walkthroughs.html)
    assembly_links = {}
    walkthroughs = discover_walkthroughs()
    total_walk_rows = sum(len(wk["rows"]) for wk in walkthroughs)
    if walkthroughs:
        walk_cards_html = []
        for wk in walkthroughs:
            tid = wk["topic_id"]
            tinfo = topics.get(tid, {})
            t_top = [tinfo["top"]] if tinfo.get("top") else []
            md_raw = open(wk["md_path"], encoding="utf-8").read()
            content_html, toc = render_markdown_to_html_body(
                md_raw, t_top, topics, valid_mods, by_tail1, by_tail2, rel_root="../"
            )
            proof_headings = [hid for level,hid,label in toc if level == 2 and
                              label.startswith("4. The proofs, worked through")]
            proof_href = wk["html_file"] + ("#" + proof_headings[0] if proof_headings else "")
            read_label = "Read the proof discussion" if proof_headings else "Read the topic"
            # Target the matching item in T021, not the top of a long survey.
            if tid == "T021":
                h = next((hid for level,hid,label in toc if label.startswith("4.7 Final Assembly")), None)
                if h:
                    start = content_html.index(f'id="{h}"')
                    end = content_html.index("<h2 ", start)
                    assembly = content_html[start:end]
                    # The source groups the five aliases into a single line after 19.
                    # Give each its own place and spell out the inputs in Main 288–292.
                    group = re.search(r" 20--24[.] <code>ramanujan</code>.*?(?=</li>)", assembly)
                    if group:
                        expanded = []
                        for item in RESULTS_29[19:24]:
                            name = item["name"]
                            if f"<code>{name}</code>" not in group.group():
                                raise ValueError(f"Check the T021 entry for {name}")
                            links = [f'<a href="../architecture.html#{proof_sections[x.removeprefix("Results.")]}"><code>{x}</code></a>'
                                     for x in item["entrypoints"]]
                            how = "Uses the proof of " if len(links) == 1 else "Combines the proofs of "
                            expanded.append(f'<li><code>{name}</code> (<a href="{UPSTREAM_BLOB}/Results/Main.lean#L{item["proof_line"]}">Results.Main:{item["proof_line"]}</a>). {how}' + " and ".join(links) + ".")
                        assembly = assembly[:group.start()] + "</li>" + "</li>".join(expanded) + assembly[group.end():]
                    for result in RESULTS_29:
                        name = result["name"]
                        marker = f"<li><code>{name}</code>"
                        if assembly.count(marker) == 1:
                            anchor = f"assembly-{name}"
                            assembly = assembly.replace(marker, f'<li id="{anchor}" class="assembly-step"><code>{name}</code>')
                            assembly_links[name] = proof_href.split("#")[0] + "#" + anchor
                    content_html = content_html[:start] + assembly + content_html[end:]
            rows_section_html = ""
            if wk["rows"]:
                r_trs = []
                for rr in wk["rows"]:
                    mod_line = f"{rr.get('module', '')}:{rr.get('line', '')}".strip(":")
                    mod_cell = format_code_span_html(
                        mod_line, tinfo.get("prefix", ""), t_top, topics, valid_mods, by_tail1, by_tail2, "../"
                    ) if mod_line else ""
                    stmt_cell = tsv_cell_to_html(rr.get("statement_latex", ""))
                    src_cell = tsv_cell_to_html(rr.get("known_or_new", ""))
                    r_trs.append(
                        f"<tr>"
                        f"<td><code>{html.escape(rr.get('row_id', ''))}</code></td>"
                        f"<td><code>{html.escape(rr.get('kind', ''))}</code></td>"
                        f"<td><code>{html.escape(rr.get('lean_name', ''))}</code><br>{mod_cell}</td>"
                        f"<td>{stmt_cell}</td>"
                        f"<td>{src_cell}</td>"
                        f"</tr>"
                    )
                toc.append((2, "statement-rows-table", f"Structured Statement & Source Table ({len(wk['rows'])} rows)"))
                rows_section_html = f"""
      <h2 id="statement-rows-table" class="topic-heading">Structured Statement &amp; Literature Table (<code>ROWS.tsv</code>, {len(wk['rows'])} rows)<a class="heading-anchor" href="#statement-rows-table">#</a></h2>
      <div class="table-wrap">
        <table>
          <thead>
            <tr>
              <th>ID</th>
              <th>Kind</th>
              <th>Lean Declaration &amp; Location</th>
              <th>Mathematical Statement</th>
              <th>Human Literature / Search Audit</th>
            </tr>
          </thead>
          <tbody>
            {"".join(r_trs)}
          </tbody>
        </table>
      </div>"""

            toc_items = "\n".join(
                f'<li><a class="toc-lvl-{lvl}" href="#{html.escape(hid)}">{html.escape(lbl)}</a></li>'
                for lvl, hid, lbl in toc
            )
            map_back = f' · <a href="../{html.escape(tinfo["map_html"])}">Topic map →</a>' if tinfo.get("map_html") else ""
            tsv_ext = f' · <a href="{GITHUB_REPO_URL}/blob/main/{html.escape(wk["gh_tsv"])}" target="_blank" rel="noopener">ROWS.tsv ({len(wk["rows"])} rows) ↗</a>' if wk["gh_tsv"] else ""
            top_banner = (
                f'<div class="hero-meta" style="margin-bottom:1rem;padding-bottom:0.65rem;border-bottom:1px solid var(--border);">'
                f'<a href="../walkthroughs.html"><strong>← All walkthroughs ({len(walkthroughs)} / {total_topics})</strong></a>'
                f'{map_back}'
                f' · <a href="{GITHUB_REPO_URL}/blob/main/{html.escape(wk["gh_md"])}" target="_blank" rel="noopener">TOPIC.md ↗</a>'
                f'{tsv_ext}'
                f"</div>"
            )
            author_code = (
                "<code>Claude Opus 5.5 (Anthropic) at effort high</code>"
                if "Claude Opus 5.5" in md_raw
                else "<code>Gemini 4 Carbon (Google DeepMind) at high effort</code>"
            )
            codex_note = (
                " AI-produced corrections to the statements of results 7 and 18 by <code>Codex (OpenAI GPT-6.3 Astra, Ultra)</code>."
                if "Codex" in md_raw
                else ""
            )
            reader_body = f"""
  <div class="reader-layout">
    <aside class="toc-sidebar" aria-label="Section navigation">
      <div class="toc-title">Contents ({len(toc)})</div>
      <input id="toc-filter" class="toc-filter" type="search" placeholder="Filter definitions, theorems, proofs...">
      <ul class="toc-list">
        {toc_items}
      </ul>
    </aside>
    <main class="reader-content">
      {top_banner}
      {content_html}
      {rows_section_html}
      <footer class="site-footer">

        AI-written proof walkthrough and literature discussion by {author_code}.{codex_note}
        Dedicated to the public domain under <a href="{GITHUB_REPO_URL}/blob/main/LICENSE">CC0 1.0</a>.
      </footer>
    </main>
  </div>"""
            write_doc(
                wk["html_file"],
                html_page_shell(
                    f"{tid} Proof Walkthrough ({tinfo.get('prefix', tid)})",
                    reader_body,
                    map_entries,
                    rel_root="../",
                    active_nav="walkthroughs",
                ),
            )

            pref_str = tinfo.get("prefix", tid)
            upstream_p = topic_source(tinfo)
            walk_cards_html.append(f"""
      <article class="topic-card" id="{html.escape(tid)}">
        <div class="card-head">
          <div class="card-title">
            <a href="{html.escape(wk['html_file'])}"><strong>{html.escape(tid)} <code>{html.escape(pref_str)}</code></strong></a>
            <span class="badge badge-p{html.escape(tinfo.get('priority', '1') or '1')}" style="margin-left:0.35rem;">Priority {html.escape(tinfo.get('priority', '1') or '1')}</span>
            <span class="badge badge-ok">{len(wk['rows'])} entries</span>
          </div>
          <div class="card-links">
            <span class="mono" style="color:var(--fg-muted);">{tinfo.get('files', 0):,} files · {tinfo.get('lines', 0):,} lines · {tinfo.get('decls', 0):,} decls</span>
            · <a href="{html.escape(proof_href)}"><strong>{read_label} →</strong></a>
            {f'· <a href="{html.escape(tinfo["map_html"])}">Map summary</a>' if tinfo.get('map_html') else ''}
            {f'· <a href="{GITHUB_REPO_URL}/blob/main/{html.escape(wk["gh_tsv"])}" target="_blank" rel="noopener">ROWS.tsv ↗</a>' if wk['gh_tsv'] else ''}
            · <a href="{html.escape(upstream_p)}" target="_blank" rel="noopener">Lean source ↗</a>
          </div>
        </div>
        <div style="margin-top:0.4rem;">{tsv_cell_to_html(tinfo.get('description', ''))}</div>
        <div class="card-meta-row"><strong>Results fed:</strong> <span>{tsv_cell_to_html(tinfo.get('results_fed', ''))}</span></div>
      </article>""")

        walk_dir_body = f"""
  <main class="page-wrap">
    <section class="hero-box">
      <h1>Proof walkthroughs</h1>
      <p>These longer readings cover <strong>{len(walkthroughs)} of {total_topics}</strong> topics.
      Choose a title for its definitions and statements, or go straight to the proof discussion.
      The accompanying tables contain {total_walk_rows} rows of definitions, statements and references.</p>
      <p><a href="architecture.html">Overview and theorem outlines</a> ·
        <a href="topics.html">All topics</a> ·
        <a href="{GITHUB_REPO_URL}/tree/main/topics">Latest reading files on GitHub ↗</a></p>
    </section>

    <div class="results-grid">
      {"".join(walk_cards_html)}
    </div>

    <footer class="site-footer">

      AI-written proof walkthroughs by <code>Gemini 4 Carbon (Google DeepMind) at high effort</code>, with statement corrections on <code>T021</code> by <code>Codex (OpenAI GPT-6.3 Astra, Ultra)</code>.
      Dedicated to the public domain under <a href="{GITHUB_REPO_URL}/blob/main/LICENSE">CC0 1.0</a>.
    </footer>
  </main>"""
        write_doc(
            "walkthroughs.html",
            html_page_shell(
                f"Worked Proof Walkthroughs ({len(walkthroughs)} / {total_topics})",
                walk_dir_body,
                map_entries,
                rel_root="",
                active_nav="walkthroughs",
            ),
        )

    # 2. Build docs/topics.html (700-Topic Interactive Directory)
    prefix_opts = "\n".join(
        f'<option value="{html.escape(top)}">{html.escape(top)} ({info["topics"]} topics)</option>'
        for top, info in sorted(by_top.items(), key=lambda kv: -kv[1]["lines"])
    )
    result_opts = "\n".join(
        f'<option value="{html.escape(r["name"])}">#{r["num"]:02d} Results.{html.escape(r["name"])}</option>'
        for r in RESULTS_29
    )
    topics_body = f"""
  <main class="page-wrap">
    <section class="hero-box">
      <h1>700-Topic Search &amp; Filter Directory</h1>
      <p style="margin:0.4rem 0 0;">
        Search across all <strong>{total_topics}</strong> size-bounded topics (<code>T001</code>–<code>T700</code>) of
        <a href="https://github.com/constantterm/gln/tree/{UPSTREAM_COMMIT}" target="_blank" rel="noopener"><code>constantterm/gln</code></a>
        by topic ID, module prefix, Lean declaration name, or mathematical keyword.
        Currently <strong>{mapped_topics} / {total_topics}</strong> topics (<strong>{pct_lines:.1f}%</strong> of indexed lines) carry complete definition and proof-route writeups.
      </p>
    </section>

    <div class="controls-bar" role="search">
      <input id="f-search" type="search" placeholder="Search T001..T700, module prefix, Lean declaration, or math keyword...">
      <select id="f-prefix" aria-label="Filter by top-level prefix">
        <option value="">All 16 prefixes ({total_topics})</option>
        {prefix_opts}
      </select>
      <select id="f-status" aria-label="Filter by status">
        <option value="">All statuses ({total_topics})</option>
        <option value="mapped">Mapped ({mapped_topics})</option>
        <option value="walkthrough">With a walkthrough ({len(walkthroughs)})</option>
        <option value="wip">In progress ({total_topics - mapped_topics})</option>
      </select>
      <select id="f-prio" aria-label="Filter by priority">
        <option value="">All priorities</option>
        <option value="1">Priority 1 (Apex / Main)</option>
        <option value="2">Priority 2 (Major Route)</option>
        <option value="3">Priority 3 (Supporting)</option>
        <option value="4">Priority 4 (Statement / Bridge)</option>
      </select>
      <select id="f-result" aria-label="Filter by Results theorem fed">
        <option value="">All 29 Results.* theorems</option>
        {result_opts}
      </select>
    </div>

    <div id="dir-summary" class="hero-meta" style="margin-bottom:0.85rem;font-weight:600;"></div>
    <div id="dir-list" class="results-grid" data-upstream-tree="{UPSTREAM_TREE}"></div>

    <footer class="site-footer">

      Dedicated to the public domain under <a href="{GITHUB_REPO_URL}/blob/main/LICENSE">CC0 1.0</a>.
    </footer>
  </main>
"""
    write_doc(
        "topics.html",
        html_page_shell(
            "700-Topic Directory",
            topics_body,
            map_entries,
            rel_root="",
            active_nav="topics",
            extra_scripts='<script defer src="assets/topics_data.js"></script>\n  <script defer src="assets/topics_page.js"></script>',
        ),
    )

    # 3. Build docs/index.html (Overview, 16-Prefix Summary, and 29 Results.* Navigator)
    prefix_rows_html = []
    for top, info in sorted(by_top.items(), key=lambda kv: -kv[1]["lines"]):
        if info["mapped"] == info["topics"] and info["map_html"]:
            st_cell = f'<span class="badge badge-ok">Mapped</span> · <a href="{html.escape(info["map_html"])}#{html.escape(folder_sections[top])}">Read map →</a>'
        elif info["mapped"] > 0:
            st_cell = f'<span class="badge badge-wip">{info["mapped"]}/{info["topics"]} mapped</span>'
        else:
            st_cell = '<span class="badge badge-wip">In progress (MAP_1)</span>'
        prefix_rows_html.append(
            f"<tr>"
            f'<td><a href="topics.html?prefix={html.escape(top)}"><code>{html.escape(top)}</code></a></td>'
            f'<td class="num">{info["topics"]:,}</td>'
            f'<td class="num">{info["files"]:,}</td>'
            f'<td class="num">{info["lines"]:,}</td>'
            f'<td class="num">{info["decls"]:,}</td>'
            f"<td>{st_cell}</td>"
            f"</tr>"
        )

    categories = []
    for r in RESULTS_29:
        if r["category"] not in categories:
            categories.append(r["category"])
    cat_tabs_html = '<button class="cat-tab active" data-cat="ALL" type="button">All 29 Theorems</button>\n' + "\n".join(
        f'<button class="cat-tab" data-cat="{html.escape(cat)}" type="button">{html.escape(cat)}</button>'
        for cat in categories
    )

    challenge_audit_href = "maps/MAP_4_Challenge_Functoriality.html#T110" if topics.get("T110", {}).get("mapped") else "topics.html?q=T110"
    results_audit_href = "maps/MAP_6_Results_Motives_AlgebraicGeometry_Abc.html#T021" if topics.get("T021", {}).get("mapped") else "topics.html?q=T021"

    result_cards_html = []
    for r in RESULTS_29:
        rname = r["name"]
        ch_url = f"{UPSTREAM_BLOB}/Challenge.lean#L{r['challenge_line']}"
        pr_path = r["proof_module"].replace(".", "/") + ".lean"
        pr_url = f"{UPSTREAM_BLOB}/{pr_path}#L{r['proof_line']}"

        # Merge curated key_topics + explicitly named feeding topics from TSVs
        combined_tids = []
        for tid in r["key_topics"] + topics_feeding_result.get(rname, []):
            if tid in topics and tid not in combined_tids:
                combined_tids.append(tid)

        topic_pills = []
        for tid in combined_tids[:16]:
            tinfo = topics[tid]
            thref = tinfo["map_html"] if tinfo["mapped"] else f"topics.html?q={tid}"
            topic_pills.append(
                f'<a class="topic-pill-inline" href="{html.escape(thref)}" title="{html.escape(tinfo["prefix"])}">{tid}</a>'
            )
        more_cnt = max(0, len(combined_tids) - 16)
        more_html = f' <a href="topics.html?result={html.escape(rname)}">(+{more_cnt} more)</a>' if more_cnt else ""
        entry_codes = ", ".join(f"<code>{html.escape(ep)}</code>" for ep in r["entrypoints"])

        definitions = ""
        if r.get("definitions"):
            links = " · ".join(
                f'<a href="{UPSTREAM_BLOB}/Challenge.lean#L{first}-L{last}">{html.escape(label)}</a>'
                for label, first, last in r["definitions"]
            )
            if rname == "section_conjecture_theorem":
                links += f' · <a href="sections.html">All 55 clauses and their proof references</a>'
            definitions = f'<div class="card-meta-row"><strong>Definitions in Challenge.lean</strong> {links}</div>'

        route_link_html = (
            f'<a href="architecture.html#{html.escape(proof_sections[rname])}"><strong>Proof outline (§3.{r["num"]}b) →</strong></a>'
            f' <a href="architecture.html#route-Results.{html.escape(rname)}">Statement and definitions</a>\n            '
            if has_global_map
            else ""
        )

        summary_html = r["summary"]
        if r["category"] == "Composite Alias Theorems":
            summary_html = summary_html.replace("`type_of%`", "<code>type_of%</code>")
            for link in r["entrypoints"]:
                dest = proof_sections[link.removeprefix("Results.")]
                summary_html = summary_html.replace(f"`{link}`", f'<a href="architecture.html#{dest}"><code>{link}</code></a>')
        if rname in assembly_links:
            route_link_html += f' <a href="{html.escape(assembly_links[rname])}">How the proof is assembled</a> '
        result_cards_html.append(f"""
      <article class="result-card" id="Results.{html.escape(rname)}" data-cat="{html.escape(r['category'])}">
        <div class="card-head">
          <div class="card-title">
            <span style="color:var(--fg-muted);">#{r['num']:02d}</span>
            <code>Results.{html.escape(rname)}</code>
            <span class="badge badge-p3" style="margin-left:0.35rem;">{html.escape(r['category'])}</span>
          </div>
          <div class="card-links">
            {route_link_html}<a href="{html.escape(ch_url)}" target="_blank" rel="noopener"><code>Challenge:{r['challenge_line']}</code> ↗</a>
            <a href="{html.escape(pr_url)}" target="_blank" rel="noopener">Lean proof · <code>{html.escape(r['proof_module'])}:{r['proof_line']}</code> ↗</a>
            <a href="{challenge_audit_href}">Challenge map</a>
            <a href="{results_audit_href}">Results map</a>
            <a href="topics.html?result={html.escape(rname)}">Feeding topics →</a>
          </div>
        </div>
        <div>{summary_html}</div>{definitions}
        <div class="card-meta-row"><strong>Proof references</strong> · {entry_codes}</div>
        <div class="card-meta-row"><strong>Related topics</strong> · {" ".join(topic_pills)}{more_html}</div>
      </article>""")

    map_cards_rows = []
    if has_global_map:
        map_cards_rows.append(
            f"<tr>"
            f'<td><a href="architecture.html"><strong>Architecture &amp; All 29 <code>Results.*</code> Proof Routes (<code>MAP.md</code>)</strong></a></td>'
            f"<td>All 16 prefixes (70-edge dependency graph &amp; §3.1–§3.29 routes)</td>"
            f'<td class="num">{total_topics:,}</td>'
            f'<td class="num">{total_files:,}</td>'
            f'<td class="num">{total_lines:,}</td>'
            f'<td class="num">{total_decls:,}</td>'
            f'<td><a href="{GITHUB_REPO_URL}/blob/main/MAP.md" target="_blank" rel="noopener">MD ↗</a> · '
            f'<a href="{GITHUB_REPO_URL}/blob/main/maps/TOPICS.tsv" target="_blank" rel="noopener">TOPICS.tsv ↗</a></td>'
            f"</tr>"
        )
    for me in map_entries:
        m_topics = [t for t in all_topics if t["map_base"] == me["base"]]
        m_files = sum(t["files"] for t in m_topics)
        m_lines = sum(t["lines"] for t in m_topics)
        m_decls = sum(t["decls"] for t in m_topics)
        prefs = ", ".join(f"<code>{p}</code>" for p in sorted({t["top"] for t in m_topics}))
        map_cards_rows.append(
            f"<tr>"
            f'<td><a href="{html.escape(me["html_file"])}"><strong>MAP {me["num"]}: {html.escape(me["label"])}</strong></a></td>'
            f"<td>{prefs}</td>"
            f'<td class="num">{len(m_topics):,}</td>'
            f'<td class="num">{m_files:,}</td>'
            f'<td class="num">{m_lines:,}</td>'
            f'<td class="num">{m_decls:,}</td>'
            f'<td><a href="{GITHUB_REPO_URL}/blob/main/maps/{html.escape(me["tsv_file"] or "")}" target="_blank" rel="noopener">TSV ↗</a></td>'
            f"</tr>"
        )

    open_work_html = (
        '<strong>Coverage</strong> · All <code>700 / 700</code> topics across all <code>16</code> top-level prefixes '
        '(<code>18,331,644</code> indexed lines, <code>100.0%</code>) and end-to-end proof routes for all <code>29</code> <code>Results.*</code> '
        'challenge theorems (<a href="architecture.html"><code>MAP.md</code></a>) are mapped. See the <a href="walkthroughs.html">longer readings available so far</a>.'
        if mapped_topics == total_topics
        else '<strong>Open work:</strong> <code>AnabelianGeometry</code> (<code>292</code> topics, <code>4,246,609</code> indexed lines), global synthesis <code>MAP.md</code>, and per-topic walkthroughs are in progress.'
    )

    index_body = f"""
  <main class="page-wrap">
    <section class="hero-box">
      <h1>Mathematical Topic Atlas of <code>constantterm/gln</code></h1>
      <p style="margin:0.5rem 0 0.9rem;">
        Follow a theorem from its statement to a proof outline and the original Lean proof.
        Each of the 700 topics has a map entry. Longer readings are available for selected topics.
        The source is <a href="https://github.com/constantterm/gln/tree/{UPSTREAM_COMMIT}"><code>constantterm/gln</code></a>
        at <code>{UPSTREAM_COMMIT[:12]}</code> (Lean and Mathlib v4.34.1).
        See <a href="{SUTHERLAND_URL}">Andrew V. Sutherland’s verification records</a> for independent kernel checks.
      </p>
      <nav class="atlas-start" aria-label="Start reading">
        <a href="architecture.html">Read the atlas</a>
        <a href="#theorems-navigator">Find a theorem</a>
        <a href="topics.html">Search topics</a>
        <a href="walkthroughs.html">Proof walkthroughs ({len(walkthroughs)})</a>
        <a href="sections.html">Section guide</a>
        <a href="{PDF_DOWNLOAD_URL}">Download the PDF</a>
        <a href="{GITHUB_REPO_URL}/tree/main/index">Data and indexes ↗</a>
      </nav>
      <div class="metrics-grid">
        <div class="metric-card">
          <div class="metric-val">{mapped_topics:,} / {total_topics:,}</div>
          <div class="metric-lbl">Topics mapped ({sum(1 for info in by_top.values() if info["mapped"] == info["topics"])} of {len(by_top)} prefixes complete)</div>
        </div>
        <div class="metric-card">
          <div class="metric-val">{mapped_lines:,}</div>
          <div class="metric-lbl">Indexed lines mapped ({pct_lines:.1f}% of {total_lines:,})</div>
        </div>
        <div class="metric-card">
          <div class="metric-val">{mapped_decls:,}</div>
          <div class="metric-lbl">Declarations covered (of {total_decls:,})</div>
        </div>
        <div class="metric-card">
          <div class="metric-val">29 / 29</div>
          <div class="metric-lbl"><code>Results.*</code> target routes (<a href="architecture.html">routes →</a> · <a href="#theorems-navigator">cards ↓</a>)</div>
        </div>
      </div>
      <p class="hero-meta" style="margin:0.4rem 0 0;">
        <strong>Scope &amp; boundary:</strong> This project reads the Lean source files strictly as text and articulates what the library's declarations define
        (flagging where a Lean definition differs from or restricts classical terminology) and how its proofs and reductions are organized assuming kernel validity.
        It does not perform an independent Lean kernel check itself.
        {open_work_html}
      </p>
    </section>

    <section>
      <h2>1. Published Topic Map Readers &amp; Book Edition</h2>
      <p>
        Every <code>Module.Path:line</code> badge inside the reader pages links directly to the corresponding Lean file and line in
        <code>constantterm/gln</code> at commit <code>{UPSTREAM_COMMIT[:12]}</code>. For a linear printable book containing the global architecture, all 29 proof routes, all six topic-map chapters (<code>700 / 700</code> topics), and the 700-topic directory,
        download <a href="{PDF_DOWNLOAD_URL}"><strong><code>constantterm-gln-atlas.pdf</code></strong></a>
        (editable LaTeX source in <a href="{GITHUB_REPO_URL}/blob/main/tex/constantterm-gln-atlas.tex" target="_blank" rel="noopener"><code>tex/constantterm-gln-atlas.tex</code></a>).
        For <a href="#Results.section_conjecture_theorem">result 18</a>, read the <a href="sections.html">section guide</a> alongside the print edition. The 57 references in the proof serve 55 clauses. The Ihara argument uses T074. In the spectral decomposition and multiplicity-one statements the weight grows with the pro-<em>p</em> group fixed.
        Start with <a href="architecture.html"><strong><code>MAP.md</code> (Architecture &amp; 29 Routes)</strong></a>,
        <a href="{challenge_audit_href}"><strong><code>T110 Challenge</code></strong></a>, and
        <a href="{results_audit_href}"><strong><code>T021 Results</code></strong></a> for an immediate audit of the 29 target statements and top-level proofs.
      </p>
      <div class="table-wrap">
        <table>
          <thead>
            <tr>
              <th>Reader Page</th>
              <th>Top-Level Prefixes</th>
              <th class="num">Topics</th>
              <th class="num">Files</th>
              <th class="num">Indexed Lines</th>
              <th class="num">Declarations</th>
              <th>Data</th>
            </tr>
          </thead>
          <tbody>
            {"".join(map_cards_rows)}
          </tbody>
        </table>
      </div>
    </section>

    <section id="theorems-navigator">
      <h2>2. Navigator for the 29 <code>Results.*</code> Challenge Theorems</h2>
      <p>
        Each card compares the standalone target specification in <code>Challenge.lean</code> (37,779 lines on top of Mathlib, checked across 3,858 obligations by <code>comparator.json</code>)
        with its proof entrypoint in <code>Results/Main.lean</code>, <code>Results/Definitions.lean</code>, or <code>Results/Beyond.lean</code>, and links to the mapped topics on its proof route.
      </p>
      <div style="margin: 0.75rem 0;">
        <input id="results-search" type="search" placeholder="Filter the 29 Results.* theorems by name, mathematical object, or declaration..." style="width:100%;max-width:520px;padding:0.48rem 0.7rem;border:1px solid var(--border);border-radius:5px;background:var(--bg-card);color:var(--fg);">
      </div>
      <div class="cat-tabs">{cat_tabs_html}</div>
      <div class="results-grid">
        {"".join(result_cards_html)}
      </div>
    </section>

    <section style="margin-top:2.4rem;">
      <h2>3. Complete 16-Prefix Coverage Breakdown (<a href="topics.html">explore all 700 topics →</a>)</h2>
      <div class="table-wrap">
        <table>
          <thead>
            <tr>
              <th>Top-Level Prefix</th>
              <th class="num">Topics</th>
              <th class="num">Indexed Files</th>
              <th class="num">Indexed Lines</th>
              <th class="num">Declarations</th>
              <th>Status</th>
            </tr>
          </thead>
          <tbody>
            {"".join(prefix_rows_html)}
            <tr>
              <td><strong>Total</strong></td>
              <td class="num"><strong>{total_topics:,}</strong></td>
              <td class="num"><strong>{total_files:,}</strong></td>
              <td class="num"><strong>{total_lines:,}</strong></td>
              <td class="num"><strong>{total_decls:,}</strong></td>
              <td><strong>{mapped_topics:,} / {total_topics:,} mapped ({pct_lines:.1f}% of lines)</strong></td>
            </tr>
          </tbody>
        </table>
      </div>
    </section>

    <section class="site-footer">
      <h3 style="color:var(--fg);margin-top:0;">Credits, Provenance, and Rights</h3>

      <ul>
        <li>AI-produced theorem index, section guide, web navigation and corrections to results 7 and 18 and the file counts by Codex (OpenAI GPT-6.3 Astra, Ultra).</li>
        <li><strong>Static indexing and declaration-inspection tools</strong> (<code>tools/gln_index.py</code>, <code>tools/show.py</code>): AI-created by <code>Claude Opus 5.5 (Anthropic) at effort max</code>; CLI portability adaptations by <code>Gemini 4 Carbon at high effort</code>.</li>
        <li><strong>Mathematical topic maps and TSV tables</strong> (<code>maps/</code>): AI-written by <code>Claude Opus 5.5 (Anthropic) at effort high</code> and <code>Gemini 4 Carbon at high effort</code>.</li>
        <li><strong>Global architecture and 29-theorem proof-route synthesis</strong> (<a href="architecture.html"><code>MAP.md</code></a>): AI-written by <code>Gemini 4 Carbon at high effort</code>, synthesizing topic maps by <code>Claude Opus 5.5 (Anthropic) at effort high</code> and <code>Gemini 4 Carbon at high effort</code>.</li>
        <li><strong>LaTeX PDF edition and web navigator</strong> (<code>constantterm-gln-atlas.pdf</code>, <code>tex/</code>, <code>docs/</code>, <code>tools/build_editions.py</code>): AI-typeset and AI-created by <code>Gemini 4 Carbon at high effort</code>.</li>
      </ul>
      <p>
        All AI-written mathematical prose, topic maps, TSV tables, web pages, LaTeX sources, and helper scripts created for this repository are dedicated to the public domain under
        <a href="{GITHUB_REPO_URL}/blob/main/LICENSE" target="_blank" rel="noopener">CC0 1.0 Universal</a>.
        The upstream Lean 4 library <a href="https://github.com/constantterm/gln" target="_blank" rel="noopener"><code>constantterm/gln</code></a> is a separate work licensed under <code>Apache-2.0</code> by its upstream author(s).
      </p>
    </section>
  </main>
"""
    write_doc("index.html", html_page_shell("Overview & 29 Theorems", index_body, map_entries, rel_root="", active_nav="index"))


# ---------------------------------------------------------------------------
# Part B: Build Pure-ASCII LaTeX Book Source & Sequential Single-Process PDF
# ---------------------------------------------------------------------------

def scrub_map_intro_for_latex(blocks):
    """Skip the H1 title and file-level attribution line of a MAP_*.md chapter because
    the book chapter header and front page already state them cleanly."""
    out = []
    for idx, blk in enumerate(blocks):
        if idx == 0 and blk["type"] == "heading" and blk["level"] == 1:
            continue
        if idx <= 2 and blk["type"] == "para" and "Generated" in blk["text"]:
            continue
        out.append(blk)
    return out


def render_blocks_to_latex(blocks):
    tex = []
    for blk in blocks:
        btype = blk["type"]
        if btype == "hr":
            tex.append(r"\bigskip\noindent\rule{\textwidth}{0.4pt}\bigskip")
        elif btype == "heading":
            lvl = blk["level"]
            raw_t = blk["text"]
            mt = re.match(r"^(T\d{3})\b", raw_t)
            m_route = re.match(r"^3\.(\d+)\s+`?(Results\.[A-Za-z0-9_]+)`?", raw_t)
            # Strip manual leading section numbering (e.g. "1. What..." or "4.1 `Artin...`") so LaTeX does not double-number
            clean_t = raw_t if mt else re.sub(r"^\d+(?:\.\d+)*\.?\s+", "", raw_t)
            htxt = inline_md_to_latex(clean_t)
            if mt:
                lbl_line = f"\\label{{sec:{mt.group(1)}}}"
            elif m_route:
                lbl_line = f"\\label{{sec:route-{m_route.group(2)}}}"
            else:
                lbl_line = ""
            if lvl <= 2:
                tex.append(f"\n\\section{{{htxt}}}{lbl_line}\n")
            elif lvl == 3:
                tex.append(f"\n\\subsection{{{htxt}}}{lbl_line}\n")
            else:
                tex.append(f"\n\\subsubsection{{{htxt}}}{lbl_line}\n")
        elif btype == "math":
            inner = sanitize_math_span_for_latex(blk["math"], is_display=True)
            tex.append(rf"\fitdisplay{{{inner}}}")
        elif btype == "para":
            tex.append("\n" + inline_md_to_latex(blk["text"]) + "\n")
        elif btype == "list":
            env = "enumerate" if blk["ordered"] else "itemize"
            tex.append(f"\\begin{{{env}}}")
            for it in blk["items"]:
                item_txt = inline_md_to_latex(" ".join(it["text_lines"]))
                if it["subitems"]:
                    senv = "enumerate" if it["sub_ordered"] else "itemize"
                    sub_tex = "\n".join(
                        "  \\item " + inline_md_to_latex(" ".join(sl)) for sl in it["subitems"]
                    )
                    tex.append(f"\\item {item_txt}\n\\begin{{{senv}}}\n{sub_tex}\n\\end{{{senv}}}")
                else:
                    tex.append(f"\\item {item_txt}")
            tex.append(f"\\end{{{env}}}")
        elif btype == "table":
            ncols = len(blk["header"])
            aligns = blk["aligns"] + ["left"] * max(0, ncols - len(blk["aligns"]))
            table_font = r"\small"
            # Compute alignment-aware column specs summing to <= 0.94\textwidth so no table overflows horizontally
            if ncols == 10:
                table_font = r"\scriptsize\setlength{\tabcolsep}{2.2pt}"
                colspec = (
                    r">{\raggedright\arraybackslash}p{0.132\textwidth} r r "
                    r">{\raggedleft\arraybackslash}p{0.088\textwidth} "
                    r">{\raggedleft\arraybackslash}p{0.102\textwidth} "
                    r">{\raggedleft\arraybackslash}p{0.090\textwidth} "
                    r">{\raggedleft\arraybackslash}p{0.090\textwidth} "
                    r">{\raggedleft\arraybackslash}p{0.084\textwidth} "
                    r">{\raggedleft\arraybackslash}p{0.094\textwidth} "
                    r">{\raggedleft\arraybackslash}p{0.078\textwidth}"
                )
            elif ncols == 6 and aligns[1] == "left":
                table_font = r"\footnotesize\setlength{\tabcolsep}{3.5pt}"
                colspec = (
                    r">{\raggedright\arraybackslash}p{0.145\textwidth} "
                    r">{\raggedright\arraybackslash}p{0.145\textwidth} "
                    r"r r r >{\raggedright\arraybackslash}p{0.300\textwidth}"
                )
            elif ncols == 6:
                colspec = r">{\raggedright\arraybackslash}p{0.20\textwidth} r r r r >{\raggedright\arraybackslash}p{0.31\textwidth}"
            elif ncols == 5:
                colspec = r">{\raggedright\arraybackslash}p{0.15\textwidth} r r >{\raggedright\arraybackslash}p{0.19\textwidth} >{\raggedright\arraybackslash}p{0.30\textwidth}"
            elif ncols == 4:
                colspec = r">{\raggedright\arraybackslash}p{0.20\textwidth} >{\raggedright\arraybackslash}p{0.17\textwidth} >{\raggedright\arraybackslash}p{0.25\textwidth} >{\raggedright\arraybackslash}p{0.24\textwidth}"
            else:
                w = round(0.88 / max(1, ncols), 3)
                colspec = " ".join(
                    ("r" if aligns[c] == "right" else rf">{{\raggedright\arraybackslash}}p{{{w}\textwidth}}")
                    for c in range(ncols)
                )
            head_cells = " & ".join(
                rf"\textbf{{{inline_md_to_latex(blk['header'][c])}}}" for c in range(ncols)
            )
            tex.append(rf"\begingroup{table_font}")
            tex.append(rf"\begin{{longtable}}{{{colspec}}}")
            tex.append(r"\toprule")
            tex.append(head_cells + r" \\ \midrule \endhead")
            tex.append(r"\bottomrule \endfoot")
            for row in blk["rows"]:
                padded = row + [""] * max(0, ncols - len(row))
                rcells = " & ".join(inline_md_to_latex(padded[c]) for c in range(ncols))
                tex.append(rcells + r" \\")
            tex.append(r"\end{longtable}")
            tex.append(r"\endgroup")

    return "\n".join(tex)


def build_latex_source(map_entries, topics):
    os.makedirs(TEX_DIR, exist_ok=True)
    all_topics = sorted(topics.values(), key=lambda x: int(x["topic_id"][1:]))
    total_topics = len(all_topics)
    total_files = sum(t["files"] for t in all_topics)
    total_lines = sum(t["lines"] for t in all_topics)
    total_decls = sum(t["decls"] for t in all_topics)

    mapped_list = [t for t in all_topics if t["mapped"]]
    mapped_topics = len(mapped_list)
    mapped_files = sum(t["files"] for t in mapped_list)
    mapped_lines = sum(t["lines"] for t in mapped_list)
    mapped_decls = sum(t["decls"] for t in mapped_list)
    pct_lines = (100.0 * mapped_lines / total_lines) if total_lines else 0.0

    by_top = collections.defaultdict(lambda: {"topics": 0, "mapped": 0, "files": 0, "lines": 0, "decls": 0})
    for t in all_topics:
        bt = by_top[t["top"]]
        bt["topics"] += 1
        bt["files"] += t["files"]
        bt["lines"] += t["lines"]
        bt["decls"] += t["decls"]
        if t["mapped"]:
            bt["mapped"] += 1

    # 16-prefix table rows
    pref_rows_tex = []
    for top, info in sorted(by_top.items(), key=lambda kv: -kv[1]["lines"]):
        st = "Complete" if info["mapped"] == info["topics"] else (
            f"{info['mapped']}/{info['topics']} mapped" if info["mapped"] else "In progress"
        )
        pref_rows_tex.append(
            rf"\leancode{{{text_or_code_to_latex(top, in_code=True)}}} & "
            rf"{info['topics']:,} & {info['files']:,} & {info['lines']:,} & {info['decls']:,} & {st} \\"
        )

    # All Lean files at UPSTREAM_COMMIT end in LF. Each contributes
    # one trailing empty field to the indexer's split on newline.
    challenge = by_top["Challenge"]
    if challenge["files"] != 1 or challenge["lines"] != 37780:
        raise ValueError("Check the Challenge.lean row against the pinned source")
    solution_files = total_files - challenge["files"]
    solution_newlines = total_lines - challenge["lines"] - solution_files

    global_map_path = find_global_map_path()
    has_global_map = global_map_path is not None

    # 29 Results.* overview items in Chapter 1
    res_items_tex = []
    for r in RESULTS_29:
        rname_tex = text_or_code_to_latex(f"Results.{r['name']}", in_code=True)
        pmod_tex = text_or_code_to_latex(f"{r['proof_module']}:{r['proof_line']}", in_code=True)
        sum_tex = inline_md_to_latex(r["summary"])
        ep_tex = ", ".join(rf"\leancode{{{text_or_code_to_latex(ep, in_code=True)}}}" for ep in r["entrypoints"])
        kt_parts = []
        for tid in r["key_topics"]:
            if tid in topics and topics[tid]["mapped"]:
                kt_parts.append(rf"\hyperref[sec:{tid}]{{\leancode{{{tid}}}}}")
            else:
                kt_parts.append(rf"\leancode{{{tid}}}")
        kt_tex = ", ".join(kt_parts)
        route_ref_tex = (
            rf" \textit{{Proof route:}} \hyperref[sec:route-Results.{r['name']}]{{Section~\ref*{{sec:route-Results.{r['name']}}}}}."
            if has_global_map
            else ""
        )
        res_items_tex.append(
            rf"\item[\textbf{{{r['num']}.}}] \leancode{{{rname_tex}}} "
            rf"(\leancode{{Challenge:{r['challenge_line']}}}, proof at \leancode{{{pmod_tex}}}; "
            rf"\textit{{{text_or_code_to_latex(r['category'])}}}). {sum_tex} "
            rf"\textit{{Entrypoints:}} {ep_tex}. \textit{{Key topics:}} {kt_tex}.{route_ref_tex}"
        )

    # Chapters from MAP.md and maps/MAP_*.md (plus optional topics/*.md)
    chapters_tex = []
    if has_global_map:
        raw_global = open(global_map_path, encoding="utf-8").read()
        blks = scrub_map_intro_for_latex(parse_markdown_blocks(raw_global))
        chapters_tex.append(
            "\\chapter{Global Architecture and End-to-End Proof Routes to the 29 \\texttt{Results.*} Theorems}\n"
            "\\label{chap:architecture}\n"
            + render_blocks_to_latex(blks)
        )

    CHAPTER_TITLES = {
        1: "AnabelianGeometry",
        2: "GaussianModel",
        3: "ArtinConjecture",
        4: "Challenge and Functoriality",
        5: "AutomorphicForms, PCurvature, Reciprocity, and ZilberPink",
        6: "Results, Motives, PadicHodgeTheory, AbelianVarieties, AbcConjecture, AlgebraicGeometry, and ForMathlib",
    }
    for me in map_entries:
        raw_md = open(os.path.join(MAPS_DIR, me["md_file"]), encoding="utf-8").read()
        blks = scrub_map_intro_for_latex(parse_markdown_blocks(raw_md))
        ch_title = CHAPTER_TITLES.get(me["num"], me["label"])
        chapters_tex.append(
            f"\\chapter{{{text_or_code_to_latex(ch_title)}}}\n"
            f"\\label{{chap:map{me['num']}}}\n"
            + render_blocks_to_latex(blks)
        )

    if os.path.isdir(TOPICS_WALK_DIR):
        walk_files = sorted(fn for fn in os.listdir(TOPICS_WALK_DIR) if fn.endswith(".md"))
        if walk_files:
            walk_parts = ["\\chapter{Detailed Topic Proof Walkthroughs}\n"]
            for fn in walk_files:
                raw_w = open(os.path.join(TOPICS_WALK_DIR, fn), encoding="utf-8").read()
                blks = parse_markdown_blocks(raw_w)
                walk_parts.append(render_blocks_to_latex(blks))
            chapters_tex.append("\n".join(walk_parts))

    # Appendix A: Compact 700-topic index table
    app_rows_tex = []
    for t in all_topics:
        tid = t["topic_id"]
        tid_cell = rf"\hyperref[sec:{tid}]{{\leancode{{{tid}}}}}" if t["mapped"] else rf"\leancode{{{tid}}}"
        pref_cell = rf"\leancode{{{text_or_code_to_latex(t['prefix'], in_code=True)}}}"
        st_cell = f"P{t['priority']}" if t["mapped"] else "WIP"
        app_rows_tex.append(
            f"{tid_cell} & {pref_cell} & {t['files']:,} & {t['lines']:,} & {t['decls']:,} & {st_cell} \\\\"
        )

    if mapped_topics == total_topics:
        coverage_status_tex = (
            rf"\textbf{{Edition coverage status:}} \textbf{{{mapped_topics:,} of {total_topics:,} topics}} mapped across "
            rf"all {len(by_top)} top-level prefixes (\textbf{{{mapped_lines:,} of {total_lines:,} indexed lines, {pct_lines:.1f}\%}}; "
            rf"{mapped_files:,} of {total_files:,} indexed files; {mapped_decls:,} of {total_decls:,} declarations), "
            rf"together with the global 16-prefix architecture, 70-edge cross-folder dependency graph, and end-to-end "
            rf"proof routes for all 29 \texttt{{Results.*}} challenge theorems (Chapter~\ref{{chap:architecture}}). "
            rf"Detailed step-by-step per-topic proof walkthroughs are in progress."
        )
        appendix_intro_tex = (
            r"All 700 topics (\texttt{P1}--\texttt{P4}) are mapped in the preceding chapters; "
            r"click any topic ID to jump directly to its section."
        )
    else:
        coverage_status_tex = (
            rf"\textbf{{Edition coverage status:}} \textbf{{{mapped_topics:,} of {total_topics:,} topics}} mapped across "
            rf"15 of the 16 top-level prefixes (\textbf{{{mapped_lines:,} of {total_lines:,} indexed lines, {pct_lines:.1f}\%}}; "
            rf"{mapped_files:,} of {total_files:,} indexed files; {mapped_decls:,} of {total_decls:,} declarations). "
            rf"The remaining top-level prefix \texttt{{AnabelianGeometry}}, global route synthesis, and per-topic proof walkthroughs are in progress."
        )
        appendix_intro_tex = (
            r"Topics marked \texttt{P1}--\texttt{P4} are mapped in full in the preceding chapters (click the topic ID to jump to its section); "
            r"topics marked \texttt{WIP} are in progress."
        )

    tex_doc = rf"""\documentclass[10pt,oneside]{{book}}
\usepackage[T1]{{fontenc}}
\usepackage{{lmodern}}
\usepackage[scaled=0.86]{{inconsolata}}
\usepackage[a4paper,margin=2.1cm,bottom=2.3cm,headheight=14pt]{{geometry}}
\usepackage{{microtype}}
\usepackage{{graphicx}}
\usepackage{{amsmath,amssymb,mathtools}}
\usepackage{{booktabs,longtable,array}}
\usepackage{{enumitem}}
\usepackage{{xcolor}}
\usepackage{{fancyhdr}}
\usepackage{{titlesec}}
\usepackage{{xurl}}
\usepackage[hypertexnames=false,colorlinks=true,linkcolor=blue!45!black,urlcolor=blue!50!black,citecolor=blue!45!black,bookmarksnumbered=true,bookmarksopen=true]{{hyperref}}

% Standard mathematical delimiters without extra math-alphabet slots
\providecommand{{\lt}}{{<}}
\providecommand{{\gt}}{{>}}
\providecommand{{\llbracket}}{{[\![}}
\providecommand{{\rrbracket}}{{]\!]}}
\providecommand{{\bigsqcap}}{{\mathop{{\vphantom{{\bigcap}}\mathchoice{{\textstyle\sqcap}}{{\sqcap}}{{\scriptstyle\sqcap}}{{\scriptscriptstyle\sqcap}}}}}}

% Auto-fitting display math box so wide single-line Lean theorem displays never clip past margins
\newsavebox{{\glndispbox}}
\newcommand{{\fitdisplay}}[1]{{%
  \par\smallskip\noindent
  \begin{{center}}%
  \sbox{{\glndispbox}}{{$\displaystyle #1$}}%
  \ifdim\wd\glndispbox>\linewidth
    \resizebox{{\linewidth}}{{!}}{{\usebox{{\glndispbox}}}}%
  \else
    \usebox{{\glndispbox}}%
  \fi
  \end{{center}}%
  \smallskip
}}

% Inline Lean identifier macro with discretionary breakpoints
\newcommand{{\leancode}}[1]{{\texttt{{\small #1}}}}

% Gentle line-breaking tolerances for long qualified Lean names and inline formulas
\setlength{{\emergencystretch}}{{5.5em}}
\relpenalty=200
\binoppenalty=250
\hbadness=6000
\hfuzz=1.5pt
\setlist[itemize]{{topsep=3pt,itemsep=2pt,parsep=1pt,leftmargin=1.5em}}
\setlist[enumerate]{{topsep=3pt,itemsep=2pt,parsep=1pt,leftmargin=1.7em}}
\setcounter{{tocdepth}}{{2}}
\setcounter{{secnumdepth}}{{2}}

% Raggedright chapter and section headings so long Lean topic names wrap cleanly
\titleformat{{\chapter}}[display]{{\normalfont\LARGE\bfseries\raggedright}}{{\chaptername\ \thechapter}}{{0.4em}}{{\huge\raggedright}}
\titlespacing*{{\chapter}}{{0pt}}{{-10pt}}{{16pt}}
\titleformat{{\section}}{{\normalfont\Large\bfseries\raggedright}}{{\thesection}}{{0.7em}}{{}}
\titleformat{{\subsection}}{{\normalfont\large\bfseries\raggedright}}{{\thesubsection}}{{0.6em}}{{}}
\titleformat{{\subsubsection}}{{\normalfont\normalsize\bfseries\raggedright}}{{\thesubsubsection}}{{0.5em}}{{}}

\pagestyle{{fancy}}
\fancyhf{{}}
\fancyhead[L]{{\small\nouppercase{{\leftmark}}}}
\fancyhead[R]{{\small\thepage}}
\renewcommand{{\headrulewidth}}{{0.4pt}}

\hypersetup{{
  pdftitle={{Mathematical Topic Atlas of constantterm/gln}},
  pdfauthor={{Claude Opus 5.5 (Anthropic) at effort high, Claude Opus 5.5 (Anthropic) at effort max, Gemini 4 Carbon at high effort and Codex (OpenAI GPT-6.3 Astra, Ultra)}},
  pdfsubject={{Mathematical organization, classical definition comparisons, theorem statements, and proof routes for constantterm/gln (commit 2e2c0bfdd88e)}}
}}

\begin{{document}}
\frontmatter

% ---------------- Title Page ----------------
\begin{{titlepage}}
\centering
\vspace*{{1.2cm}}
{{\LARGE\bfseries Mathematical Topic Atlas of \texttt{{constantterm/gln}}\par}}
\vspace{{0.55cm}}
{{\large Topic Decomposition, Classical Definition Comparisons, Theorem Statements,\\[2pt]
and Cross-Folder Proof Routes for the 18.2M-Line Lean~4 Library\par}}
\vspace{{0.45cm}}
{{\normalsize Upstream target commit: \texttt{{{UPSTREAM_COMMIT}}}\par}}

\vspace{{0.9cm}}
\begin{{minipage}}{{0.92\textwidth}}
\small
{coverage_status_tex}

\medskip
\textbf{{Scope and boundary:}} This volume reads the Lean~4 source files of \texttt{{constantterm/gln}}
as text and articulates in mathematical prose and \LaTeX{{}} what its declarations define on top of Mathlib
(comparing each main Lean definition against classical terminology and noting any specialization, extra
hypothesis, or synthetic construction), what its main theorems state (\texttt{{Module:line}}), how its
proofs and reductions are structured across folders, and which of the 29 \texttt{{Results.*}} challenge
theorems each topic feeds. It documents definitions and proof structure assuming kernel validity and does
not perform an independent Lean kernel check itself.

\medskip
\textbf{{Upstream references:}}
\begin{{itemize}}
  \item Upstream Lean~4 library: \url{{https://github.com/constantterm/gln}}
  at commit \texttt{{2e2c0bfdd88e}} (Apache License, Version~2.0; {solution_files:,} solution files, {solution_newlines:,} newline characters, Lean~v4.34.1, Mathlib~v4.34.1).
  \item Standalone target specification \texttt{{Challenge.lean}} (37,779 lines on top of Mathlib specifying the 29 \texttt{{Results.*}} theorems across 3,858 \texttt{{comparator.json}} obligations) and independent kernel-verification records: Andrew~V.~Sutherland, \url{{{SUTHERLAND_URL}}}.
  \item Interactive web navigator and machine-readable TSV tables: \url{{https://kokunoyumeto.github.io/gln-atlas/}} and \url{{{GITHUB_REPO_URL}}}.
\end{{itemize}}
\end{{minipage}}

\vfill
\noindent\rule{{0.92\textwidth}}{{0.5pt}}\\[0.35cm]
\begin{{minipage}}{{0.92\textwidth}}
\footnotesize
\textbf{{Generated.}}\\[4pt]
\textbf{{AI authorship and provenance:}}
\begin{{itemize}}[topsep=2pt,itemsep=1pt,leftmargin=1.3em]
  \item Theorem index, section guide, web navigation and corrections to results 7 and 18 and the file counts by Codex (OpenAI GPT-6.3 Astra, Ultra).
  \item Static indexing and declaration-inspection tools (\texttt{{tools/gln\_index.py}}, \texttt{{tools/show.py}}): AI-created by \texttt{{Claude Opus 5.5 (Anthropic) at effort max}}; CLI adaptations by \texttt{{Gemini 4 Carbon at high effort}}.
  \item Mathematical topic maps and definition/theorem audits (\texttt{{MAP\_1}}--\texttt{{MAP\_6}}): AI-written by \texttt{{Claude Opus 5.5 (Anthropic) at effort high}} and \texttt{{Gemini 4 Carbon at high effort}}.
  \item Global architecture and 29-theorem proof-route synthesis (\texttt{{MAP.md}}): AI-written by \texttt{{Gemini 4 Carbon at high effort}}, synthesizing topic maps by \texttt{{Claude Opus 5.5 (Anthropic) at effort high}} and \texttt{{Gemini 4 Carbon at high effort}}.
  \item \LaTeX{{}} PDF edition and web navigator: AI-typeset and AI-created by \texttt{{Gemini 4 Carbon at high effort}}.
\end{{itemize}}
\end{{minipage}}
\end{{titlepage}}

\tableofcontents

\mainmatter

\chapter{{Overview, Coverage Summary, and the 29 \texttt{{Results.*}} Theorems}}
\label{{chap:overview}}

\section{{Purpose and Methodology}}

Independent Lean~4 kernel checkers verify that the assembly module \leancode{{Results.All}} of
\href{{https://github.com/constantterm/gln}}{{\leancode{{constantterm/gln}}}} (commit \leancode{{{UPSTREAM_COMMIT}}})
discharges the 3,858 declaration obligations of \leancode{{Challenge.lean}} without extra axioms or \leancode{{sorry}}
tokens. Kernel verification alone, however, does not exhibit in standard mathematical language what the 37,779 lines of
preliminary definitions in \leancode{{Challenge.lean}} say, or how the 129,496 modules of the library organize their
intermediate reductions. Virtually no module in the upstream repository carries a module docstring.

This atlas partitions the repository (together with \leancode{{Challenge.lean}}) into {total_topics:,} size-bounded topics
(\leancode{{T001}}--\leancode{{T700}}, at most 450,000 indexed lines per topic) and records for each mapped topic:
\begin{{enumerate}}
  \item \textbf{{Definition comparisons (\leancode{{Module:line}}):}} what the main Lean structures and predicates define on top of Mathlib, and how each compares against the classical mathematical notion of the same name---explicitly flagging where a Lean statement matches the classical definition, where it adds hypotheses or restricts to a subcase, and where it introduces an internal synthetic framework guarded by dedicated non-vacuity theorems in \leancode{{Results.Definitions}}.
  \item \textbf{{Main theorem statements (\leancode{{Module:line}}):}} statements in mathematical prose and \LaTeX{{}}, read directly from \leancode{{Statement}}, \leancode{{Main}}, \leancode{{Assembly}}, and \leancode{{Defs}} modules via \leancode{{tools/show.py}} rather than inferred from module names.
  \item \textbf{{Proof routes and dependency links:}} module import edges (\leancode{{imports.tsv}}) and cross-folder exit theorems connecting the 15 subject folders into \leancode{{Results}}.
\end{{enumerate}}

\noindent\textbf{{Counting lines.}} The {solution_files:,} solution files contain {solution_newlines:,} newline characters. The same checkout includes \leancode{{Challenge.lean}} with 37,779 more. Each file ends in a newline, so splitting on newlines leaves one extra empty field per file. This gives {total_lines:,} indexed lines in {total_files:,} files across the {total_topics:,} topics of \leancode{{index/topics.tsv}}.

\section{{Coverage Across All 16 Top-Level Prefixes}}

\begingroup\small
\begin{{longtable}}{{>{{\raggedright\arraybackslash}}p{{0.25\textwidth}} r r r r >{{\raggedright\arraybackslash}}p{{0.17\textwidth}}}}
\toprule
\textbf{{Top-Level Prefix}} & \textbf{{Topics}} & \textbf{{Files}} & \textbf{{Indexed Lines}} & \textbf{{Decls}} & \textbf{{Status}} \\
\midrule \endhead
\bottomrule \endfoot
{chr(10).join(pref_rows_tex)}
\midrule
\textbf{{Total}} & \textbf{{{total_topics:,}}} & \textbf{{{total_files:,}}} & \textbf{{{total_lines:,}}} & \textbf{{{total_decls:,}}} & \textbf{{{mapped_topics:,}/{total_topics:,} ({pct_lines:.1f}\%)}} \\
\end{{longtable}}
\endgroup

For a direct side-by-side audit of the 29 target specifications in \leancode{{Challenge.lean}} and their top-level discharges in \leancode{{Results/Main.lean}}, \leancode{{Results/Definitions.lean}}, and \leancode{{Results/Beyond.lean}}, see Chapter~\ref{{chap:architecture}} (end-to-end routes for all 29 theorems), Topic~\hyperref[sec:T110]{{\leancode{{T110}} (\leancode{{Challenge}})}} in Chapter~\ref{{chap:map4}}, and Topic~\hyperref[sec:T021]{{\leancode{{T021}} (\leancode{{Results}})}} in Chapter~\ref{{chap:map6}}.

\section{{Guide to the 29 \texttt{{Results.*}} Challenge Theorems}}

\begin{{itemize}}[leftmargin=2.1em,itemsep=4pt]
{chr(10).join(res_items_tex)}
\end{{itemize}}

{chr(10).join(chapters_tex)}

\appendix
\chapter{{Directory of All 700 Topics (\texttt{{T001}}--\texttt{{T700}})}}
\label{{app:topics}}

{appendix_intro_tex}

\begingroup\footnotesize
\begin{{longtable}}{{l >{{\raggedright\arraybackslash}}p{{0.44\textwidth}} r r r l}}
\toprule
\textbf{{ID}} & \textbf{{Module Prefix}} & \textbf{{Files}} & \textbf{{Lines}} & \textbf{{Decls}} & \textbf{{State}} \\
\midrule \endhead
\bottomrule \endfoot
{chr(10).join(app_rows_tex)}
\end{{longtable}}
\endgroup

\end{{document}}
"""

    # Enforce pure 7-bit ASCII on the generated .tex source
    non_ascii = [(i, ch, ord(ch)) for i, ch in enumerate(tex_doc) if ord(ch) > 127]
    if non_ascii:
        sample = ", ".join(f"pos {i}: U+{cp:04X} ({ch})" for i, ch, cp in non_ascii[:10])
        raise RuntimeError(f"Non-ASCII characters remained in generated LaTeX: {sample}")

    # Enforce strict no-CC0 / no-human-reviewed rule inside .tex
    for banned_rx in [r"\bCC0\b", r"public domain", r"made by AI", r"no human"]:
        m = re.search(banned_rx, tex_doc, re.I)
        if m:
            raise RuntimeError(f"Forbidden PDF/TeX phrase matched /{banned_rx}/: {m.group(0)}")

    tex_path = os.path.join(TEX_DIR, "constantterm-gln-atlas.tex")
    with open(tex_path, "w", encoding="ascii", newline="\n") as fh:
        fh.write(tex_doc.replace("\r\n", "\n").replace("\r", "\n"))
    return tex_path


def compile_pdf_sequential(tex_path):
    """Compile constantterm-gln-atlas.tex with strictly 1 single pdflatex process at BELOW_NORMAL_PRIORITY_CLASS."""
    os.makedirs(TEX_BUILD_DIR, exist_ok=True)
    creationflags = 0x00004000 if sys.platform == "win32" else 0  # BELOW_NORMAL_PRIORITY_CLASS

    cmd = [
        "pdflatex",
        "-interaction=nonstopmode",
        "-halt-on-error",
        "-file-line-error",
        f"-output-directory={TEX_BUILD_DIR}",
        tex_path,
    ]
    for pass_num in (1, 2, 3):
        print(f"Running sequential pdflatex pass {pass_num}/3 (single process, BELOW_NORMAL_PRIORITY_CLASS)...", flush=True)
        proc = subprocess.run(
            cmd,
            cwd=TEX_DIR,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            encoding="utf-8",
            errors="replace",
            creationflags=creationflags,
        )
        if proc.returncode != 0:
            tail = "\n".join(proc.stdout.splitlines()[-45:])
            raise RuntimeError(f"pdflatex failed on pass {pass_num} (exit {proc.returncode}):\n{tail}")

    built_pdf = os.path.join(TEX_BUILD_DIR, "constantterm-gln-atlas.pdf")
    dest_pdf = os.path.join(REPO_ROOT, "constantterm-gln-atlas.pdf")
    shutil.copy2(built_pdf, dest_pdf)

    log_path = os.path.join(TEX_BUILD_DIR, "constantterm-gln-atlas.log")
    log_text = open(log_path, encoding="utf-8", errors="replace").read()
    missing_chars = re.findall(r"Missing character: There is no .*", log_text)
    undef_refs = re.findall(r"LaTeX Warning: (?:Reference|Citation) .* undefined.*", log_text)
    overfulls = [
        (float(m.group(1)), int(m.group(2)), m.group(0))
        for m in re.finditer(r"Overfull \\hbox \(([0-9.]+)pt too wide\) in .*? lines? (\d+)", log_text)
    ]
    over_10pt = [x for x in overfulls if x[0] > 10.0]
    print(
        f"PDF compiled: {dest_pdf} ({os.path.getsize(dest_pdf):,} bytes) | "
        f"missing_chars={len(missing_chars)} | undef_refs={len(undef_refs)} | "
        f"overfull_total={len(overfulls)} | overfull_gt_10pt={len(over_10pt)}",
        flush=True,
    )
    return dest_pdf, log_path


def main():
    ap = argparse.ArgumentParser(description="Build GitHub Pages site (docs/) and LaTeX PDF edition.")
    ap.add_argument("--web-only", action="store_true", help="Build only docs/ static website.")
    ap.add_argument("--tex-only", action="store_true", help="Build only tex/ and constantterm-gln-atlas.pdf.")
    ap.add_argument("--no-pdf", action="store_true", help="Generate .tex without running pdflatex.")
    args = ap.parse_args()

    map_entries = discover_maps()
    topics = load_topics_and_maps(map_entries)
    valid_mods = load_valid_modules()
    by_tail1, by_tail2 = build_suffix_index(valid_mods)

    if not args.tex_only:
        print("Building GitHub Pages static site in docs/ ...", flush=True)
        build_web_site(map_entries, topics, valid_mods, by_tail1, by_tail2)
        print("Built docs/ successfully.", flush=True)

    if not args.web_only:
        print("Generating pure-ASCII LaTeX source tex/constantterm-gln-atlas.tex ...", flush=True)
        tex_path = build_latex_source(map_entries, topics)
        print(f"Wrote {tex_path} ({os.path.getsize(tex_path):,} bytes).", flush=True)
        if not args.no_pdf:
            compile_pdf_sequential(tex_path)


if __name__ == "__main__":
    main()
