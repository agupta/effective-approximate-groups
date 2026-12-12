# An effective local structure theorem for approximate groups

Anish Gupta

[Paper (PDF)](effective-approximate-groups.pdf) · [LaTeX](paper/main.tex) · [References](paper/refs.bib) · [Lean 4 formalization](lean/) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25110210)

This repository contains an elementary proof of the [Breuillard–Green–Tao local structure theorem](https://doi.org/10.1007/s10240-012-0043-9) with explicit singly exponential bounds, together with an unconditional Lean 4 formalization of the qualitative Breuillard–Green–Tao Theorem 2.10.

## Main results

**Theorem 1.1.** Let $A$ be a $K$-approximate group in a symmetric local group and set $k=\max(2,\lceil K\rceil)$.
Then $A^4$ contains a coset nilprogression $P$ of rank and step at most $k^{1.3\times10^6}$ in $C_0$-normal form, with

$$
\log_2 C_0 \le k^{10^7}, \qquad |P|\ge 2^{-k^{10^7}}|A|.
$$

**Corollary 1.4.** Let $S$ be a finite symmetric generating set of a group $G$, with $1\in S$.
If $|S^R|\le R^{10^{-8}\log\log R}|S|$ at one integer radius $R\ge16$, then $G$ is virtually nilpotent. Both logarithms are natural.

## Lean 4 formalization

The directory [lean/](lean/) formalizes an unconditional elementary proof of the **qualitative** Breuillard–Green–Tao Theorem 2.10 in Lean 4 (`v4.28.0`) with zero `sorry`s and only standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

- [lean/Statement.lean](lean/Statement.lean) and [lean/Definitions.lean](lean/Definitions.lean) state `BGT.Theorem210` for symmetric local groups with the 200-fold all-splits word domain, Definition 2.9 saturated quotient graph, and Definition 2.6 normal form: for every $K\ge1$, there exist uniform bounds (depending only on $K$) on rank, step, normal-form parameter, and relative size.
- [lean/Proof.lean](lean/Proof.lean) constructs `BGT.theorem210 : BGT.Theorem210` via an elementary vector-chart argument without ultraproducts or the Gleason–Yamabe theorem. It does **not** formalize the sharper explicit singly exponential bounds ($k^{1.3\times10^6}$, $2^{k^{10^7}}$) of Theorem 1.1 or the growth corollary (Corollary 1.4).
- [lean/Checks.lean](lean/Checks.lean) and [lean/scripts/release.sh](lean/scripts/release.sh) audit all project declarations and verify the axiom dependencies of `BGT.theorem210`.

To verify locally:

```sh
cd lean
lake exe cache get Mathlib.Data.Real.Archimedean Mathlib.Data.Finset.Card Mathlib.Data.List.FinRange Mathlib.Data.Finset.Prod Mathlib.Analysis.Matrix.Spectrum Mathlib.Tactic.Linarith Mathlib.Tactic.FieldSimp Mathlib.Tactic.Positivity Mathlib.Tactic.Ring Mathlib.Tactic.GCongr Mathlib.Logic.Equiv.Fintype Mathlib.Data.Nat.Factorial.Basic
lake build
lake env lean -DwarningAsError=true Checks.lean
bash scripts/release.sh
```

## Building the paper

[paper/](paper/) contains the [manuscript](paper/main.tex) and [bibliography](paper/refs.bib).
The [Makefile](Makefile) uses pdfLaTeX, BibTeX, the AMS classes, TikZ and Latin Modern.

- `make` builds `paper/main.pdf`.
- `make check` builds the paper and checks the LaTeX and BibTeX logs for warnings or box errors.
- `make snapshot` runs `make check` and updates `effective-approximate-groups.pdf`.
- `make arxiv` packages `main.tex` and `main.bbl` into `arxiv.tar.gz`.
- `make clean` removes build products.

## Citation

```bibtex
@misc{GuptaEffectiveApproximateGroups,
  author = {Gupta, Anish},
  title  = {An effective local structure theorem for approximate groups},
  year   = {2026},
  doi    = {10.5281/zenodo.25110210},
  url    = {https://github.com/agupta/effective-approximate-groups}
}
```

## License

The manuscript (`paper/`, `effective-approximate-groups.pdf`) is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The Lean 4 formalization (`lean/`) and build scripts are licensed under the [Apache License 2.0](lean/LICENSE).
