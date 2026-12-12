# An effective local structure theorem for approximate groups

Anish Gupta

[Paper (PDF)](effective-approximate-groups.pdf) · [LaTeX](paper/main.tex) · [References](paper/refs.bib) · [Lean 4 formalization](lean/) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25110210)

This repository contains an elementary proof of the [Breuillard–Green–Tao local structure theorem](https://doi.org/10.1007/s10240-012-0043-9) with explicit singly exponential bounds (avoiding ultraproducts and the Gleason–Yamabe theorem), together with an unconditional Lean 4 formalization covering the qualitative and explicit local theorems, logarithmic rank and step (`≤ 2 log₂ K`), explicit local-to-global embedding (Theorem 2.13), bounded-torsion extraction, global subgroup structure, the one-scale growth gap, and explicit Section 11 corollaries.

## Main results

**Theorem 1.1 (local structure in $A^4$).** Let $A$ be a $K$-approximate group in a symmetric local group and set $k=\max(2,\lceil K\rceil)$.
Then $A^4$ contains a coset nilprogression $P$ in $C_0$-normal form with:
- **Manuscript (`v1.1.0`):** rank and step $\le k^{97\,000}$, $\log_2 C_0 \le k^{291\,011}$, $|P| \ge 2^{-k^{291\,011}}|A|$.
- **Sharpened Lean formalization (`BGT.Theorem11Ultra`):** rank and step $\le k^{154}$, $\log_2 C_0 \le k^{154}$, $|P| \ge 2^{-k^{309}}|A|$.

**Logarithmic rank and step (`BGT.Fixed.LogRankProgression`, `BGT.Fixed.LogRankSubgroup`).** For a global $K$-approximate group $A$, an explicit power $A^{m(K)}$ (of fixed exponential height) contains a coset nilprogression $P$ in $C$-normal form with rank and step $r, s \le 2\log_2 K$ ($2^r \le \lfloor K\rfloor^2$) and $C = 4^r \le K^4$ (and a subgroup $U$ with finite normal $I$ where $U/I$ has nilpotency class and generator count $\le 2\log_2 K$).

**Corollary 1.4 (one-scale growth gap).** Let $S$ be a finite symmetric generating set of a group $G$, with $1\in S$. If for a single integer radius $R \ge 16$,

$$
|S^R| \le R^{\max\!\left(\frac{1}{252}\log\log R,\ \frac{\log\log R - 196}{56}\right)} |S|
$$

(all logarithms natural; manuscript `v1.1.0` proves $R^{10^{-8}\log\log R}|S|$, Lean proves both and the sharpened bound above), then $G$ is virtually nilpotent.

## Lean 4 formalization

The directory [lean/](lean/) provides an unconditional Lean 4 (`v4.28.0`) formalization on top of Mathlib across **109 modules and 1,983 audited declarations**, with zero `sorry`s, zero custom axioms, warnings treated as errors, and dependencies restricted exclusively to `propext`, `Classical.choice`, and `Quot.sound`.

| Statement | Statement file | Notes |
|---|---|---|
| `BGT.Theorem210` | [lean/Statement.lean](lean/Statement.lean) | Qualitative BGT Theorem 2.10 (200-fold local domain, Defs. 2.6 & 2.9) |
| `BGT.Theorem11`, `Theorem11Sharp`, `Theorem11Ultra` | [lean/ExplicitStatement.lean](lean/ExplicitStatement.lean), [lean/UltraStatement.lean](lean/UltraStatement.lean) | Explicit bounds in $A^4$ down to $r,s \le k^{154}$, $\log_2 C_0 \le k^{154}$, $\log_2(\|A\|/\|P\|) \le k^{309}$ |
| `BGT.Corollary12`, `Corollary12Sharp`, `Corollary12Ultra` | [lean/GlobalStatement.lean](lean/GlobalStatement.lean), [lean/UltraStatement.lean](lean/UltraStatement.lean) | Global subgroup structure + coset bound (**pure Mathlib, no custom definitions**) |
| `BGT.Corollary14`, `Corollary14Sharp`, `Corollary14Ultra`, `Corollary14Adaptive` | [lean/GrowthStatement.lean](lean/GrowthStatement.lean), [lean/UltraStatement.lean](lean/UltraStatement.lean) | One-scale growth gap up to $\max(\frac{1}{252}\log\log R, \frac{\log\log R - 196}{56})$ (**pure Mathlib, no custom definitions**) |
| `BGT.LogRankProgression`, `LogRankSubgroup`, `BGT.Fixed.*` | [lean/LogRankStatement.lean](lean/LogRankStatement.lean), [lean/FixedStatement.lean](lean/FixedStatement.lean) | Logarithmic rank and step $r, s \le 2\log_2 K$ and $C = 4^r \le K^4$ at fixed exponential height |
| `BGT.ExplicitDoubling`, `ExplicitGrowth`, `ExplicitAbsoluteGrowth`, `ExplicitMargulis` | [lean/ExplicitCorollariesStatement.lean](lean/ExplicitCorollariesStatement.lean), [lean/FixedStatement.lean](lean/FixedStatement.lean) | Explicit BGT §11 corollaries (doubling, polynomial growth with class $\le \lfloor 30d\rfloor$, generalized Margulis — **pure Mathlib**) |
| `BGT.Theorem213`, `BGT.BoundedTorsion` | [lean/EmbeddingStatement.lean](lean/EmbeddingStatement.lean), [lean/TorsionStatement.lean](lean/TorsionStatement.lean) | Effective local-to-global embedding in $A^4$ and rank-zero bounded-torsion extraction in $A^4$ |

The global statements in [lean/GlobalStatement.lean](lean/GlobalStatement.lean), [lean/GrowthStatement.lean](lean/GrowthStatement.lean), [lean/ExplicitCorollariesStatement.lean](lean/ExplicitCorollariesStatement.lean), and the global parts of [lean/UltraStatement.lean](lean/UltraStatement.lean) import only standard Mathlib modules, so they can be verified directly without auditing any custom local-group definitions. Note that the 31-page PDF (`effective-approximate-groups.pdf`) currently presents the `v1.1.0` exposition; the sharpened `Ultra`, `LogRank`/`Fixed`, `Theorem213`, and `BoundedTorsion` extensions are documented in [lean/README.md](lean/README.md).

To verify locally:

```sh
cd lean
lake exe cache get Mathlib.Algebra.Group.Defs Mathlib.Algebra.Group.Pointwise.Finset.Basic Mathlib.Analysis.Complex.ExponentialBounds Mathlib.Analysis.Matrix.Spectrum Mathlib.Analysis.SpecialFunctions.Log.Basic Mathlib.Analysis.SpecialFunctions.Pow.Real Mathlib.Combinatorics.Additive.Energy Mathlib.Combinatorics.Additive.PluenneckeRuzsa Mathlib.Combinatorics.Additive.RuzsaCovering Mathlib.Data.Finset.Card Mathlib.Data.Finset.Prod Mathlib.Data.List.FinRange Mathlib.Data.Nat.Factorial.Basic Mathlib.Data.Real.Archimedean Mathlib.Data.Real.Sqrt Mathlib.Data.Real.StarOrdered Mathlib.GroupTheory.GroupAction.ConjAct Mathlib.GroupTheory.Index Mathlib.GroupTheory.IndexNormal Mathlib.GroupTheory.Nilpotent Mathlib.GroupTheory.SemidirectProduct Mathlib.Logic.Equiv.Fintype Mathlib.Tactic.FieldSimp Mathlib.Tactic.GCongr Mathlib.Tactic.Group Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.Ring Mathlib.Topology.MetricSpace.Isometry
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

## AI disclosure

The proof strategy, the manuscript and the accompanying Lean 4 formalization in this repository were largely generated by large language models, under the author's problem selection, direction and verification workflow. All Lean statements listed above are unconditionally verified by the Lean 4 kernel (`lean/Checks.lean`, `lean/scripts/release.sh`); the paper's Corollary 1.3 (non-abelian Freiman) and the Riemannian Ricci-curvature remarks at the end of Section 6 are paper-only deductions not formalized in this repository or checked by hand step by step. Independent scrutiny of the manuscript and the Lean statements is welcome.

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
