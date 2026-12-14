# An effective local structure theorem for approximate groups

Anish Gupta

[Paper (PDF)](effective-approximate-groups.pdf) · [LaTeX](paper/main.tex) · [References](paper/refs.bib) · [Lean 4](lean/) · [Zenodo](https://doi.org/10.5281/zenodo.25110210)

This repository contains an elementary proof of the [Breuillard–Green–Tao local structure theorem](https://doi.org/10.1007/s10240-012-0043-9) with explicit singly exponential bounds, avoiding ultraproducts and the Gleason–Yamabe theorem.

The paper ([effective-approximate-groups.pdf](effective-approximate-groups.pdf)) is a self-contained exposition of the local theorem and its one-scale growth corollary (`v1.1.0`). The [lean/](lean/) directory formalizes the paper and also collects several Lean-verified follow-ups that have not yet been folded into the PDF: sharper bounds in $A^4$, logarithmic rank and step in a larger power, a stretched one-scale growth gap, polynomial and entropic Marton bounds in nilpotent groups of bounded exponent, and constant-power cubic-log bounds in abelian groups.

## Results

**Local structure in $A^4$.** Let $A$ be a $K$-approximate group in a symmetric local group and put $k = \max(2, \lceil K\rceil)$. Then $A^4$ contains a coset nilprogression $P$ in $C_0$-normal form. The manuscript proves rank and step at most $k^{97\,000}$ with $\log_2 C_0, \log_2(|A|/|P|) \le k^{291\,011}$ ([lean/EffectiveBGT/ExplicitStatement.lean](lean/EffectiveBGT/ExplicitStatement.lean)); in Lean, `BGT.Theorem11Ultra` ([lean/EffectiveBGT/UltraStatement.lean](lean/EffectiveBGT/UltraStatement.lean)) tightens this to rank and step at most $k^{154}$, $\log_2 C_0 \le k^{154}$, and $|P| \ge 2^{-k^{309}}|A|$. The qualitative Theorem 2.10 statement is in [lean/EffectiveBGT/Statement.lean](lean/EffectiveBGT/Statement.lean), and the global subgroup corollary is in [lean/EffectiveBGT/GlobalStatement.lean](lean/EffectiveBGT/GlobalStatement.lean).

**One-scale growth gaps.** Let $S \ni 1$ be a finite symmetric generating set of a group $G$. The manuscript proves that if $|S^R| \le R^{10^{-8}\log\log R}|S|$ at a single integer radius $R \ge 16$, then $G$ is virtually nilpotent ([lean/EffectiveBGT/GrowthStatement.lean](lean/EffectiveBGT/GrowthStatement.lean)); `BGT.Corollary14Adaptive` improves the exponent to $\max\!\big(\frac{1}{252}\log\log R,\ \frac{\log\log R - 196}{56}\big)$. Bypassing approximate groups directly, `BGT.StretchedGrowthGap` ([lean/EffectiveBGT/StretchedStatement.lean](lean/EffectiveBGT/StretchedStatement.lean)) shows that for any $R \ge 16$,

$$
|S^R| \le R^{(\log R)^{1/500} / 4\,194\,304}
$$

(natural logarithm) already implies that $G$ is virtually nilpotent, with the same exponent $d = (\log R)^{1/500}/4\,194\,304$ for the relative bound $|S^R| \le R^d|S|$ whenever $|S| \le R^{1+16d}$.

**Logarithmic and polylogarithmic rank, embedding and §11 corollaries.** For a global $K$-approximate group $A$, an explicit power $A^{m(K)}$ of fixed exponential height contains a coset nilprogression in $C$-normal form with rank and step $r, s \le 2\log_2 K$ and $C = 4^r \le K^4$ ([lean/EffectiveBGT/LogRankStatement.lean](lean/EffectiveBGT/LogRankStatement.lean), [lean/EffectiveBGT/FixedStatement.lean](lean/EffectiveBGT/FixedStatement.lean)). This also yields explicit versions of the doubling criterion, polynomial growth (nilpotency class $\le \lfloor 30d\rfloor$), and the generalized Margulis lemma ([lean/EffectiveBGT/ExplicitCorollariesStatement.lean](lean/EffectiveBGT/ExplicitCorollariesStatement.lean)). Effective local-to-global embedding in $A^4$ (Theorem 2.13) and rank-zero bounded-torsion extraction are in [lean/EffectiveBGT/EmbeddingStatement.lean](lean/EffectiveBGT/EmbeddingStatement.lean) and [lean/EffectiveBGT/TorsionStatement.lean](lean/EffectiveBGT/TorsionStatement.lean). For abelian $K$-approximate groups, $4A$ contains a proper coset progression ($C = 1$, step $\le 1$) of rank $O(\log^3(2k))$ ([lean/EffectiveBGT/ConstPowerStatement.lean](lean/EffectiveBGT/ConstPowerStatement.lean)), alongside prime-grid Bogolyubov ([lean/EffectiveBGT/ConstPowerTorsionStatement.lean](lean/EffectiveBGT/ConstPowerTorsionStatement.lean)) and fixed-power noncommutative shrinking ([lean/EffectiveBGT/ConstPowerNetStatement.lean](lean/EffectiveBGT/ConstPowerNetStatement.lean)).

**Nilpotent Marton bounds.** If $G$ is a (possibly infinite) nilpotent group of class at most $s$ and exponent dividing $m \ge 2$, and $A \subseteq G$ is finite and nonempty with $|A^2| \le k|A|$, then $A \subseteq X\cdot H$ for a finite subgroup $H \le \langle A\rangle$ with $|H| \le |A|$ and $|X| \le (2k)^{256\,m^3\,52^s}$ ([lean/EffectiveBGT/MartonNilpotentStatement.lean](lean/EffectiveBGT/MartonNilpotentStatement.lean), building on [`teorth/pfr`](https://github.com/teorth/pfr) for the abelian base case). There is a matching entropic bound $d(p, U_H) + d(q, U_H) \le (13 + 3072\,m^3\,52^s)\, d(p, q)$ ([lean/EffectiveBGT/EntropicStatement.lean](lean/EffectiveBGT/EntropicStatement.lean)), as well as an explicit class-2 exponent-3 counterexample showing that a naive four-variable non-abelian entropy inequality fails unboundedly ([lean/EffectiveBGT/HeisenbergFailure.lean](lean/EffectiveBGT/HeisenbergFailure.lean)).

## Lean 4 verification

The formalization targets Lean `v4.36.0` and Mathlib (plus pinned `teorth/pfr`). The global, growth, Marton, and §11 corollary statement files ([GlobalStatement.lean](lean/EffectiveBGT/GlobalStatement.lean), [GrowthStatement.lean](lean/EffectiveBGT/GrowthStatement.lean), [StretchedStatement.lean](lean/EffectiveBGT/StretchedStatement.lean), [MartonNilpotentStatement.lean](lean/EffectiveBGT/MartonNilpotentStatement.lean), [EntropicStatement.lean](lean/EffectiveBGT/EntropicStatement.lean), [ExplicitCorollariesStatement.lean](lean/EffectiveBGT/ExplicitCorollariesStatement.lean), and the global parts of [UltraStatement.lean](lean/EffectiveBGT/UltraStatement.lean)) import only Mathlib, so their statements can be checked without reading any custom local-group definitions. See [lean/README.md](lean/README.md) for a guide to the modules.

All 249 modules and 3,950 declarations are checked with `-DwarningAsError=true`, no `sorry`s, and only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

```sh
cd lean
python3 scripts/cache.py
lake build
lake env lean -DwarningAsError=true EffectiveBGT/Checks.lean
bash scripts/release.sh
```

## Building the paper

[paper/](paper/) holds [main.tex](paper/main.tex) and [refs.bib](paper/refs.bib). The [Makefile](Makefile) uses pdfLaTeX, BibTeX, the AMS classes, TikZ and Latin Modern:

- `make` builds `paper/main.pdf`.
- `make check` builds the paper and checks the logs for warnings or box errors.
- `make snapshot` runs `make check` and updates `effective-approximate-groups.pdf`.
- `make arxiv` packages `main.tex` and `main.bbl` into `arxiv.tar.gz`.
- `make clean` removes build products.

## AI disclosure

The proof strategies, the manuscript and the Lean 4 code in this repository were largely generated by large language models, under the author's problem selection, direction and verification workflow. Every Lean statement above is checked unconditionally by the Lean 4 kernel (`lean/EffectiveBGT/Checks.lean`, `lean/scripts/release.sh`). The paper's Corollary 1.3 (non-abelian Freiman) and the Ricci-curvature remarks at the end of Section 6 are paper-only deductions not formalized in Lean or checked by hand step by step. Independent scrutiny of both the manuscript and the Lean statements is welcome.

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

The manuscript (`paper/`, `effective-approximate-groups.pdf`) is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The Lean 4 formalization (`lean/`) and scripts are licensed under the [Apache License 2.0](lean/LICENSE).
