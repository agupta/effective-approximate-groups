# Quasipolynomial structure of approximate groups

Anish Gupta

[Paper (PDF)](effective-approximate-groups.pdf) · [LaTeX](paper/main.tex) · [References](paper/refs.bib) · [Lean 4](lean/) · [Zenodo](https://doi.org/10.5281/zenodo.25110210)

This repository contains an elementary proof of a quasipolynomial [Breuillard–Green–Tao local structure theorem](https://doi.org/10.1007/s10240-012-0043-9) in $A^4$ (avoiding ultraproducts and the Gleason–Yamabe theorem), together with sharp factorial obstructions showing that polynomial bounds fail in general, and an unconditional Lean 4 formalization over pure Mathlib.

The `v2.0.0` manuscript ([effective-approximate-groups.pdf](effective-approximate-groups.pdf)) supersedes the singly exponential `v1` proof. A companion repository ([gromov-growth-gap](https://github.com/agupta/gromov-growth-gap)) develops one-radius log-squared and stretched-exponential growth gaps separately. (The earlier `v1.3.0` tag and Zenodo record preserve the nilpotent Marton formalization.)

## Results

Let $A$ be a $K$-approximate group in a symmetric $200$-local group (or a global group), and put $k = \max(2, \lceil K\rceil)$ and $u = \max(2^{32}, \lceil \log_2 k\rceil)$.

**Quasipolynomial local and global structure in $A^4$.** Every such $A$ contains in $A^4$ a nonempty coset nilprogression $P$ in $4^r$-normal form with rank and step at most $u^{11\,560\,000}$, size loss $|A| \le 2^{u^{23\,120\,000}}|P|$, and a covering $A \subseteq X \cdot P$ with $X \subseteq A$ and $|X| \le 2^{u^{23\,120\,000}}$ ([lean/QuasipolyBGTStatement.lean](lean/QuasipolyBGTStatement.lean), [lean/QuasipolyGlobalStatement.lean](lean/QuasipolyGlobalStatement.lean)). Simultaneously enforcing logarithmic nilpotency step $2^s \le 4k^7$ (i.e. $s \le 7\log_2 k + 2$) keeps the rank at most $u^{11\,560\,000}$ with size and covering loss at most $2^{u^{69\,360\,001}}$ ([lean/StepQuasipolyStatement.lean](lean/StepQuasipolyStatement.lean), [lean/StepQuasipolyGlobalStatement.lean](lean/StepQuasipolyGlobalStatement.lean)). In torsion-free global groups, every subgroup of the extracted finite-by-nilpotent group has rank $2^r \le k^7$ at quasipolynomial loss ([lean/QuasiRankStatement.lean](lean/QuasiRankStatement.lean)); in general global groups, the remaining rank obstruction is confined to finite central torsion in the quotient ([lean/CentralRankStatement.lean](lean/CentralRankStatement.lean)).

**Quasipolynomial long roots.** For every integer $N \ge 1$, putting $u_N = \max(2^{32}, \lceil\log_2 k\rceil, \lceil\log_2 N\rceil)$, there is $X \subseteq A$ with $|A| \le 2^{u_N^{3501}}|X|$ such that $B = X^{-1}X$ has $B^n$ defined and contained in $A^4$ for all $n \le N$ ([lean/LongRootStatement.lean](lean/LongRootStatement.lean), [lean/GlobalLongRootStatement.lean](lean/GlobalLongRootStatement.lean)).

**Factorial obstructions to polynomial bounds.** Polynomial coset covering and polynomial progression bounds fail in general: for every $n \ge 1$, there exists a $2^n$-approximate group requiring at least $n!$ translates of any finite-by-nilpotent subgroup regardless of kernel, rank or class ([lean/LatticeObstructionStatement.lean](lean/LatticeObstructionStatement.lean)), and a $(2^n+1)$-approximate group in which every normal-form coset nilprogression $P \subseteq A^d$ satisfies $n!|P| \le d^n|A|$ ([lean/ProgressionObstructionStatement.lean](lean/ProgressionObstructionStatement.lean)). Even in abelian groups, long roots with $K = 2^n$ and $N = 2^{m+3}$ can require at least $mn$ bits of density loss ([lean/BoxRootStatement.lean](lean/BoxRootStatement.lean)).

**Additional formalized corollaries.** The [lean/](lean/) directory also retains the qualitative Theorem 2.10 ([lean/Statement.lean](lean/Statement.lean)), the singly exponential `v1` and `Ultra` theorems ([lean/ExplicitStatement.lean](lean/ExplicitStatement.lean), [lean/UltraStatement.lean](lean/UltraStatement.lean)), direct one-scale relative growth gaps ([lean/GrowthStatement.lean](lean/GrowthStatement.lean), [lean/QuasipolyGrowthStatement.lean](lean/QuasipolyGrowthStatement.lean)), logarithmic rank and step $r, s \le 2\log_2 K$ in an explicit power $A^{m(K)}$ of fixed exponential height together with explicit BGT §11 corollaries ([lean/LogRankStatement.lean](lean/LogRankStatement.lean), [lean/FixedStatement.lean](lean/FixedStatement.lean), [lean/ExplicitCorollariesStatement.lean](lean/ExplicitCorollariesStatement.lean)), local-to-global embedding in $A^4$ ([lean/EmbeddingStatement.lean](lean/EmbeddingStatement.lean)), and bounded-torsion extraction ([lean/TorsionStatement.lean](lean/TorsionStatement.lean)).

## Lean 4 verification

The formalization targets Lean `v4.28.0` and pure Mathlib (no other Lean dependencies). All global subgroup, growth, obstruction and §11 corollary statement files ([GlobalStatement.lean](lean/GlobalStatement.lean), [QuasipolyGlobalStatement.lean](lean/QuasipolyGlobalStatement.lean), [StepQuasipolyGlobalStatement.lean](lean/StepQuasipolyGlobalStatement.lean), [QuasiRankStatement.lean](lean/QuasiRankStatement.lean), [CentralRankStatement.lean](lean/CentralRankStatement.lean), [GrowthStatement.lean](lean/GrowthStatement.lean), [QuasipolyGrowthStatement.lean](lean/QuasipolyGrowthStatement.lean), [LatticeObstructionStatement.lean](lean/LatticeObstructionStatement.lean), [BoxRootStatement.lean](lean/BoxRootStatement.lean), and [ExplicitCorollariesStatement.lean](lean/ExplicitCorollariesStatement.lean)) import only standard Mathlib modules. See [lean/README.md](lean/README.md) for a guide to the modules.

All 326 project modules and 4,751 audited declarations compile with `-DwarningAsError=true`, zero `sorry`s, and only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

```sh
cd lean
python3 scripts/cache.py
lake build
lake env lean -DwarningAsError=true Checks.lean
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

The proof strategies, the manuscript and the Lean 4 code in this repository were largely generated by large language models, under the author's problem selection, direction and verification workflow. Every theorem stated above is checked unconditionally by the Lean 4 kernel (`lean/Checks.lean`, `lean/scripts/release.sh`). Independent scrutiny of both the manuscript and the Lean statements is welcome.

## Citation

```bibtex
@misc{GuptaEffectiveApproximateGroups,
  author = {Gupta, Anish},
  title  = {Quasipolynomial structure of approximate groups},
  year   = {2026},
  doi    = {10.5281/zenodo.25110210},
  url    = {https://github.com/agupta/effective-approximate-groups}
}
```

## License

The manuscript (`paper/`, `effective-approximate-groups.pdf`) is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The Lean 4 formalization (`lean/`) and scripts are licensed under the [Apache License 2.0](lean/LICENSE).
