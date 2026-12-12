# An effective local structure theorem for approximate groups

Anish Gupta

[Paper (PDF)](effective-approximate-groups.pdf) · [LaTeX](paper/main.tex) · [References](paper/refs.bib) · [Lean 4 formalization](lean/) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25110210)

This repository contains an elementary proof of the [Breuillard–Green–Tao local structure theorem](https://doi.org/10.1007/s10240-012-0043-9) with explicit singly exponential bounds (avoiding ultraproducts and the Gleason–Yamabe theorem), together with an unconditional Lean 4 formalization covering:

- qualitative and explicit local BGT structure in $A^4$,
- a **stretched one-scale Gromov growth gap** ($|S^R| \le R^{(\log R)^{1/500}/4{,}194{,}304} \implies$ virtually nilpotent),
- **polynomial Marton (PFR) and entropic Marton** for all nilpotent groups of fixed class and bounded exponent (extending `teorth/pfr` beyond abelian groups),
- **logarithmic rank and step** ($\le 2\log_2 K$) at fixed exponential height, **abelian $O(\log^3 K)$ rank in $4A$** and relative cubic-log Bogolyubov on prime grids, and noncommutative almost-period shrinking in $D^8$,
- effective local-to-global embedding (Theorem 2.13), bounded-torsion extraction, global subgroup structure, and explicit BGT §11 corollaries.

## Main results

**Theorem 1.1 (local structure in $A^4$).** Let $A$ be a $K$-approximate group in a symmetric local group and set $k=\max(2,\lceil K\rceil)$.
Then $A^4$ contains a coset nilprogression $P$ in $C_0$-normal form with:
- **Manuscript (`v1.1.0`):** rank and step $\le k^{97\,000}$, $\log_2 C_0 \le k^{291\,011}$, $|P| \ge 2^{-k^{291\,011}}|A|$.
- **Sharpened Lean formalization (`BGT.Theorem11Ultra`):** rank and step $\le k^{154}$, $\log_2 C_0 \le k^{154}$, $|P| \ge 2^{-k^{309}}|A|$.

**Stretched one-scale growth gap (`BGT.StretchedGrowthGap`, `BGT.StretchedGrowthSmallAlphabet`).** Let $S$ be a finite symmetric generating set of a group $G$, with $1\in S$. If for a single integer radius $R \ge 16$,

$$
|S^R| \le R^{(\log R)^{1/500} / 4\,194\,304} = \exp\!\left(\tfrac{1}{4\,194\,304}(\log R)^{501/500}\right)
$$

(natural logarithm), then $G$ is virtually nilpotent. The same exponent $d = (\log R)^{1/500}/4\,194\,304$ holds for the relative bound $|S^R| \le R^d|S|$ whenever $|S| \le R^{1+16d}$. For arbitrary generating set size, `BGT.Corollary14Adaptive` gives virtual nilpotence whenever $|S^R| \le R^{\max\!\left(\frac{1}{252}\log\log R,\ \frac{\log\log R - 196}{56}\right)}|S|$ (manuscript `v1.1.0` proves $R^{10^{-8}\log\log R}|S|$).

**Nilpotent Marton / PFR and entropic Marton (`BGT.MartonNilpotent`, `BGT.EntropicMartonNilpotent`).** Let $G$ be a (possibly infinite) nilpotent group of class $\le s$ and exponent dividing $m \ge 2$, and let $A \subseteq G$ be finite nonempty with $|A^2| \le k|A|$. Then there exist a finite subgroup $H \le \langle A\rangle$ with $|H| \le |A|$ and $X \subseteq A$ with

$$
|X| \le (2k)^{256\,m^3\,52^s},\qquad A \subseteq X\cdot H.
$$

For finite nilpotent groups of class $\le s$ and exponent dividing $m$, every pair of probability distributions $p, q$ satisfies $d(p, U_H) + d(q, U_H) \le (13 + 3072\,m^3\,52^s)\, d(p, q)$ for some subgroup $H \le G$. In the opposite direction, `BGT.fourVariableObstruction` proves that a naive non-abelian four-variable entropy inequality fails unboundedly (by $n\log 3$) already in class-2 Heisenberg groups over $\mathbb{F}_3^n$.

**Logarithmic and polylogarithmic rank (`BGT.Fixed.LogRank*`, `BGT.CP.*`, `BGT.NA.NetReduction`).**
- For a global $K$-approximate group $A$, an explicit power $A^{m(K)}$ (of fixed exponential height) contains a coset nilprogression $P$ in $C$-normal form with rank and step $r, s \le 2\log_2 K$ ($2^r \le \lfloor K\rfloor^2$) and $C = 4^r \le K^4$ (and a subgroup $U$ with finite normal $I$ where $U/I$ has nilpotency class and generator count $\le 2\log_2 K$).
- For abelian $K$-approximate groups (`BGT.CP.AbelianProgression`), $4A$ itself contains a proper symmetric coset progression ($C = 1$, step $\le 1$) of rank $O(\log^3(2k))$ with explicit size and covering bounds; `BGT.CP.PrimeGrid` proves relative cubic-log Bogolyubov on large prime grids, and `BGT.NA.NetReduction` gives a finite noncommutative almost-period shrinking lemma in $D^8$.

## Lean 4 formalization

The directory [lean/](lean/) provides an unconditional Lean 4 (`v4.28.0`) formalization on top of Mathlib (and pinned [`teorth/pfr`](https://github.com/teorth/pfr) for the abelian base case of nilpotent Marton) across **249 modules and 3,950 audited declarations**, with zero `sorry`s, zero custom axioms, warnings treated as errors, and dependencies restricted exclusively to `propext`, `Classical.choice`, and `Quot.sound`.

| Statement | Statement file | Notes |
|---|---|---|
| `BGT.Theorem210` | [lean/Statement.lean](lean/Statement.lean) | Qualitative BGT Theorem 2.10 (200-fold local domain, Defs. 2.6 & 2.9) |
| `BGT.Theorem11`, `Theorem11Sharp`, `Theorem11Ultra` | [lean/ExplicitStatement.lean](lean/ExplicitStatement.lean), [lean/UltraStatement.lean](lean/UltraStatement.lean) | Explicit bounds in $A^4$ down to $r,s \le k^{154}$, $\log_2 C_0 \le k^{154}$, $\log_2(\|A\|/\|P\|) \le k^{309}$ |
| `BGT.StretchedGrowthGap`, `StretchedGrowthSmallAlphabet` | [lean/StretchedStatement.lean](lean/StretchedStatement.lean) | One-scale stretched growth gap $R^{(\log R)^{1/500}/4\,194\,304}$ (**pure Mathlib**) |
| `BGT.MartonNilpotent`, `MartonNilpotentDiff`, `MartonTwo`, `MartonThree` | [lean/MartonNilpotentStatement.lean](lean/MartonNilpotentStatement.lean), [lean/MartonStatement.lean](lean/MartonStatement.lean), [lean/MartonThreeStatement.lean](lean/MartonThreeStatement.lean) | Polynomial Marton covers in every fixed nilpotency class and bounded exponent (**pure Mathlib statements**) |
| `BGT.EntropicMartonNilpotent`, `fourVariableObstruction` | [lean/EntropicStatement.lean](lean/EntropicStatement.lean), [lean/HeisenbergFailure.lean](lean/HeisenbergFailure.lean) | Entropic Marton in fixed nilpotency class and bounded exponent + class-2 exponent-3 obstruction (**pure Mathlib statements**) |
| `BGT.Corollary12`, `Corollary12Sharp`, `Corollary12Ultra` | [lean/GlobalStatement.lean](lean/GlobalStatement.lean), [lean/UltraStatement.lean](lean/UltraStatement.lean) | Global subgroup structure + coset bound (**pure Mathlib**) |
| `BGT.Corollary14`, `Corollary14Sharp`, `Corollary14Ultra`, `Corollary14Adaptive` | [lean/GrowthStatement.lean](lean/GrowthStatement.lean), [lean/UltraStatement.lean](lean/UltraStatement.lean) | Unrestricted relative one-scale growth gap up to $\max(\frac{1}{252}\log\log R, \frac{\log\log R - 196}{56})$ (**pure Mathlib**) |
| `BGT.LogRankProgression`, `LogRankSubgroup`, `BGT.Fixed.*` | [lean/LogRankStatement.lean](lean/LogRankStatement.lean), [lean/FixedStatement.lean](lean/FixedStatement.lean) | Logarithmic rank and step $r, s \le 2\log_2 K$ and $C = 4^r \le K^4$ at fixed exponential height |
| `BGT.CP.AbelianProgression`, `AbelianDoubling`, `AbelianSlices`, `PrimeGrid`, `BGT.NA.NetReduction` | [lean/ConstPowerStatement.lean](lean/ConstPowerStatement.lean), [lean/ConstPowerTorsionStatement.lean](lean/ConstPowerTorsionStatement.lean), [lean/ConstPowerNetStatement.lean](lean/ConstPowerNetStatement.lean) | Cubic-log rank in $4A$ (abelian), torsion slices, prime-grid Bogolyubov, and fixed-power noncommutative shrinking |
| `BGT.ExplicitDoubling`, `ExplicitGrowth`, `ExplicitAbsoluteGrowth`, `ExplicitMargulis` | [lean/ExplicitCorollariesStatement.lean](lean/ExplicitCorollariesStatement.lean), [lean/FixedStatement.lean](lean/FixedStatement.lean) | Explicit BGT §11 corollaries (doubling, polynomial growth with class $\le \lfloor 30d\rfloor$, generalized Margulis — **pure Mathlib**) |
| `BGT.Theorem213`, `BGT.BoundedTorsion` | [lean/EmbeddingStatement.lean](lean/EmbeddingStatement.lean), [lean/TorsionStatement.lean](lean/TorsionStatement.lean) | Effective local-to-global embedding in $A^4$ and rank-zero bounded-torsion extraction in $A^4$ |

The global, growth, Marton, and §11 corollary statements in [lean/StretchedStatement.lean](lean/StretchedStatement.lean), [lean/MartonNilpotentStatement.lean](lean/MartonNilpotentStatement.lean), [lean/EntropicStatement.lean](lean/EntropicStatement.lean), [lean/GlobalStatement.lean](lean/GlobalStatement.lean), [lean/GrowthStatement.lean](lean/GrowthStatement.lean), [lean/ExplicitCorollariesStatement.lean](lean/ExplicitCorollariesStatement.lean), and the global parts of [lean/UltraStatement.lean](lean/UltraStatement.lean) import only standard Mathlib modules, so they can be verified directly without auditing any custom local-group definitions. Note that the 31-page PDF (`effective-approximate-groups.pdf`) currently presents the `v1.1.0` exposition; the subsequent Lean extensions are documented in [lean/README.md](lean/README.md).

To verify locally:

```sh
cd lean
python3 scripts/cache.py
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

The proof strategies, the manuscript and the accompanying Lean 4 formalization in this repository were largely generated by large language models, under the author's problem selection, direction and verification workflow. All Lean statements listed above are unconditionally verified by the Lean 4 kernel (`lean/Checks.lean`, `lean/scripts/release.sh`); the paper's Corollary 1.3 (non-abelian Freiman) and the Riemannian Ricci-curvature remarks at the end of Section 6 are paper-only deductions not formalized in this repository or checked by hand step by step. Independent scrutiny of the manuscript and the Lean statements is welcome.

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
