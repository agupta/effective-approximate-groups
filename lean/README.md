# Quasipolynomial approximate groups in Lean 4

This directory contains a pure-Mathlib Lean 4 (`v4.28.0`) formalization of the quasipolynomial Breuillard–Green–Tao structure theorem in $A^4$ (with logarithmic step, long roots, and torsion-free / central-torsion logarithmic rank), sharp factorial obstructions to polynomial bounds, and the earlier singly exponential, logarithmic-rank, local embedding and bounded-torsion theorems.

## Statement files

- **Quasipolynomial structure in $A^4$:** [QuasipolyBGTStatement.lean](QuasipolyBGTStatement.lean) (`BGT.Theorem11Quasipoly`), [QuasipolyGlobalStatement.lean](QuasipolyGlobalStatement.lean) (`BGT.Corollary12Quasipoly`), [StepQuasipolyStatement.lean](StepQuasipolyStatement.lean) (`BGT.Theorem11LogStep`), [StepQuasipolyGlobalStatement.lean](StepQuasipolyGlobalStatement.lean) (`BGT.Corollary12LogStep`), proved in [QuasipolyBGT.lean](QuasipolyBGT.lean) and [StepQuasipoly.lean](StepQuasipoly.lean).
- **Quasipolynomial long roots:** [LongRootStatement.lean](LongRootStatement.lean) (`BGT.LongRoot`), [GlobalLongRootStatement.lean](GlobalLongRootStatement.lean) (`BGT.GlobalLongRoot`), proved in [LongRoot.lean](LongRoot.lean).
- **Logarithmic subgroup rank:** [QuasiRankStatement.lean](QuasiRankStatement.lean) (`BGT.Corollary12TorsionFree`, `BGT.Corollary12ModuloTorsion`), [CentralRankStatement.lean](CentralRankStatement.lean) (`BGT.Corollary12CentralRank`), proved in [QuasiRank.lean](QuasiRank.lean) and [CentralRank.lean](CentralRank.lean).
- **Factorial and root obstructions:** [LatticeObstructionStatement.lean](LatticeObstructionStatement.lean) (`BGT.FactorialObstruction`, `BGT.NoPolynomialCover`), [ProgressionObstructionStatement.lean](ProgressionObstructionStatement.lean) (`BGT.FactorialProgressionObstruction`, `BGT.NoPolynomialProgression`), [BoxRootStatement.lean](BoxRootStatement.lean) (`BGT.BoxRootObstruction`, `BGT.QuadraticRootObstruction`), proved in [LatticeObstruction.lean](LatticeObstruction.lean), [ProgressionObstruction.lean](ProgressionObstruction.lean), and [BoxRoot.lean](BoxRoot.lean).
- **Direct growth consequences:** [QuasipolyGrowthStatement.lean](QuasipolyGrowthStatement.lean) (`BGT.Corollary14Quasipoly`, `BGT.Corollary14Chart`), [GrowthStatement.lean](GrowthStatement.lean), and [UltraStatement.lean](UltraStatement.lean), proved in [QuasipolyGrowth.lean](QuasipolyGrowth.lean), [GrowthGap.lean](GrowthGap.lean), and [GrowthUltra.lean](GrowthUltra.lean).
- **Original local, explicit, fixed-height log-rank, embedding, torsion and §11 statements:** [Statement.lean](Statement.lean), [ExplicitStatement.lean](ExplicitStatement.lean), [GlobalStatement.lean](GlobalStatement.lean), [LogRankStatement.lean](LogRankStatement.lean), [FixedStatement.lean](FixedStatement.lean), [ExplicitCorollariesStatement.lean](ExplicitCorollariesStatement.lean), [EmbeddingStatement.lean](EmbeddingStatement.lean), and [TorsionStatement.lean](TorsionStatement.lean).

## Proof layout

- **Two-speed variational balancing and long roots** (`Cube*.lean`, `Mixed*.lean`, `Root*.lean`, `LongRoot.lean`): joint fixed-point score balancing, covariance-corrected exponential tests, compatible two-resolution sampling nets, and $B^N \subseteq A^4$ at loss $2^{u^{3501}}$.
- **Conjugate boundary compression and quasipolynomial nilprogressions** (`Second*.lean`, `Projected*.lean`, `Quasipoly*.lean`): two layers of dense differences, conjugate orbit compression into one local regular chart, packing, and normal-form progression extraction.
- **Logarithmic step and subgroup rank** (`Layer*.lean`, `Patch*.lean`, `Gate*.lean`, `Step*.lean`, `Flag*.lean`, `Rank*.lean`, `Central*.lean`, `QuasiRank.lean`, `CentralRank.lean`): weighted local Kemperman estimates, noncentral direction counting, local patch development, logarithmic step $2^s \le 4k^7$, and torsion-free / central-torsion subgroup rank.
- **Obstructions** (`Lattice*.lean`, `Progression*.lean`, `BoxRoot.lean`): signed-permutation and abelian box counterexamples ruling out polynomial coset covers, polynomial progressions at any fixed power, and sub-quadratic bit cost for long roots.
- **Baseline local chart, fixed-height logarithmic rank, embedding and torsion** (`Definitions.lean`–`Proof.lean`, `Explicit.lean`, `LogRank.lean`, `FixedRank.lean`, `Embedding.lean`, `Torsion.lean`): the original elementary local structure theorem and its corollaries.

## Verification

```sh
python3 scripts/cache.py
lake build
lake env lean -DwarningAsError=true Checks.lean
bash scripts/release.sh
```

[Checks.lean](Checks.lean) audits all 326 project modules and 4,751 declarations with `-DwarningAsError=true`, rejecting custom axioms and verifying that every theorem depends solely on `propext`, `Classical.choice` and `Quot.sound`. [scripts/release.sh](scripts/release.sh) runs the full build and separately verifies `releaseCertificate : BGT.Theorem210 := BGT.theorem210`.
