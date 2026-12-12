# Local approximate groups in Lean 4

[Proof.lean](Proof.lean) proves `BGT.theorem210 : BGT.Theorem210` for
every real K ≥ 1 and every local approximate group in the sense of
[Definitions.lean](Definitions.lean). The proof gives a nonempty coset
nilprogression P in A⁴ with |A| ≤ C(K)|P|. The bounds on rank, step,
normal form and size are chosen before the local group and A.

## Proof guide

* [Statement.lean](Statement.lean) defines the target proposition for
  [Breuillard, Green and Tao, Theorem 2.10](https://numdam.org/item/10.1007/s10240-012-0043-9.pdf).
  The source definition of a local product quantifies over every split
  of every interval. See [Definitions.lean](Definitions.lean) for the
  product, 200-fold domain, quotient graph, word boxes and normal form.
* [Subgroup.lean](Subgroup.lean) establishes product uniqueness, shorter
  domains, subgroup cancellation, the rank-zero coset construction and
  the full conclusion for K = 1. In that case the covering set is
  forced to be the singleton identity and P = A.
* [Translation.lean](Translation.lean) proves the inverse and kernel
  reindexing identities from the local 200-fold domain.
* [Growth.lean](Growth.lean) proves the cover bound for all powers
  through 198, in particular |A⁶⁰| ≤ K⁵⁹|A|.
* [Action.lean](Action.lean) extends local left translations to permutations
  and proves invariance on mixed active indices. [Kernel.lean](Kernel.lean)
  constructs J on the actual finite 60-fold window and proves the weighted
  Hermitian and energy bounds.
* [Spectral.lean](Spectral.lean) obtains an absolute spectral gap by
  counting eigenvalues. [Sylvester.lean](Sylvester.lean) controls the
  off-diagonal block of any matrix across the cut. [Commutator.lean](Commutator.lean)
  bounds the squared Frobenius norm for permutation commutators.
* [Cutoff.lean](Cutoff.lean) and [Operator.lean](Operator.lean) combine
  these results directly from the local approximate group for weights
  in [0,1] supported on the 36-fold domain. The squared leakage estimate
  uses a single projection for all translations in the 12-fold domain.
* [Path.lean](Path.lean) defines finite-cap path distances and proves
  positivity of the capped radius, copying, support and one-sided
  edge control. [Smooth.lean](Smooth.lean) proves that Jf lies in [0,1],
  is one on A⁴ and vanishes outside A¹⁴. [Prices.lean](Prices.lean)
  defines the shift set and exact prices, with common denominator N!.
  The theorem BGT.Local.Paths.capped_leakage instantiates the spectral
  estimate for these weights directly from the local hypothesis.
* [Mixed.lean](Mixed.lean) proves invariance of the price under inversion,
  two-sided Lipschitz control, restricted kernel commutation, mixed
  differences and averaging over local power runs. For each positive
  cap, weighted_smoothing gives s² ≤ 4Hε²(w/R)². The resulting
  priced_leakage bound for the squared operator norm of (1−P)UᵥP
  is 64H⁻²⁵(w/R)² for the same projection at every v in V.
* [Compression.lean](Compression.lean) proves the second averaging
  inequality from a uniform bound on projected displacements along
  a power run and the one-step leakage.
* [Detection.lean](Detection.lean) proves the lower bound by testing
  on the indicator of A. BGT.Local.Paths.exit_obstruction shows that
  a strict saving would give an endpoint in A¹² outside A⁸ for which
  every translation extension has squared displacement at least 1/H.
  [Bounds.lean](Bounds.lean) factors the spectral projection through
  the kernel and bounds the discarded spectrum. [Displacement.lean](Displacement.lean)
  proves support and weighted displacement estimates, and adds
  displacements along walks using local permutation extensions.
* [Exit.lean](Exit.lean) proves BGT.Local.Paths.priced_displacement,
  giving q(v) ≤ H⁻³ w(v)/R simultaneously on V. Summing to the first
  exit contradicts detection. BGT.Local.Paths.radius_eq establishes
  R = N! (normalized radius one) for every positive finite cap.
* [Cells.lean](Cells.lean) bins matrix coefficients in the retained
  eigenbasis of one kernel. The bound is (2HDl+1)^(l²) for l=HD².
  [KernelCell.lean](KernelCell.lean) applies this partition to the
  left translates of J, with error at most 5/D on inputs supported
  on A³⁶. [Probe.lean](Probe.lean) recovers the restricted difference
  from an A²⁸ plateau and proves detection for restricted inputs.
  [Runs.lean](Runs.lean) checks every split of controlled words and
  proves BGT.Local.Paths.cell_runs. All ratios in the selected cell
  have j initial powers in V whenever 5j/D ≤ H⁻²⁰.
* [Plateau.lean](Plateau.lean) takes the pointwise limit superior of
  finite-cap weights. The resulting weight is one on A²⁸, supported
  on A³⁶, and changes by at most 1/j along any j-power run in V.
  [Gauge.lean](Gauge.lean) proves local symmetry and subadditivity
  of the operator displacement. [Costs.lean](Costs.lean) and
  [Second.lean](Second.lean) use the second spectral projection to
  construct a single normalized length, sharp on power runs and
  with large cells at all smaller scales.
* [PowerTests.lean](PowerTests.lean) proves BGT.Local.Paths.power_tests
  from the local approximate group. There is a large finite symmetric
  B with B²⁰⁰ defined inside A⁴. The first p = H¹²⁰ powers in B¹⁰⁰
  force membership in B. For each N ≥ 1, elements with pN powers
  in B can be conjugated by B⁴ and multiplied through N factors
  inside B, with every split verified.
* [Coeff.lean](Coeff.lean) and [Vector.lean](Vector.lean) use scalar
  coefficients of the second projection and both signs of a shift.
  [Telescope.lean](Telescope.lean) controls displacement and conjugates
  linearly by their coefficient length. [Defect.lean](Defect.lean)
  proves the mixed estimate by moving a difference across a probe.
  [Regular.lean](Regular.lean) normalizes these vectors to additive
  error at most t(x)t(y)/10⁶. [Chain.lean](Chain.lean) proves the
  product estimate, the 1000-power test, and the conjugate count
  for N factors from runs of length M ≥ 72N.
* [Fibers.lean](Fibers.lean) and [Quotient.lean](Quotient.lean)
  take the coefficient vectors as coset labels, proving the exact
  quotient graph of Definition 2.9 with W = {t ≤ 1} in the test
  ball and V = {t ≤ 20} there. [Chart.lean](Chart.lean) proves
  interval products and a 0.99 power lower bound in vector charts.
  [FirstChart.lean](FirstChart.lean) constructs such a chart on
  this quotient with d = 10t, including the commutator bound.
* [Packing.lean](Packing.lean) proves small-ball density directly
  at every positive radius and the half-scale packing bound by raising
  separated points to powers and counting disjoint translates.
  [Dyadic.lean](Dyadic.lean) iterates this estimate to give polynomial
  packing with integer exponent packingCount K.
* [Powers.lean](Powers.lean) and [Central.lean](Central.lean) control
  signed local powers of a shortest direction. [Removal.lean](Removal.lean)
  constructs the central quotient and shortest lifts.
  [Project.lean](Project.lean) projects along a coordinate detecting at
  least half the shortest length and proves the lower bound by rounding.
  [Rescale.lean](Rescale.lean) restores the same chart estimates on
  the quotient. [Drop.lean](Drop.lean) lowers the packing exponent
  by one and bounds the shortest direction at exponent zero.
* [Words.lean](Words.lean) and [Tower.lean](Tower.lean) construct
  a bounded sequence of quotient charts and fixed generator lifts,
  using the inverses of those lifts for negative exponents.
  [Expansion.lean](Expansion.lean) and [Tails.lean](Tails.lean) prove
  the ordered expansion, small-word properness and the signed
  commutator tail condition. [Commutators.lean](Commutators.lean),
  [HallWitt.lean](HallWitt.lean) and [Nilpotence.lean](Nilpotence.lean)
  verify local free cancellation and the double induction on rank and
  the first input tree, giving triviality at degree r+1.
* [Boxes.lean](Boxes.lean) chooses real sides Nᵢ = δ/mᵢ for the
  direction lengths mᵢ. It proves all word domains, properness, and
  the triangular condition with the fractional bounds C Nₖ/(NᵢNⱼ).
  The box contains the chart ball of radius δ/growth D.
* [Volume.lean](Volume.lean) injects the integer vectors of the box
  into the progression. In the other direction, it realizes every
  admissible word by an ordered vector with coordinates bounded by
  J⌊Nᵢ⌋, where J = 4D·10^(10D) + 1. This gives
  volume(N) ≤ |B| ≤ Jᴰ volume(N) in the quotient and completes
  `BGT.Local.Chart.normal_exists`.
* [Proof.lean](Proof.lean) takes D = packingCount K, δ = cutoff D D
  and a = δ/growth D. The rank and step are at most D and the
  normality constant is Jᴰ. The full preimage of B in W contains
  the inner ball of radius a/10. Small-ball density gives
  |A| ≤ densityCount(K, a) · |P|.

## Reproduce

With the pinned toolchain run

```sh
lake exe cache get Mathlib.Data.Real.Archimedean Mathlib.Data.Finset.Card Mathlib.Data.List.FinRange Mathlib.Data.Finset.Prod Mathlib.Analysis.Matrix.Spectrum Mathlib.Tactic.Linarith Mathlib.Tactic.FieldSimp Mathlib.Tactic.Positivity Mathlib.Tactic.Ring Mathlib.Tactic.GCongr Mathlib.Logic.Equiv.Fintype Mathlib.Data.Nat.Factorial.Basic
lake build
lake env lean -DwarningAsError=true Checks.lean
bash scripts/release.sh
```

[Checks.lean](Checks.lean) rejects project axioms and checks transitive
dependencies of theorems in the listed project modules. The permitted
axioms are `propext`, `Classical.choice` and `Quot.sound`.
[The release script](scripts/release.sh) separately elaborates
`releaseCertificate : BGT.Theorem210 := BGT.theorem210` and rejects
any other axiom in its proof.
