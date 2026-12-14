module -- shake: keep-all (the audit must see every project module)

import all EffectiveBGT.Definitions
import all EffectiveBGT.Statement
import all EffectiveBGT.Subgroup
import all EffectiveBGT.Translation
import all EffectiveBGT.Growth
import all EffectiveBGT.Action
import all EffectiveBGT.Kernel
import all EffectiveBGT.Spectral
import all EffectiveBGT.Sylvester
import all EffectiveBGT.Commutator
import all EffectiveBGT.Cutoff
import all EffectiveBGT.Operator
import all EffectiveBGT.Path
import all EffectiveBGT.Smooth
import all EffectiveBGT.Prices
import all EffectiveBGT.Detection
import all EffectiveBGT.Mixed
import all EffectiveBGT.Compression
import all EffectiveBGT.Bounds
import all EffectiveBGT.Displacement
import all EffectiveBGT.Exit
import all EffectiveBGT.Cells
import all EffectiveBGT.Stages
import all EffectiveBGT.KernelCell
import all EffectiveBGT.Probe
import all EffectiveBGT.Runs
import all EffectiveBGT.Plateau
import all EffectiveBGT.Gauge
import all EffectiveBGT.Costs
import all EffectiveBGT.Second
import all EffectiveBGT.PowerTests
import all EffectiveBGT.Coeff
import all EffectiveBGT.Vector
import all EffectiveBGT.Telescope
import all EffectiveBGT.Defect
import all EffectiveBGT.Regular
import all EffectiveBGT.Chain
import all EffectiveBGT.Fibers
import all EffectiveBGT.Quotient
import all EffectiveBGT.Chart
import all EffectiveBGT.FirstChart
import all EffectiveBGT.Packing
import all EffectiveBGT.Dyadic
import all EffectiveBGT.Powers
import all EffectiveBGT.Central
import all EffectiveBGT.Removal
import all EffectiveBGT.Project
import all EffectiveBGT.Rescale
import all EffectiveBGT.Drop
import all EffectiveBGT.Words
import all EffectiveBGT.Tower
import all EffectiveBGT.Expansion
import all EffectiveBGT.Tails
import all EffectiveBGT.Commutators
import all EffectiveBGT.HallWitt
import all EffectiveBGT.Nilpotence
import all EffectiveBGT.Boxes
import all EffectiveBGT.Linear
import all EffectiveBGT.Volume
import all EffectiveBGT.Proof
import all EffectiveBGT.ExplicitStatement
import all EffectiveBGT.Halving
import all EffectiveBGT.Counting
import all EffectiveBGT.Radii
import all EffectiveBGT.Explicit
import all EffectiveBGT.GlobalStatement
import all EffectiveBGT.GrowthStatement
import all EffectiveBGT.TotalGroup
import all EffectiveBGT.GlobalSeries
import all EffectiveBGT.SubgroupGlobal
import all EffectiveBGT.GrowthBalls
import all EffectiveBGT.GrowthScale
import all EffectiveBGT.GrowthCover
import all EffectiveBGT.GrowthGap
import all EffectiveBGT.Reduced
import all EffectiveBGT.UltraStatement
import all EffectiveBGT.ProfileScale
import all EffectiveBGT.GrowthUltra
import all EffectiveBGT.ExplicitCorollariesStatement
import all EffectiveBGT.Polynomial
import all EffectiveBGT.Enlarge
import all EffectiveBGT.Boundary
import all EffectiveBGT.ChartCount
import all EffectiveBGT.LogRankStatement
import all EffectiveBGT.LogRank
import all EffectiveBGT.Slices
import all EffectiveBGT.Popular
import all EffectiveBGT.DifferenceGrowth
import all EffectiveBGT.FiniteKernel
import all EffectiveBGT.ExplicitDoubling
import all EffectiveBGT.ExplicitCorollaries
import all EffectiveBGT.FixedStatement
import all EffectiveBGT.Frozen
import all EffectiveBGT.Stable
import all EffectiveBGT.FixedWindow
import all EffectiveBGT.FixedRank
import all EffectiveBGT.FixedApplications
import all EffectiveBGT.Coordinates
import all EffectiveBGT.CyclicLayer
import all EffectiveBGT.LocalAction
import all EffectiveBGT.ExtendAction
import all EffectiveBGT.Develop
import all EffectiveBGT.Flag
import all EffectiveBGT.EmbeddingStatement
import all EffectiveBGT.InnerCover
import all EffectiveBGT.Embedding
import all EffectiveBGT.TorsionStatement
import all EffectiveBGT.Torsion
import all EffectiveBGT.PolynomialGrowth
import all EffectiveBGT.CPAmplify
import all EffectiveBGT.CPCluster
import all EffectiveBGT.CPCore
import all EffectiveBGT.CPExact
import all EffectiveBGT.CPExtract
import all EffectiveBGT.CPFlat
import all EffectiveBGT.CPFourier
import all EffectiveBGT.CPModel
import all EffectiveBGT.CPMoments
import all EffectiveBGT.CPOrbit
import all EffectiveBGT.CPPadding
import all EffectiveBGT.CPParams
import all EffectiveBGT.CPPhases
import all EffectiveBGT.CPPivot
import all EffectiveBGT.CPRank
import all EffectiveBGT.CPSamplePower
import all EffectiveBGT.CPSparse
import all EffectiveBGT.CPSupport
import all EffectiveBGT.CPTransform
import all EffectiveBGT.CPVolume
import all EffectiveBGT.ConstPowerStatement
import all EffectiveBGT.ConstPower
import all EffectiveBGT.ConstPowerTorsionStatement
import all EffectiveBGT.CPSlices
import all EffectiveBGT.CPTag
import all EffectiveBGT.CPGrid
import all EffectiveBGT.ConstPowerNetStatement
import all EffectiveBGT.NAAngles
import all EffectiveBGT.NABalls
import all EffectiveBGT.NACorrect
import all EffectiveBGT.NACount
import all EffectiveBGT.NACutoff
import all EffectiveBGT.NACyclic
import all EffectiveBGT.NADistance
import all EffectiveBGT.NAExperiment
import all EffectiveBGT.NAGap
import all EffectiveBGT.NANet
import all EffectiveBGT.NAParseval
import all EffectiveBGT.NAPivot
import all EffectiveBGT.NARaw
import all EffectiveBGT.NAReduce
import all EffectiveBGT.NARound
import all EffectiveBGT.NASample
import all EffectiveBGT.NAScale
import all EffectiveBGT.NAShrink
import all EffectiveBGT.NASignal
import all EffectiveBGT.NASpectrum
import all EffectiveBGT.NAUniform
import all EffectiveBGT.GapAbelian
import all EffectiveBGT.GapAction
import all EffectiveBGT.GapAdapted
import all EffectiveBGT.GapAlphabet
import all EffectiveBGT.GapBrackets
import all EffectiveBGT.GapCharacter
import all EffectiveBGT.GapCommutators
import all EffectiveBGT.GapContraction
import all EffectiveBGT.GapCyclic
import all EffectiveBGT.GapHall
import all EffectiveBGT.GapIndex
import all EffectiveBGT.GapInvariant
import all EffectiveBGT.GapLattice
import all EffectiveBGT.GapLeibniz
import all EffectiveBGT.GapLength
import all EffectiveBGT.GapLift
import all EffectiveBGT.GapPacking
import all EffectiveBGT.GapReal
import all EffectiveBGT.GapScale
import all EffectiveBGT.GapSelection
import all EffectiveBGT.GapSeries
import all EffectiveBGT.GapSlow
import all EffectiveBGT.GapTorsion
import all EffectiveBGT.RelativeAbelian
import all EffectiveBGT.RelativeCentral
import all EffectiveBGT.RelativeDigits
import all EffectiveBGT.RelativeKernel
import all EffectiveBGT.RelativeLift
import all EffectiveBGT.RelativeVolume
import all EffectiveBGT.StretchedGrowth
import all EffectiveBGT.StretchedStatement
import all EffectiveBGT.WalkAverage
import all EffectiveBGT.WalkBlock
import all EffectiveBGT.WalkColor
import all EffectiveBGT.WalkCovariance
import all EffectiveBGT.WalkCut
import all EffectiveBGT.WalkDetector
import all EffectiveBGT.WalkDiffuse
import all EffectiveBGT.WalkEntropy
import all EffectiveBGT.WalkEscape
import all EffectiveBGT.WalkExistence
import all EffectiveBGT.WalkHarmonic
import all EffectiveBGT.WalkLaw
import all EffectiveBGT.WalkMetric
import all EffectiveBGT.WalkMoments
import all EffectiveBGT.WalkOrbit
import all EffectiveBGT.WalkPath
import all EffectiveBGT.WalkProjection
import all EffectiveBGT.WalkRotation
import all EffectiveBGT.WalkScale
import all EffectiveBGT.WalkSeparation
import all EffectiveBGT.WalkSignal
import all EffectiveBGT.WalkSmooth
import all EffectiveBGT.WalkTranslation
import all EffectiveBGT.WalkWindow
import all EffectiveBGT.Bilinear
import all EffectiveBGT.CentralModels
import all EffectiveBGT.CentralPair
import all EffectiveBGT.CyclicCompression
import all EffectiveBGT.CyclicRectangle
import all EffectiveBGT.DualCompression
import all EffectiveBGT.EntropicMarton
import all EffectiveBGT.EntropicStatement
import all EffectiveBGT.EntropyCover
import all EffectiveBGT.EntropyProduct
import all EffectiveBGT.EntropyProjection
import all EffectiveBGT.EntropySet
import all EffectiveBGT.FibreFailure
import all EffectiveBGT.FiniteLaw
import all EffectiveBGT.FiniteRuzsa
import all EffectiveBGT.HeisenbergFailure
import all EffectiveBGT.LayerRotation
import all EffectiveBGT.LiftPair
import all EffectiveBGT.LocalFinite
import all EffectiveBGT.MartonNilpotent
import all EffectiveBGT.MartonNilpotentStatement
import all EffectiveBGT.MartonStatement
import all EffectiveBGT.MartonThree
import all EffectiveBGT.MartonThreeStatement
import all EffectiveBGT.MartonTwo
import all EffectiveBGT.NilpotentCover
import all EffectiveBGT.PolyCover
import all EffectiveBGT.PolyPowers
import all EffectiveBGT.PolyPopular
import all EffectiveBGT.PowerCover
import all EffectiveBGT.Rotating
import all EffectiveBGT.Slice
import all EffectiveBGT.ThreeStep
import all EffectiveBGT.TopLayer
import all EffectiveBGT.TopSection
import all EffectiveBGT.TorsionInput
import all EffectiveBGT.TwoStep
import Lean

example : BGT.StretchedGrowthGap := BGT.stretchedGrowthGap
example : BGT.StretchedGrowthSmallAlphabet := BGT.stretchedGrowthSmallAlphabet
#print axioms BGT.StretchedGrowthGap
#print axioms BGT.StretchedGrowthSmallAlphabet
#print axioms BGT.stretchedGrowthGap
#print axioms BGT.stretchedGrowthSmallAlphabet
#print axioms BGT.Gap.Relative.detect
#print axioms BGT.Gap.Enough.of_finite_down
#print axioms BGT.Gap.ShortSeries.lift

example : BGT.EntropicMartonNilpotent := BGT.entropicMartonNilpotent
#print axioms BGT.EntropicMartonNilpotent
#print axioms BGT.entropicMartonNilpotent
#print axioms BGT.fourVariableObstruction
example : BGT.MartonNilpotent := BGT.martonNilpotent
example : BGT.MartonNilpotentDiff := BGT.martonNilpotentDiff
#print axioms BGT.MartonNilpotent
#print axioms BGT.martonNilpotent
#print axioms BGT.MartonNilpotentDiff
#print axioms BGT.martonNilpotentDiff
example : BGT.MartonThree := BGT.martonThree
example : BGT.MartonThreeDiff := BGT.martonThreeDiff
example : BGT.MartonTwo := BGT.martonTwo
example : BGT.MartonTwoDiff := BGT.martonTwoDiff

example : BGT.NA.NetReduction := BGT.NA.netReduction

#print axioms BGT.NA.netReduction
#print axioms BGT.NA.Net.experiment
#print axioms BGT.NA.Spectrum.shrink
#print axioms BGT.NA.correct
#print axioms BGT.NA.robust

example : BGT.CP.AbelianSlices := BGT.CP.abelianSlices
example : BGT.CP.PrimeGrid := BGT.CP.primeGrid

#print axioms BGT.CP.abelianSlices
#print axioms BGT.CP.primeGrid
#print axioms BGT.CP.grid_subgroup
#print axioms BGT.CP.Tag.balanced

example : BGT.CP.AbelianProgression := BGT.CP.abelianProgression
example : BGT.CP.AbelianGrowth := BGT.CP.abelianGrowth
example : BGT.CP.AbelianDoubling := BGT.CP.abelianDoubling

#print axioms BGT.CP.abelianProgression
#print axioms BGT.CP.abelianGrowth
#print axioms BGT.CP.abelianDoubling
#print axioms BGT.CP.of_spectrum
#print axioms BGT.CP.spectrum_exists
#print axioms BGT.CP.Spectrum.control
#print axioms BGT.CP.Spectrum.core_size
#print axioms BGT.CP.Flat.exact_normal

example : BGT.Fixed.LogRankProgression := BGT.Fixed.logRankProgression
example : BGT.Fixed.LogRankSubgroup := BGT.Fixed.logRankSubgroup
example : BGT.Fixed.ExplicitDoubling := BGT.Fixed.explicitDoubling
example : BGT.Fixed.ExplicitGrowth := BGT.Fixed.explicitGrowth
example : BGT.Fixed.ExplicitAbsoluteGrowth := BGT.Fixed.explicitAbsoluteGrowth
example : BGT.Fixed.ExplicitMargulis := BGT.Fixed.explicitMargulis

example : BGT.Theorem213 := BGT.theorem213

example : BGT.BoundedTorsion := BGT.boundedTorsion

example : BGT.LogRankProgression := BGT.logRankProgression
example : BGT.LogRankSubgroup := BGT.logRankSubgroup
example : BGT.ExplicitDoubling := BGT.explicitDoubling
example : BGT.ExplicitGrowth := BGT.explicitGrowth
example : BGT.ExplicitAbsoluteGrowth := BGT.explicitAbsoluteGrowth
example : BGT.ExplicitMargulis := BGT.explicitMargulis

#print axioms BGT.Fixed.LogRankProgression
#print axioms BGT.Fixed.logRankProgression
#print axioms BGT.Fixed.LogRankSubgroup
#print axioms BGT.Fixed.logRankSubgroup
#print axioms BGT.Fixed.ExplicitDoubling
#print axioms BGT.Fixed.explicitDoubling
#print axioms BGT.Fixed.ExplicitGrowth
#print axioms BGT.Fixed.explicitGrowth
#print axioms BGT.Fixed.ExplicitAbsoluteGrowth
#print axioms BGT.Fixed.explicitAbsoluteGrowth
#print axioms BGT.Fixed.ExplicitMargulis
#print axioms BGT.Fixed.explicitMargulis
#print axioms BGT.GlobalCopy
#print axioms BGT.Local.Chart.Tower.coordinate
#print axioms BGT.Local.Paths.Regular.Layer.develop
#print axioms BGT.Local.Paths.Regular.global_ball
#print axioms BGT.LogRank.Series.frozen_growth
#print axioms BGT.LogRank.Series.stable_scale
#print axioms BGT.LogRank.Series.upgrade_growth
#print axioms BGT.LogRank.Series.fixed_window
#print axioms BGT.Theorem213
#print axioms BGT.theorem213
#print axioms BGT.Local.Paths.Regular.torsion_kernel
#print axioms BGT.LogRank.Series.sort_layer
#print axioms BGT.BoundedTorsion
#print axioms BGT.boundedTorsion
#print axioms BGT.LogRankProgression
#print axioms BGT.logRankProgression
#print axioms BGT.LogRankSubgroup
#print axioms BGT.logRankSubgroup
#print axioms BGT.ExplicitDoubling
#print axioms BGT.explicitDoubling
#print axioms BGT.ExplicitGrowth
#print axioms BGT.explicitGrowth
#print axioms BGT.ExplicitAbsoluteGrowth
#print axioms BGT.explicitAbsoluteGrowth
#print axioms BGT.ExplicitMargulis
#print axioms BGT.explicitMargulis
#print axioms BGT.LogRank.Series.growth
#print axioms BGT.LogRank.Series.control
#print axioms BGT.LogRank.build_window
#print axioms BGT.Local.Chart.expand_or_stop
#print axioms BGT.LogRank.core_structure

example : BGT.Theorem210 := BGT.theorem210
example : BGT.Theorem11 := BGT.theorem11
example : BGT.Corollary12 := BGT.corollary12
example : BGT.Corollary14 := BGT.corollary14
example : BGT.Theorem11Sharp := BGT.theorem11Sharp
example : BGT.Corollary12Sharp := BGT.corollary12Sharp
example : BGT.Corollary14Sharp := BGT.corollary14Sharp
example : BGT.Theorem11Ultra := BGT.theorem11Ultra
example : BGT.Corollary12Ultra := BGT.corollary12Ultra
example : BGT.Corollary14Ultra := BGT.corollary14Ultra
example : BGT.Corollary14Adaptive := BGT.corollary14Adaptive
#print axioms BGT.Corollary14Adaptive
#print axioms BGT.corollary14Adaptive
#print axioms BGT.Theorem11Ultra
#print axioms BGT.theorem11Ultra
#print axioms BGT.Corollary12Ultra
#print axioms BGT.corollary12Ultra
#print axioms BGT.Corollary14Ultra
#print axioms BGT.corollary14Ultra
#print axioms BGT.Local.Approximate.controlled
#print axioms BGT.Local.Chart.reduced_bounds
#print axioms BGT.structure_profile
#print axioms BGT.Balls.select_scale
#print axioms BGT.Balls.profile_index
#print axioms BGT.Theorem11Sharp
#print axioms BGT.theorem11Sharp
#print axioms BGT.Corollary12Sharp
#print axioms BGT.corollary12Sharp
#print axioms BGT.covered_structure
#print axioms BGT.Corollary14Sharp
#print axioms BGT.corollary14Sharp
#print axioms BGT.Corollary12
#print axioms BGT.corollary12
#print axioms BGT.Corollary14
#print axioms BGT.corollary14
#print axioms BGT.Balls.small_growth
#print axioms BGT.Balls.coset_growth
#print axioms BGT.Balls.scales
#print axioms BGT.Balls.square_cover
#print axioms BGT.Balls.finite_at_scale
#print axioms BGT.Global.Window.structure_of_box
#print axioms BGT.Global.virtually
#print axioms BGT.Theorem210
#print axioms BGT.Theorem11
#print axioms BGT.theorem11
#print axioms BGT.theorem210
#print axioms BGT.Local.one_case
#print axioms BGT.Local.kernel_identity
#print axioms BGT.Local.sixty
#print axioms BGT.Local.leakage
#print axioms BGT.Local.operator_leakage
#print axioms BGT.Local.Paths.first_cut
#print axioms BGT.Local.Paths.capped
#print axioms BGT.Local.Paths.capped_leakage
#print axioms BGT.Local.Paths.exit_obstruction
#print axioms BGT.Local.Paths.weighted_smoothing
#print axioms BGT.Local.Paths.priced_leakage
#print axioms BGT.Local.Paths.compression_average
#print axioms BGT.Local.Paths.priced_displacement
#print axioms BGT.Local.Paths.radius_eq
#print axioms BGT.Spectral.spectral_cell
#print axioms BGT.Local.Paths.stages_exact
#print axioms BGT.Local.Paths.stages_rank
#print axioms BGT.Local.Paths.kernel_cell
#print axioms BGT.Local.Paths.plateau
#print axioms BGT.Local.Paths.cell_runs
#print axioms BGT.Local.Paths.broad_lipschitz
#print axioms BGT.Local.Paths.tests_exist
#print axioms BGT.Local.Paths.power_tests
#print axioms BGT.Local.Paths.Model.conjugate_bound
#print axioms BGT.Local.Paths.Model.vector_defect
#print axioms BGT.Local.Paths.regular_exists
#print axioms BGT.Local.Paths.Regular.product
#print axioms BGT.Local.Paths.Regular.first_test
#print axioms BGT.Local.Paths.Regular.conjugate_count
#print axioms BGT.Local.Paths.Regular.kernel_normal
#print axioms BGT.Local.Paths.Regular.quotientData
#print axioms BGT.Local.Paths.Regular.chart
#print axioms BGT.Local.Chart.product
#print axioms BGT.Local.Chart.power_lower
#print axioms BGT.Local.Paths.Regular.small_density
#print axioms BGT.Local.Paths.Regular.packing
#print axioms BGT.Local.Chart.dyadic
#print axioms BGT.Local.Chart.dyadic_clog
#print axioms BGT.Local.Paths.Regular.covered_density
#print axioms BGT.Local.Paths.packing_exponent
#print axioms BGT.Local.Chart.normal_exponent
#print axioms BGT.Local.Chart.scale_reached
#print axioms BGT.Local.Chart.total_exponent
#print axioms BGT.Local.Paths.Regular.explicit_preimage
#print axioms BGT.Local.Chart.power_add
#print axioms BGT.Local.Chart.Direction.quotient
#print axioms BGT.Local.Chart.Direction.proj_lower
#print axioms BGT.Local.Chart.Direction.nextChart
#print axioms BGT.Local.Chart.Direction.drop
#print axioms BGT.Local.Chart.Direction.base
#print axioms BGT.Local.Chart.Tower.construct
#print axioms BGT.Local.Chart.Tower.construct_linear
#print axioms BGT.Local.Chart.Tower.linear_bound
#print axioms BGT.Local.Chart.Tower.ordered_bound
#print axioms BGT.Local.Chart.normal_linear
#print axioms BGT.Local.Chart.Tower.expand
#print axioms BGT.Local.Chart.Tower.proper
#print axioms BGT.Local.Chart.Tower.bracket_tail
#print axioms BGT.Local.Chart.hall_witt
#print axioms BGT.Local.Chart.Tower.nilpotent
#print axioms BGT.Local.Chart.Tower.contains_ball
#print axioms BGT.Local.Chart.Tower.triangular
#print axioms BGT.Local.Chart.Tower.proper_box
#print axioms BGT.Local.Chart.Tower.volume_lower
#print axioms BGT.Local.Chart.Tower.volume_upper
#print axioms BGT.Local.Chart.normal_exists
#print axioms BGT.Local.Paths.Regular.preimage
#print axioms BGT.Spectral.sylvester

open Lean in
run_cmd do
  let env ← getEnv
  let mut checked := 0
  -- Every file of the library except this one must be imported (with `import all`) above.
  let files ← (System.FilePath.mk "EffectiveBGT").readDir
  let modules := files.filterMap fun f =>
    match f.fileName.dropSuffix? ".lean" with
    | some stem => if stem.toString == "Checks" then none else some (`EffectiveBGT ++ .mkSimple stem.toString)
    | none => none
  for m in modules do
    unless env.header.moduleNames.contains m do
      throwError "Audit missing module {m}"
  let project := env.header.moduleNames.map fun m => modules.contains m
  for (n, ci) in env.constants do
    if let some idx := env.getModuleIdxFor? n then
      if project[idx.toNat]! then
        if ci.isAxiom then throwError "Project axiom {n}"
        if (ci matches .thmInfo _) || [`BGT.Theorem210, `BGT.Theorem11, `BGT.Corollary12, `BGT.Corollary14,
            `BGT.Theorem11Sharp, `BGT.Corollary12Sharp, `BGT.Corollary14Sharp,
            `BGT.Theorem11Ultra, `BGT.Corollary12Ultra, `BGT.Corollary14Ultra,
            `BGT.Corollary14Adaptive, `BGT.Local.Profile, `BGT.Local.multiplier,
            `BGT.Local.param, `BGT.Local.branch, `BGT.Local.Paths.bits,
            `BGT.LogRankProgression, `BGT.LogRankSubgroup, `BGT.ExplicitDoubling, `BGT.ExplicitGrowth,
            `BGT.ExplicitAbsoluteGrowth, `BGT.ExplicitMargulis, `BGT.LogRank.Structure,
            `BGT.Fixed.LogRankProgression, `BGT.Fixed.LogRankSubgroup, `BGT.Fixed.ExplicitDoubling,
            `BGT.Fixed.ExplicitGrowth, `BGT.Fixed.ExplicitAbsoluteGrowth, `BGT.Fixed.ExplicitMargulis,
            `BGT.Theorem213, `BGT.GlobalCopy,
            `BGT.BoundedTorsion,
            `BGT.CP.Conclusion, `BGT.CP.AbelianGrowth, `BGT.CP.AbelianProgression, `BGT.CP.AbelianDoubling,
            `BGT.CP.rankBound, `BGT.CP.loss, `BGT.CP.Spectrum, `BGT.CP.Flat,
            `BGT.CP.AbelianSlices, `BGT.CP.PrimeGrid, `BGT.CP.sliceLoss, `BGT.CP.gridParam,
            `BGT.NA.NetReduction, `BGT.NA.NetAt, `BGT.NA.Steps, `BGT.NA.width, `BGT.NA.coverK,
          `BGT.NA.shrinkLoss, `BGT.NA.Spectrum,
            `BGT.StretchedGrowthGap, `BGT.StretchedGrowthSmallAlphabet, `BGT.Gap.Scale, `BGT.Gap.Series, `BGT.Gap.Virtual, `BGT.Gap.PowerRank, `BGT.Gap.Relative, `BGT.Gap.ShortSeries, `BGT.Gap.FiniteDown, `BGT.Gap.exponent, `BGT.MartonTwo, `BGT.MartonTwoDiff, `BGT.MartonThree, `BGT.MartonThreeDiff, `BGT.MartonNilpotent, `BGT.MartonNilpotentDiff, `BGT.EntropicMartonNilpotent, `BGT.Law.entropy, `BGT.Law.dist, `BGT.Law.rdiv, `BGT.Law.haar,
            `BGT.CoveredStructure, `BGT.Local.Covered, `BGT.CosetNormal].contains n then
          checked := checked + 1
          for ax in ← collectAxioms n do
            unless [`propext, `Classical.choice, `Quot.sound].contains ax do
              throwError "{n} uses forbidden axiom {ax}"
  if checked < 1850 then throwError "Audit missed project modules"
  logInfo m!"Checked {checked} declarations across {modules.size} project modules."
