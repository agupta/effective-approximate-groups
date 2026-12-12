import Detection
import Compression
import Exit
import Runs
import PowerTests
import Chain
import FirstChart
import Dyadic
import Drop
import Nilpotence
import Volume
import Proof
import ExplicitStatement
import Halving
import Counting
import Radii
import Explicit
import GlobalStatement
import GrowthStatement
import SubgroupGlobal
import GrowthGap
import Reduced
import UltraStatement
import ProfileScale
import GrowthUltra
import ExplicitCorollaries
import FixedApplications
import Embedding
import Torsion
import ConstPower
import CPGrid
import NAReduce
import WalkLaw
import WalkEntropy
import WalkMoments
import WalkBlock
import WalkDiffuse
import WalkMetric
import WalkOrbit
import WalkCovariance
import WalkAverage
import WalkSignal
import WalkCut
import WalkProjection
import WalkSmooth
import WalkWindow
import WalkEscape
import WalkHarmonic
import WalkExistence
import WalkRotation
import WalkTranslation
import WalkPath
import WalkColor
import WalkScale
import WalkSeparation
import WalkDetector
import GapAlphabet
import GapSelection
import GapBrackets
import GapScale
import GapContraction
import GapSeries
import GapPacking
import GapCyclic
import GapAbelian
import GapSlow
import GapAdapted
import GapLattice
import GapIndex
import GapInvariant
import GapCharacter
import GapLength
import GapTorsion
import GapCommutators
import GapLeibniz
import GapHall
import GapAction
import GapLift
import GapReal
import StretchedStatement
import StretchedGrowth
import RelativeVolume
import RelativeDigits
import RelativeAbelian
import RelativeCentral
import RelativeKernel
import RelativeLift
import Bilinear
import MartonTwo
import MartonThree
import MartonNilpotent
import EntropicMarton
import HeisenbergFailure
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

set_option maxHeartbeats 0 in
open Lean in
run_cmd do
  let env ← getEnv
  let mut checked := 0
  let mut seen : CollectAxioms.State := {}
  let modules := [`Definitions, `Statement, `Subgroup, `Translation, `Growth,
          `Action, `Kernel, `Spectral, `Sylvester, `Commutator, `Cutoff, `Operator, `Path, `Smooth, `Prices, `Detection, `Mixed, `Compression,
          `Bounds, `Displacement, `Exit, `Cells, `Stages, `KernelCell, `Probe, `Runs, `Plateau, `Gauge, `Costs,
          `Second, `PowerTests, `Coeff, `Vector, `Telescope, `Defect, `Regular, `Chain,
          `Fibers, `Quotient, `Chart, `FirstChart, `Packing, `Dyadic,
          `Powers, `Central, `Removal, `Project, `Rescale, `Drop,
          `Words, `Tower, `Expansion, `Tails, `Commutators, `HallWitt, `Nilpotence,
          `Boxes, `Linear, `Volume, `Proof, `ExplicitStatement, `Halving, `Counting, `Radii, `Explicit,
          `GlobalStatement, `GrowthStatement, `TotalGroup, `GlobalSeries, `SubgroupGlobal,
          `GrowthBalls, `GrowthScale, `GrowthCover, `GrowthGap, `Reduced, `UltraStatement,
          `ProfileScale, `GrowthUltra,
          `ExplicitCorollariesStatement, `Polynomial, `Enlarge, `Boundary, `ChartCount, `LogRankStatement,
          `LogRank, `Slices, `Popular, `DifferenceGrowth, `FiniteKernel, `ExplicitDoubling, `ExplicitCorollaries,
          `FixedStatement, `Frozen, `Stable, `FixedWindow, `FixedRank, `FixedApplications,
          `Coordinates, `CyclicLayer, `LocalAction, `ExtendAction, `Develop, `Flag,
          `EmbeddingStatement, `InnerCover, `Embedding,
          `TorsionStatement, `Torsion, `PolynomialGrowth,
          `CPAmplify, `CPCluster, `CPCore, `CPExact, `CPExtract, `CPFlat,
          `CPFourier, `CPModel, `CPMoments, `CPOrbit, `CPPadding, `CPParams,
          `CPPhases, `CPPivot, `CPRank, `CPSamplePower, `CPSparse, `CPSupport,
          `CPTransform, `CPVolume, `ConstPowerStatement, `ConstPower,
          `ConstPowerTorsionStatement, `CPSlices, `CPTag, `CPGrid,
          `ConstPowerNetStatement, `NAAngles, `NABalls, `NACorrect, `NACount,
          `NACutoff, `NACyclic, `NADistance, `NAExperiment, `NAGap,
          `NANet, `NAParseval, `NAPivot, `NARaw, `NAReduce,
          `NARound, `NASample, `NAScale, `NAShrink, `NASignal,
          `NASpectrum, `NAUniform,
          `GapAbelian, `GapAction, `GapAdapted, `GapAlphabet, `GapBrackets, `GapCharacter, `GapCommutators, `GapContraction, `GapCyclic, `GapHall, `GapIndex, `GapInvariant, `GapLattice, `GapLeibniz, `GapLength, `GapLift, `GapPacking, `GapReal, `GapScale, `GapSelection, `GapSeries, `GapSlow, `GapTorsion, `RelativeAbelian, `RelativeCentral, `RelativeDigits, `RelativeKernel, `RelativeLift, `RelativeVolume, `StretchedGrowth, `StretchedStatement, `WalkAverage, `WalkBlock, `WalkColor, `WalkCovariance, `WalkCut, `WalkDetector, `WalkDiffuse, `WalkEntropy, `WalkEscape, `WalkExistence, `WalkHarmonic, `WalkLaw, `WalkMetric, `WalkMoments, `WalkOrbit, `WalkPath, `WalkProjection, `WalkRotation, `WalkScale, `WalkSeparation, `WalkSignal, `WalkSmooth, `WalkTranslation, `WalkWindow, `Bilinear, `CentralModels, `CentralPair, `CyclicCompression, `CyclicRectangle, `DualCompression, `EntropicMarton, `EntropicStatement, `EntropyCover, `EntropyProduct, `EntropyProjection, `EntropySet, `FibreFailure, `FiniteLaw, `FiniteRuzsa, `HeisenbergFailure, `LayerRotation, `LiftPair, `LocalFinite, `MartonNilpotent, `MartonNilpotentStatement, `MartonStatement, `MartonThree, `MartonThreeStatement, `MartonTwo, `NilpotentCover, `PolyCover, `PolyPowers, `PolyPopular, `PowerCover, `Rotating, `Slice, `ThreeStep, `TopLayer, `TopSection, `TorsionInput, `TwoStep]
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
          let (_, next) := ((CollectAxioms.collect n).run env).run seen
          seen := next
          for ax in seen.axioms do
            unless [`propext, `Classical.choice, `Quot.sound].contains ax do
              throwError "{n} uses forbidden axiom {ax}"
  if checked < 1850 then throwError "Audit missed project modules"
  logInfo m!"Checked {checked} declarations across {modules.length} project modules."
