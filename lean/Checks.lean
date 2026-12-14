import Proof
import Explicit
import SubgroupGlobal
import GrowthGap
import GrowthUltra
import LongRoot
import QuasipolyBGT
import QuasipolyGrowth
import StepQuasipoly
import QuasiRank
import CentralRank
import LatticeObstruction
import ProgressionObstruction
import BoxRoot
import ExplicitCorollaries
import FixedApplications
import Embedding
import Torsion
import Lean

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
example : BGT.LongRoot := BGT.longRoot
example : BGT.GlobalLongRoot := BGT.globalLongRoot
example : BGT.Theorem11Quasipoly := BGT.theorem11Quasipoly
example : BGT.Corollary12Quasipoly := BGT.corollary12Quasipoly
example : BGT.Theorem11LogStep := BGT.theorem11LogStep
example : BGT.Corollary12LogStep := BGT.corollary12LogStep
example : BGT.Corollary12TorsionFree := BGT.corollary12TorsionFree
example : BGT.Corollary12ModuloTorsion := BGT.corollary12ModuloTorsion
example : BGT.Corollary12CentralRank := BGT.corollary12CentralRank
example : BGT.Corollary14Quasipoly := BGT.corollary14Quasipoly
example : BGT.Corollary14Chart := BGT.corollary14Chart
example : BGT.FactorialObstruction := BGT.factorialObstruction
example : BGT.NoPolynomialCover := BGT.noPolynomialCover
example : BGT.FactorialProgressionObstruction := BGT.factorialProgressionObstruction
example : BGT.NoPolynomialProgression := BGT.noPolynomialProgression
example : BGT.BoxRootObstruction := BGT.boxRootObstruction
example : BGT.QuadraticRootObstruction := BGT.quadraticRootObstruction
example : BGT.LogRankProgression := BGT.logRankProgression
example : BGT.LogRankSubgroup := BGT.logRankSubgroup
example : BGT.ExplicitDoubling := BGT.explicitDoubling
example : BGT.ExplicitGrowth := BGT.explicitGrowth
example : BGT.ExplicitAbsoluteGrowth := BGT.explicitAbsoluteGrowth
example : BGT.ExplicitMargulis := BGT.explicitMargulis
example : BGT.Fixed.LogRankProgression := BGT.Fixed.logRankProgression
example : BGT.Fixed.LogRankSubgroup := BGT.Fixed.logRankSubgroup
example : BGT.Fixed.ExplicitDoubling := BGT.Fixed.explicitDoubling
example : BGT.Fixed.ExplicitGrowth := BGT.Fixed.explicitGrowth
example : BGT.Fixed.ExplicitAbsoluteGrowth := BGT.Fixed.explicitAbsoluteGrowth
example : BGT.Fixed.ExplicitMargulis := BGT.Fixed.explicitMargulis
example : BGT.Theorem213 := BGT.theorem213
example : BGT.BoundedTorsion := BGT.boundedTorsion

#print axioms BGT.Theorem210
#print axioms BGT.theorem210
#print axioms BGT.Theorem11Quasipoly
#print axioms BGT.theorem11Quasipoly
#print axioms BGT.Corollary12Quasipoly
#print axioms BGT.corollary12Quasipoly
#print axioms BGT.Theorem11LogStep
#print axioms BGT.theorem11LogStep
#print axioms BGT.Corollary12LogStep
#print axioms BGT.corollary12LogStep
#print axioms BGT.Corollary12TorsionFree
#print axioms BGT.corollary12TorsionFree
#print axioms BGT.Corollary12CentralRank
#print axioms BGT.corollary12CentralRank
#print axioms BGT.LongRoot
#print axioms BGT.longRoot
#print axioms BGT.GlobalLongRoot
#print axioms BGT.globalLongRoot
#print axioms BGT.FactorialObstruction
#print axioms BGT.factorialObstruction
#print axioms BGT.NoPolynomialCover
#print axioms BGT.noPolynomialCover
#print axioms BGT.FactorialProgressionObstruction
#print axioms BGT.factorialProgressionObstruction
#print axioms BGT.NoPolynomialProgression
#print axioms BGT.noPolynomialProgression
#print axioms BGT.BoxRootObstruction
#print axioms BGT.boxRootObstruction
#print axioms BGT.QuadraticRootObstruction
#print axioms BGT.quadraticRootObstruction
#print axioms BGT.Fixed.logRankProgression
#print axioms BGT.Fixed.logRankSubgroup
#print axioms BGT.theorem213
#print axioms BGT.boundedTorsion

set_option maxHeartbeats 0 in
open Lean in
run_cmd do
  let env ← getEnv
  let mut checked := 0
  let mut seen : CollectAxioms.State := {}
  let modules := [`Action,
          `AdjointRank,
          `Boundary,
          `Bounds,
          `BoxRoot,
          `BoxRootStatement,
          `Boxes,
          `Cells,
          `Central,
          `CentralRank,
          `CentralRankStatement,
          `CentralSet,
          `CentralTorsion,
          `Chain,
          `Chart,
          `ChartCount,
          `Coeff,
          `Commutator,
          `Commutators,
          `Compression,
          `Costs,
          `Counting,
          `CubeBalance,
          `CubeFaces,
          `CubeFixed,
          `CubeParity,
          `Cutoff,
          `Defect,
          `Definitions,
          `Detection,
          `DifferenceGrowth,
          `Displacement,
          `Drop,
          `Dyadic,
          `Embedding,
          `EmbeddingStatement,
          `Enlarge,
          `Exit,
          `Expansion,
          `Explicit,
          `ExplicitCorollaries,
          `ExplicitCorollariesStatement,
          `ExplicitDoubling,
          `ExplicitStatement,
          `Fibers,
          `FiniteKernel,
          `FirstChart,
          `FixedApplications,
          `FixedRank,
          `FixedStatement,
          `FixedWindow,
          `FlagAlphabet,
          `FlagCount,
          `FlagFree,
          `FlagGenerate,
          `FlagRise,
          `FlagRoots,
          `Frozen,
          `GapAbelian,
          `GapAction,
          `GapAdapted,
          `GapAlphabet,
          `GapBrackets,
          `GapCharacter,
          `GapCommutators,
          `GapContraction,
          `GapCyclic,
          `GapHall,
          `GapIndex,
          `GapInvariant,
          `GapLattice,
          `GapLeibniz,
          `GapLength,
          `GapLift,
          `GapPacking,
          `GapReal,
          `GapScale,
          `GapSelection,
          `GapSeries,
          `GapSlow,
          `GapTorsion,
          `GateClass,
          `GateCompose,
          `GateCounts,
          `GateMove,
          `GateRank,
          `GateResolution,
          `GateWords,
          `Gauge,
          `GlobalLongRootStatement,
          `GlobalSeries,
          `GlobalStatement,
          `Growth,
          `GrowthBalls,
          `GrowthCover,
          `GrowthGap,
          `GrowthScale,
          `GrowthStatement,
          `GrowthUltra,
          `HallWitt,
          `Halving,
          `InnerCover,
          `Kernel,
          `KernelCell,
          `LatticeBox,
          `LatticeCosets,
          `LatticeFixed,
          `LatticeMotion,
          `LatticeObstruction,
          `LatticeObstructionStatement,
          `LatticeVolume,
          `LayerAction,
          `LayerAverage,
          `LayerCentral,
          `LayerChain,
          `LayerClass,
          `LayerDistortion,
          `LayerKemperman,
          `LayerLength,
          `LayerProduct,
          `LayerVolume,
          `LayerWeights,
          `Linear,
          `LogRank,
          `LogRankStatement,
          `LongRoot,
          `LongRootStatement,
          `Mixed,
          `MixedLaw,
          `MixedMetric,
          `MixedSolver,
          `Nilpotence,
          `Operator,
          `Packing,
          `PatchBall,
          `PatchBuild,
          `PatchComm,
          `PatchCoordinates,
          `PatchCyclicLayer,
          `PatchDevelop,
          `PatchExtendAction,
          `PatchFlag,
          `PatchGauge,
          `PatchLocalAction,
          `PatchMap,
          `PatchNil,
          `PatchQuotient,
          `PatchSeparated,
          `PatchStage,
          `PatchTests,
          `PatchTorsion,
          `PatchTransfer,
          `Path,
          `Plateau,
          `Polynomial,
          `PolynomialGrowth,
          `Popular,
          `PowerTests,
          `Powers,
          `Prices,
          `Probe,
          `ProfileScale,
          `ProgressionObstruction,
          `ProgressionObstructionStatement,
          `ProgressionSubgroup,
          `Project,
          `ProjectedBoundary,
          `ProjectedCompression,
          `ProjectedMeet,
          `ProjectedPool,
          `ProjectedProbe,
          `ProjectedSlab,
          `ProjectedWindow,
          `Proof,
          `QuasiRank,
          `QuasiRankStatement,
          `QuasipolyBGT,
          `QuasipolyBGTStatement,
          `QuasipolyBox,
          `QuasipolyCost,
          `QuasipolyCover,
          `QuasipolyFew,
          `QuasipolyGlobalStatement,
          `QuasipolyGrowth,
          `QuasipolyGrowthStatement,
          `QuasipolyPacking,
          `QuasipolyScale,
          `Quotient,
          `Radii,
          `RankBound,
          `RankCentral,
          `RankChart,
          `RankCutoff,
          `RankJoint,
          `RankProject,
          `RankSection,
          `RankSet,
          `RankTorsion,
          `Reduced,
          `Regular,
          `RelativeAbelian,
          `RelativeAmplification,
          `RelativeAnchor,
          `RelativeBottom,
          `RelativeCentral,
          `RelativeCompression,
          `RelativeConjugates,
          `RelativeDigits,
          `RelativeFrame,
          `RelativeGoal,
          `RelativeImage,
          `RelativeKernel,
          `RelativeLayers,
          `RelativeLift,
          `RelativeNet,
          `RelativeNormal,
          `RelativeProbe,
          `RelativePullback,
          `RelativeReduction,
          `RelativeScales,
          `RelativeSmall,
          `RelativeTrap,
          `RelativeVolume,
          `RelativeWindow,
          `Removal,
          `Rescale,
          `RootAction,
          `RootBox,
          `RootBudget,
          `RootColor,
          `RootDescent,
          `RootEnergy,
          `RootEnvelope,
          `RootExceptions,
          `RootExpansion,
          `RootExponential,
          `RootFibre,
          `RootFixed,
          `RootGood,
          `RootImages,
          `RootLetters,
          `RootMotion,
          `RootNorm,
          `RootNumbers,
          `RootPeak,
          `RootPrefix,
          `RootProducts,
          `RootProgress,
          `RootRamp,
          `RootReference,
          `RootRotation,
          `RootRoute,
          `RootRows,
          `RootSampling,
          `RootScales,
          `RootScore,
          `RootSignal,
          `RootSix,
          `RootSlice,
          `RootSpeeds,
          `RootStart,
          `RootTuples,
          `RootVariation,
          `RootWeights,
          `Runs,
          `Second,
          `SecondCover,
          `SecondIncrement,
          `SecondRoot,
          `SecondScales,
          `Slices,
          `Smooth,
          `Spectral,
          `Stable,
          `Stages,
          `Statement,
          `StepBox,
          `StepCost,
          `StepLink,
          `StepQuasipoly,
          `StepQuasipolyGlobalStatement,
          `StepQuasipolyStatement,
          `StepScale,
          `StepTrees,
          `StepWide,
          `StepWindow,
          `Subgroup,
          `SubgroupGlobal,
          `Sylvester,
          `Tails,
          `Telescope,
          `Torsion,
          `TorsionFinite,
          `TorsionRemoval,
          `TorsionStatement,
          `TotalGroup,
          `Tower,
          `Translation,
          `UltraStatement,
          `Vector,
          `Volume,
          `WalkAverage,
          `WalkBlock,
          `WalkColor,
          `WalkCovariance,
          `WalkCut,
          `WalkDetector,
          `WalkDiffuse,
          `WalkEntropy,
          `WalkEscape,
          `WalkExistence,
          `WalkHarmonic,
          `WalkLaw,
          `WalkMetric,
          `WalkMoments,
          `WalkOrbit,
          `WalkPath,
          `WalkProjection,
          `WalkRotation,
          `WalkScale,
          `WalkSeparation,
          `WalkSignal,
          `WalkSmooth,
          `WalkTranslation,
          `WalkWindow,
          `Words]
  for m in modules do
    unless env.header.moduleNames.contains m do
      throwError "Audit missing module {m}"
  let project := env.header.moduleNames.map fun m => modules.contains m
  for (n, ci) in env.constants do
    if let some idx := env.getModuleIdxFor? n then
      if project[idx.toNat]! then
        if ci.isAxiom then throwError "Project axiom {n}"
        if (ci matches .thmInfo _) || [
            `BGT.Theorem210, `BGT.Theorem11, `BGT.Corollary12, `BGT.Corollary14,
            `BGT.Theorem11Sharp, `BGT.Corollary12Sharp, `BGT.Corollary14Sharp,
            `BGT.Theorem11Ultra, `BGT.Corollary12Ultra, `BGT.Corollary14Ultra,
            `BGT.Corollary14Adaptive, `BGT.LongRoot, `BGT.GlobalLongRoot,
            `BGT.Theorem11Quasipoly, `BGT.Corollary12Quasipoly,
            `BGT.Theorem11LogStep, `BGT.Corollary12LogStep,
            `BGT.Corollary12TorsionFree, `BGT.Corollary12ModuloTorsion, `BGT.Corollary12CentralRank,
            `BGT.Corollary14Quasipoly, `BGT.Corollary14Chart, `BGT.QuasipolyGrowth,
            `BGT.FactorialObstruction, `BGT.NoPolynomialCover,
            `BGT.FactorialProgressionObstruction, `BGT.NoPolynomialProgression,
            `BGT.BoxRootObstruction, `BGT.QuadraticRootObstruction,
            `BGT.LogRankProgression, `BGT.LogRankSubgroup,
            `BGT.ExplicitDoubling, `BGT.ExplicitGrowth, `BGT.ExplicitAbsoluteGrowth, `BGT.ExplicitMargulis,
            `BGT.Fixed.LogRankProgression, `BGT.Fixed.LogRankSubgroup,
            `BGT.Fixed.ExplicitDoubling, `BGT.Fixed.ExplicitGrowth, `BGT.Fixed.ExplicitAbsoluteGrowth, `BGT.Fixed.ExplicitMargulis,
            `BGT.Theorem213, `BGT.GlobalCopy, `BGT.BoundedTorsion,
            `BGT.CosetNormal].contains n then
          checked := checked + 1
          let (_, next) := ((CollectAxioms.collect n).run env).run seen
          seen := next
          for ax in seen.axioms do
            unless [`propext, `Classical.choice, `Quot.sound].contains ax do
              throwError "{n} uses forbidden axiom {ax}"
  if checked < 4500 then throwError "Audit missed project modules ({checked})"
  logInfo m!"Checked {checked} declarations across {modules.length} project modules."
