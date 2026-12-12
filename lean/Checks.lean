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
import Lean

example : BGT.Theorem210 := BGT.theorem210
example : BGT.Theorem11 := BGT.theorem11
example : BGT.Corollary12 := BGT.corollary12
example : BGT.Corollary14 := BGT.corollary14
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
#print axioms BGT.Local.Chart.normalC_le_pow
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
  let project := env.header.moduleNames.map fun m =>
    [`Definitions, `Statement, `Subgroup, `Translation, `Growth,
          `Action, `Kernel, `Spectral, `Sylvester, `Commutator, `Cutoff, `Operator, `Path, `Smooth, `Prices, `Detection, `Mixed, `Compression,
          `Bounds, `Displacement, `Exit, `Cells, `KernelCell, `Probe, `Runs, `Plateau, `Gauge, `Costs,
          `Second, `PowerTests, `Coeff, `Vector, `Telescope, `Defect, `Regular, `Chain,
          `Fibers, `Quotient, `Chart, `FirstChart, `Packing, `Dyadic,
          `Powers, `Central, `Removal, `Project, `Rescale, `Drop,
          `Words, `Tower, `Expansion, `Tails, `Commutators, `HallWitt, `Nilpotence,
          `Boxes, `Volume, `Proof, `ExplicitStatement, `Halving, `Counting, `Radii, `Explicit,
          `GlobalStatement, `GrowthStatement, `TotalGroup, `GlobalSeries, `SubgroupGlobal,
          `GrowthBalls, `GrowthScale, `GrowthCover, `GrowthGap].contains m
  for (n, ci) in env.constants do
    if let some idx := env.getModuleIdxFor? n then
      if project[idx.toNat]! then
        if ci.isAxiom then throwError "Project axiom {n}"
        if (ci matches .thmInfo _) || [`BGT.Theorem210, `BGT.Theorem11, `BGT.Corollary12, `BGT.Corollary14, `BGT.CosetNormal].contains n then
          checked := checked + 1
          let (_, next) := ((CollectAxioms.collect n).run env).run seen
          seen := next
          for ax in seen.axioms do
            unless [`propext, `Classical.choice, `Quot.sound].contains ax do
              throwError "{n} uses forbidden axiom {ax}"
  if checked < 1000 then throwError "Audit missed project modules"
  logInfo m!"Checked {checked} declarations including both theorems and both global corollaries."
