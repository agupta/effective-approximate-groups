module

public import EntropyProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An obstruction to the four-variable right-quotient substitution

For independent uniform inputs on `H,H,{1},{t}` the two input distances
vanish. The proposed first output distance is the logarithm of the index of
`H ∩ tHt⁻¹` in `H`. Already this one term can exceed the sum of both inputs.
-/

@[expose] public section
noncomputable section

namespace BGT.Law
variable {G : Type*} [Group G] [Fintype G]

def point (x : G) : Law G := uniform {x} (Set.singleton_nonempty _)

omit [Group G] in
theorem point_entropy (x : G) : (point x).entropy = 0 := by
  rw [point, uniform_entropy, Nat.card_coe_set_eq, Set.ncard_singleton, Nat.cast_one, Real.log_one]

omit [Group G] in
theorem point_avg (x : G) (f : G → ℝ) : (point x).avg f = f x := by
  apply Eq.trans _ ((point x).avg_const (f x))
  apply avg_congr
  intro u h
  have hu : u ∈ ({x} : Set G) := (uniform_pos {x} _).mp h
  exact congrArg f (Set.mem_singleton_iff.mp hu)

theorem rdiv_point_avg (P : Law G) (t : G) (f : G → ℝ) :
    (P.rdiv (point t)).avg f = P.avg (fun x => f (x/t)) := by
  rw [rdiv_avg]
  exact avg_congr _ fun _ _ => point_avg _ _

theorem rdiv_point (P : Law G) (t z : G) : P.rdiv (point t) z = P (z*t) := by
  calc
    _ = (point t).avg (fun y => P (z*y)) :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ = _ := point_avg _ _

theorem rdiv_point_entropy (P : Law G) (t : G) : (P.rdiv (point t)).entropy = P.entropy := by
  rw [entropy, rdiv_point_avg]
  apply avg_congr
  intro x _
  rw [info, info, rdiv_point, div_mul_cancel]

theorem dist_point (x y : G) : (point x).dist (point y) = 0 := by
  simp [dist, rdiv_point_entropy, point_entropy]

def overlap (H : Subgroup G) (t : G) : Set G := {u | u ∈ H ∧ t⁻¹ * u * t ∈ H}

omit [Fintype G] in
theorem overlap_nonempty (H : Subgroup G) (t : G) : (overlap H t).Nonempty :=
  ⟨1, H.one_mem, by simp⟩

theorem double_mass (H : Subgroup G) (t x : G) (hx : x ∈ H) :
    ((haar H).rdiv (point t)).rdiv (haar H) (x/t) =
      (Nat.card (overlap H t) : ℝ) * ((Nat.card H : ℝ)⁻¹)^2 := by
  classical
  have hw (u : G) : (haar H).rdiv (point t) (x/t*u) * haar H u =
      if u ∈ overlap H t then ((Nat.card H : ℝ)⁻¹)^2 else 0 := by
    rw [rdiv_point, div_eq_mul_inv, mul_assoc x, mul_assoc x, haar_mul_left H hx]
    unfold haar
    rw [uniform_apply, uniform_apply]
    by_cases hu : u ∈ H
    · by_cases hv : t⁻¹ * u * t ∈ H
      · simp [overlap, hu, hv, sq]
      · simp [overlap, hu, hv]
    · simp [overlap, hu]
  rw [rdiv_apply]
  simp only [hw, ← Set.mem_toFinset, Fintype.sum_ite_mem, Finset.sum_const,
    nsmul_eq_mul, Set.toFinset_card, ← Nat.card_eq_fintype_card]

/-- Exact defect of the putative first output term on a nonnormal subgroup. -/
theorem dist_double (H : Subgroup G) (t : G) :
    (haar H).dist ((haar H).rdiv (point t)) =
      Real.log (Nat.card H) - Real.log (Nat.card (overlap H t)) := by
  let R := (haar H).rdiv (point t)
  have he : (R.rdiv (haar H)).entropy =
      2 * Real.log (Nat.card H) - Real.log (Nat.card (overlap H t)) := by
    rw [rdiv_haar_entropy]
    unfold R
    rw [rdiv_point_avg]
    apply Eq.trans _ ((haar H).avg_const _)
    apply avg_congr
    intro x hx
    have hu : (Nat.card H : ℝ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := H)).ne'
    haveI : Nonempty (overlap H t) := (overlap_nonempty H t).to_subtype
    have hv : (Nat.card (overlap H t) : ℝ) ≠ 0 :=
      by exact_mod_cast (Nat.card_pos (α := overlap H t)).ne'
    rw [info, double_mass H t x ((haar_pos _).mp hx), Real.log_mul hv (pow_ne_zero _ (inv_ne_zero hu)),
      Real.log_pow, Real.log_inv]
    push_cast
    ring
  rw [dist_comm, dist, he, rdiv_point_entropy, haar_entropy]
  ring

theorem dist_haar_self (H : Subgroup G) : (haar H).dist (haar H) = 0 := by
  have he : (haar H).rdiv (point 1) = haar H := by
    apply ext
    intro x
    rw [rdiv_point, mul_one]
  have ho : overlap H 1 = (H : Set G) := by ext; simp [overlap]
  have hh := dist_double H 1
  rw [he, ho] at hh
  exact hh.trans (sub_self _)

/-- The first output distance alone exceeds the two inputs. -/
theorem four_defect (H : Subgroup G) (t : G) :
    ((haar H).rdiv (point 1)).dist ((haar H).rdiv (point t)) -
      ((haar H).dist (haar H) + (point 1).dist (point t)) =
        Real.log (Nat.card H) - Real.log (Nat.card (overlap H t)) := by
  have he : (haar H).rdiv (point 1) = haar H := by
    apply ext
    intro x
    rw [rdiv_point, mul_one]
  rw [he, dist_haar_self, dist_point, zero_add, sub_zero, dist_double]

/-- A necessary group-theoretic condition for the proposed universal inequality. -/
theorem normal_of_four
    (h : ∀ A B C D : Law G, (A.rdiv C).dist (B.rdiv D) ≤ A.dist B + C.dist D)
    (H : Subgroup G) : H.Normal := by
  constructor
  intro u hu t
  by_contra ht
  have hsub : overlap H t⁻¹ ⊂ (H : Set G) := by
    refine (Set.ssubset_iff_of_subset (fun _ hx => hx.1)).mpr ⟨u, hu, ?_⟩
    exact fun hx => ht (by simpa using hx.2)
  have hlt : Nat.card (overlap H t⁻¹) < Nat.card H := by
    simpa only [Nat.card_coe_set_eq] using Set.ncard_lt_ncard hsub
  haveI : Nonempty (overlap H t⁻¹) := (overlap_nonempty _ _).to_subtype
  have hl := Real.log_lt_log
    (by exact_mod_cast (Nat.card_pos (α := overlap H t⁻¹)) :
      0 < (Nat.card (overlap H t⁻¹) : ℝ)) (by exact_mod_cast hlt : _ < (Nat.card H : ℝ))
  linarith only [hl, four_defect H t⁻¹, h (haar H) (haar H) (point 1) (point t⁻¹)]

end BGT.Law
