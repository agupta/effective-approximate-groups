module
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public noncomputable section
/-! A cutoff supported in the third power with a prescribed
modulus along the steps E. -/
namespace BGT.NA
open Classical Finset
open scoped BigOperators Pointwise

variable {G : Type} [Group G] [DecidableEq G] {D E : Finset G}
  {m : ℕ} {x y : G}

structure Steps (D E : Finset G) (m : ℕ) : Prop where
  pos : 0 < m
  one : (1:G) ∈ E
  inv : ∀ g ∈ E, g⁻¹ ∈ E
  inc : E^m ⊆ D

structure Cutoff (D E : Finset G) (m : ℕ) where
  w : G → ℝ
  nn : ∀ x, 0 ≤ w x
  le : ∀ x, w x ≤ 1
  top : ∀ x ∈ D^2, w x = 1
  zero : ∀ x ∉ D^3, w x = 0
  lip : ∀ x y, x⁻¹*y ∈ E → |w x-w y| ≤ 1/(m:ℝ)

def ramp (D E : Finset G) (x : G) (j : ℕ) : ℝ := if x ∈ D^2*E^j then 1 else 0

theorem ramp_nn (D E : Finset G) (x : G) (j : ℕ) : 0 ≤ ramp D E x j := by
  unfold ramp; split <;> norm_num

theorem ramp_le (D E : Finset G) (x : G) (j : ℕ) : ramp D E x j ≤ 1 := by
  unfold ramp; split <;> norm_num

theorem move (D : Finset G) (h : x⁻¹*y ∈ E) (m : ℕ) :
    ∑ j ∈ range m, ramp D E x j ≤ ∑ j ∈ range m, ramp D E y j + 1 := by
  have l (j : ℕ) : ramp D E x j ≤ ramp D E y (j+1) := by
    unfold ramp
    split
    next hx =>
      rw [ite_eq_left (show y ∈ D^2*E^(j+1) by
        rw [pow_succ E,← mul_assoc]
        simpa using mul_mem_mul hx h)]
    split <;> norm_num
  have t := sum_le_sum (s := range m) (fun j _ => l j)
  have e := (sum_range_succ' (ramp D E y) m).symm.trans (sum_range_succ _ _)
  linarith only [t,e,ramp_nn D E y 0,ramp_le D E y m]

def Steps.cutoff (s : Steps D E m) : Cutoff D E m where
  w x := (∑ j ∈ range m, ramp D E x j)/m
  nn x := div_nonneg (sum_nonneg (fun _ _ => ramp_nn ..)) (by positivity)
  le x := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr s.pos)]
    exact (sum_le_sum (s := range m) (fun _ _ => ramp_le D E x _)).trans (by simp)
  top x hx := by
    have eq (j : ℕ) : ramp D E x j = 1 :=
      ite_eq_left (by simpa using mul_mem_mul hx (one_mem_pow (n := j) s.one))
    simp only [eq,sum_const,card_range,nsmul_eq_mul,mul_one]
    exact div_self (Nat.cast_pos.mpr s.pos).ne'
  zero x hx := by
    have eq (j : ℕ) (hj : j ∈ range m) : ramp D E x j = 0 := by
      apply ite_eq_right
      intro h
      apply hx
      rw [show (3:ℕ) = 2+1 by decide,pow_succ]
      exact mul_subset_mul (Finset.Subset.refl _) ((pow_subset_pow_right s.one
        (mem_range.mp hj).le).trans s.inc) h
    rw [sum_eq_zero eq,zero_div]
  lip x y h := by
    rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have g : y⁻¹*x ∈ E := by simpa using s.inv _ h
    exact abs_sub_le_iff.mpr ⟨by linarith [move D h m],by linarith [move D g m]⟩

end BGT.NA
