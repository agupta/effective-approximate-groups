module
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public noncomputable section
namespace BGT.NA
open Classical Finset
open scoped BigOperators Pointwise

/-- n is a dimension bound. m is the desired power, specified after
the covering parameter has been fixed. -/
def coverK (n : ℕ) := 2^(13*n)
def radiusInv (n m : ℕ) := 10000*(n+1)*(m+5)
def resolution (n : ℕ) := 100*30^n
def precision (n m : ℕ) := radiusInv n m * resolution n * 5^n * (70*n+2)
def fine (n m : ℕ) := radiusInv n m * 10^n
def price (n m I : ℕ) := (8*(10*fine n m)+1)^I

theorem coverK_pos (n : ℕ) : 0 < coverK n := by unfold coverK; positivity
theorem radius_pos (n m : ℕ) : 0 < radiusInv n m := by unfold radiusInv; positivity
theorem resolution_pos (n : ℕ) : 0 < resolution n := by unfold resolution; positivity
theorem precision_pos (n m : ℕ) : 0 < precision n m := Nat.mul_pos
  (Nat.mul_pos (Nat.mul_pos (radius_pos ..) (resolution_pos _)) (by positivity)) (by positivity)
theorem fine_pos (n m : ℕ) : 0 < fine n m := Nat.mul_pos (radius_pos ..) (by positivity)

theorem powers_bound {n : ℕ} (p : 0 < n) :
    2 * resolution n + 1 ≤ coverK n := by
  have t := one_le_pow₀ (by decide : 1 ≤ (30:ℕ)) (n := n)
  have l : 201 ≤ (201:ℕ)^n := le_self_pow₀ (by decide) p.ne'
  rw [coverK,pow_mul,resolution]
  apply le_trans _ (Nat.pow_le_pow_left (by decide : 201*30 ≤ 2^13) n)
  rw [_root_.mul_pow]
  exact le_trans (by omega : 2*(100*30^n)+1 ≤ 201*30^n) (Nat.mul_le_mul_right _ l)

structure Scale (n m : ℕ) (ε a b t : ℝ) : Prop where
  pos : 0 < a
  pb : 0 < b
  pe : 0 ≤ ε
  pt : 0 < t
  sm : ε ≤ 1/5
  le : a+a ≤ 1/10
  cube : 70*(n:ℝ)*(a+ε) ≤ 1/10
  horizon : ((m:ℝ)+5)*(a+ε) ≤ 1/10
  acc : (70*(n:ℝ)+2)*ε ≤ b/5^n
  eq : b = a/resolution n
  cmp : 3^n*(b+2*b)+ε ≤ t
  fineErr : ((10*fine n m:ℕ):ℝ)⁻¹ + ε ≤ t
  ultra : 10^n*t=a

theorem scale (n m : ℕ) {ε : ℝ} (pe : 0 ≤ ε) (le : ε ≤ 1/(precision n m:ℝ)) :
    ∃ a b t, Scale n m ε a b t := by
  let a := 1/(radiusInv n m:ℝ)
  let b := a/(resolution n:ℝ)
  let t := 1/(fine n m:ℝ)
  have x := radius_pos n m
  have y := resolution_pos n
  have z := fine_pos n m
  have pa : 0 < a := by unfold a; positivity
  have pb : 0 < b := by unfold b; positivity
  have pt : 0 < t := one_div_pos.mpr (by exact_mod_cast z)
  have acc : (70*(n:ℝ)+2)*ε ≤ b/5^n := by
    apply (mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ 70*(n:ℝ)+2)).trans
    unfold precision b a
    push_cast
    exact le_of_eq (by field_simp)
  have eb : ε ≤ b := by
    apply le_trans _ (acc.trans (div_le_self pb.le (one_le_pow₀ (by norm_num))))
    exact le_mul_of_one_le_left pe (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have ba : b ≤ a := div_le_self pa.le (by exact_mod_cast y)
  have ea := eb.trans ba
  have norm : 10000*((n:ℝ)+1)*(m+5)*a = 1 := by
    unfold a radiusInv
    push_cast
    field_simp
  have num : 10000*((n:ℝ)+1)*a ≤ 1 := by
    apply le_trans _ norm.le
    rw [mul_right_comm (10000*((n:ℝ)+1)) ((m:ℝ)+5) a]
    exact le_mul_of_one_le_right (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have den : 10000*((m:ℝ)+5)*a ≤ 1 := by
    apply le_trans _ norm.le
    rw [mul_right_comm (10000:ℝ) ((n:ℝ)+1) ((m:ℝ)+5),mul_right_comm _ ((n:ℝ)+1) a]
    exact le_mul_of_one_le_right (by positivity) (by simp)
  have ultra : 10^n*t=a := by
    unfold t a fine
    push_cast
    field_simp
  have id : 100*3^n*b=t := by
    apply mul_left_cancel₀ (by positivity : (10:ℝ)^n ≠ 0)
    rw [ultra,show 10^n*(100*3^n*b)=100*(10^n*3^n)*b by ring,← _root_.mul_pow]
    unfold b resolution
    push_cast
    rw [show (10:ℝ)*3=30 by norm_num,mul_div_cancel₀ _ (by positivity)]
  have et : 100*ε ≤ t := by
    rw [← id]
    exact mul_le_mul ((le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 100)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n := n)))) eb pe (by positivity)
  have aa : 10000*a ≤ 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨a,b,t,pa,pb,pe,pt,by linarith,by linarith,?_,?_,acc,rfl,?_,?_,ultra⟩
  · nlinarith only [num,pa,mul_le_mul_of_nonneg_left ea (Nat.cast_nonneg (α := ℝ) n)]
  · nlinarith only [den,mul_le_mul_of_nonneg_left ea (by positivity : 0 ≤ (m:ℝ)+5)]
  · linarith
  have eq : ((10*fine n m:ℕ):ℝ)⁻¹ = t/10 := by unfold t; push_cast; field_simp
  rw [eq]
  linarith

end BGT.NA
