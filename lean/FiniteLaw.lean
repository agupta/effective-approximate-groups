module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite probability weights and Shannon entropy

All information quantities use natural logarithms. We use `Real.log 0 = 0`
only at terms with zero weight. Every use of a logarithmic comparison or
a logarithm of a quotient has an explicit positivity proof on the support.
-/

@[expose] public section
noncomputable section

namespace BGT

/-- A probability mass function on a finite type. -/
structure Law (X : Type*) [Fintype X] where
  mass : X → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

namespace Law

variable {X Y : Type*} [Fintype X] [Fintype Y]

instance : CoeFun (Law X) (fun _ => X → ℝ) := ⟨mass⟩

def avg (P : Law X) (f : X → ℝ) : ℝ := ∑ x, P x * f x

def info (P : Law X) (x : X) : ℝ := -Real.log (P x)

/-- Shannon entropy in nats. -/
def entropy (P : Law X) : ℝ := P.avg P.info

theorem avg_mono (P : Law X) {f g : X → ℝ} (h : ∀ x, 0 < P x → f x ≤ g x) :
    P.avg f ≤ P.avg g := by
  apply Finset.sum_le_sum
  intro x _
  rcases (P.nonneg x).eq_or_lt with he|hx
  · rw [← he, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (h x hx) hx.le

theorem avg_congr (P : Law X) {f g : X → ℝ} (h : ∀ x, 0 < P x → f x = g x) :
    P.avg f = P.avg g :=
  le_antisymm (P.avg_mono fun x hx => (h x hx).le) (P.avg_mono fun x hx => (h x hx).ge)

@[simp] theorem avg_const (P : Law X) (c : ℝ) : P.avg (fun _ => c) = c := by
  rw [avg, ← Finset.sum_mul, P.total, one_mul]

theorem avg_le (P : Law X) {f : X → ℝ} {a : ℝ} (h : ∀ x, 0 < P x → f x ≤ a) :
    P.avg f ≤ a := (P.avg_mono (g := fun _ => a) h).trans_eq (P.avg_const a)

theorem le_avg (P : Law X) {f : X → ℝ} {a : ℝ} (h : ∀ x, 0 < P x → a ≤ f x) :
    a ≤ P.avg f := (P.avg_const a).symm.trans_le (P.avg_mono h)

theorem avg_add (P : Law X) (f g : X → ℝ) :
    P.avg (fun x => f x + g x) = P.avg f + P.avg g := by
  simp only [avg, mul_add, Finset.sum_add_distrib]

theorem avg_sub (P : Law X) (f g : X → ℝ) :
    P.avg (fun x => f x - g x) = P.avg f - P.avg g := by
  simp only [avg, mul_sub, Finset.sum_sub_distrib]

theorem avg_mul (P : Law X) (f : X → ℝ) (c : ℝ) :
    P.avg (fun x => f x * c) = P.avg f * c := by
  simp only [avg, ← mul_assoc, Finset.sum_mul]

theorem avg_comm (P : Law X) (Q : Law Y) (f : X → Y → ℝ) :
    P.avg (fun x => Q.avg (f x)) = Q.avg (fun y => P.avg (fun x => f x y)) := by
  unfold avg
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _

/-- Gibbs' inequality with unnormalised comparison weights. -/
theorem gibbs (P : Law X) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hpos : ∀ x, 0 < P x → 0 < w x) :
    P.entropy ≤ P.avg (fun x => -Real.log (w x)) + ∑ x, w x - 1 := by
  have hh (x : X) : P x * P.info x ≤ P x * (-Real.log (w x)) + w x - P x := by
    rcases (P.nonneg x).eq_or_lt with he|hx
    · rw [← he, zero_mul, zero_mul, zero_add, sub_zero]
      exact hw x
    · have hp := hpos x hx
      have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hp hx)) hx.le
      rw [Real.log_div hp.ne' hx.ne', mul_sub (P x) (w x / P x), mul_div_cancel₀ _ hx.ne',
        mul_one] at h
      unfold info
      linarith
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hh x)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, P.total] at hs
  exact hs

theorem compare (P Q : Law X) (h : ∀ x, 0 < P x → 0 < Q x) :
    P.entropy ≤ P.avg Q.info := by
  have hh := P.gibbs Q Q.nonneg h
  rw [Q.total, add_sub_cancel_right] at hh
  exact hh

/-- Uniform law on a nonempty set. -/
def uniform (S : Set X) (hS : S.Nonempty) : Law X := by
  classical
  refine ⟨fun x => if x ∈ S then (Nat.card S : ℝ)⁻¹ else 0, fun x => ?_, ?_⟩
  · dsimp only
    split <;> positivity
  · haveI : Nonempty S := hS.to_subtype
    have hp : (Nat.card S : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.card_pos (α := S)).ne'
    simp only [← Set.mem_toFinset, Fintype.sum_ite_mem, Finset.sum_const, nsmul_eq_mul,
      Set.toFinset_card, ← Nat.card_eq_fintype_card]
    exact mul_inv_cancel₀ hp

theorem uniform_apply (S : Set X) (hS : S.Nonempty) (x : X) [Decidable (x ∈ S)] :
    uniform S hS x = if x ∈ S then (Nat.card S : ℝ)⁻¹ else 0 := by
  classical
  unfold uniform
  simp

theorem uniform_pos (S : Set X) (hS : S.Nonempty) {x : X} :
    0 < uniform S hS x ↔ x ∈ S := by
  classical
  haveI : Nonempty S := hS.to_subtype
  rw [uniform_apply]
  split
  · rename_i h
    exact iff_of_true (inv_pos.mpr (by exact_mod_cast (Nat.card_pos (α := S)))) h
  · rename_i h
    exact iff_of_false (lt_irrefl _) h

theorem uniform_info (S : Set X) (hS : S.Nonempty) {x : X} (hx : x ∈ S) :
    (uniform S hS).info x = Real.log (Nat.card S) := by
  classical
  rw [info, uniform_apply, if_pos hx, Real.log_inv, neg_neg]

theorem uniform_entropy (S : Set X) (hS : S.Nonempty) :
    (uniform S hS).entropy = Real.log (Nat.card S) := by
  unfold entropy
  rw [← (uniform S hS).avg_const (Real.log (Nat.card S))]
  exact avg_congr _ fun _ hx => uniform_info S hS ((uniform_pos S hS).mp hx)

theorem entropy_le (P : Law X) (S : Set X) (hS : S.Nonempty)
    (hs : ∀ x, 0 < P x → x ∈ S) : P.entropy ≤ Real.log (Nat.card S) :=
  (P.compare (uniform S hS) (fun x hx => (uniform_pos _ _).mpr (hs x hx))).trans
    (avg_le _ fun x hx => (uniform_info S hS (hs x hx)).le)

def prod (P : Law X) (Q : Law Y) : Law (X × Y) where
  mass x := P x.1 * Q x.2
  nonneg _ := mul_nonneg (P.nonneg _) (Q.nonneg _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, Q.total, mul_one, P.total]

theorem prod_avg (P : Law X) (Q : Law Y) (f : X × Y → ℝ) :
    (P.prod Q).avg f = P.avg (fun x => Q.avg (fun y => f (x,y))) := by
  rw [avg, Fintype.sum_prod_type]
  simp only [prod, avg, Finset.mul_sum, mul_assoc]

theorem prod_entropy (P : Law X) (Q : Law Y) :
    (P.prod Q).entropy = P.entropy + Q.entropy := by
  rw [entropy, prod_avg]
  calc
    _ = P.avg (fun x => Q.avg (fun y => P.info x + Q.info y)) := by
      apply avg_congr
      intro x hx
      apply avg_congr
      intro y hy
      change -Real.log (P x * Q y) = -Real.log (P x) + -Real.log (Q y)
      rw [Real.log_mul hx.ne' hy.ne', neg_add]
    _ = _ := by simp only [avg_add, avg_const, entropy]

end Law
end BGT
