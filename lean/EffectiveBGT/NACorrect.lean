module
public import EffectiveBGT.CPRank

@[expose] public noncomputable section
/-! Correct phases with a small *mean* product error to phases
with a uniform product error. No bound on the number of phase tests
is needed here. -/
namespace BGT.NA
open Classical Finset
open scoped BigOperators Pointwise

theorem tri2 {E : Type} [SeminormedAddCommGroup E] (x y z : E) :
    ‖x-z‖^2 ≤ 2*‖x-y‖^2 + 2*‖y-z‖^2 := by
  nlinarith only [sq_nonneg (‖x-y‖ - ‖y-z‖),
    pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub x y z) 2]

theorem tri3 {E : Type} [SeminormedAddCommGroup E] (x y z w : E) :
    ‖x-w‖^2 ≤ 3*‖x-y‖^2 + 3*‖y-z‖^2 + 3*‖z-w‖^2 := by
  have t := (norm_sub_le_norm_sub_add_norm_sub x z w).trans
    (add_le_add_left (norm_sub_le_norm_sub_add_norm_sub x y z) _)
  nlinarith only [sq_nonneg (‖x-y‖ - ‖y-z‖),sq_nonneg (‖x-y‖ - ‖z-w‖),
    sq_nonneg (‖y-z‖ - ‖z-w‖),pow_le_pow_left₀ (norm_nonneg _) t 2]

theorem sum_inj_le {α β : Type} {X : Finset α} {Y : Finset β} (j : α → β)
    (inj : Function.Injective j) (into : ∀ x ∈ X, j x ∈ Y)
    (f : β → ℝ) (nn : ∀ x, 0 ≤ f x) :
    ∑ x ∈ X, f (j x) ≤ ∑ y ∈ Y, f y := by
  rw [← sum_image inj.injOn]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr into) (fun _ _ _ => nn _)

variable {G : Type} [Group G] [DecidableEq G] {D U : Finset G}
  {δ : ℝ} {a z : G → ℂ} {g h : G} {j l n : ℕ}

theorem into_power (one : (1:G) ∈ D) (p : j+l ≤ n)
    (x : g ∈ D^j) (y : h ∈ D^l) : g*h ∈ D^n := by
  apply pow_subset_pow_right one p
  rw [pow_add]
  exact mul_mem_mul x y

theorem mul_mem (one : (1:G) ∈ D) (p : 1+l ≤ n) (x : g ∈ D) (y : h ∈ D^l) :
    g*h ∈ D^n := into_power one p (by simpa using x) y

def defect (a : G → ℂ) (x y : G) := ‖a (x*y) - a x * a y‖^2

def cost (D : Finset G) (a : G → ℂ) := ∑ x ∈ D^40, ∑ y ∈ D^40, defect a x y

theorem cost_nn (D : Finset G) (a : G → ℂ) : 0 ≤ cost D a :=
  sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))

def errorAt (a z : G → ℂ) (g x : G) := ‖a (x*g) - a x * z g‖^2

structure Correct (D : Finset G) (a z : G → ℂ) (δ : ℝ) : Prop where
  unit : ∀ g, ‖z g‖ = 1
  one : z 1 = 1
  error : ∀ g ∈ D^16, ∑ x ∈ D^20, errorAt a z g x ≤ 4*δ^2*D.card

theorem unit_ne {x : ℂ} (h : ‖x‖ = 1) : x ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [h]; exact one_ne_zero)

set_option maxRecDepth 8192 in
theorem correct (one : (1:G) ∈ D) (u : ∀ x, ‖a x‖ = 1)
    (bd : cost D a ≤ δ^2*(D.card:ℝ)^2) :
    ∃ z, Correct D a z δ := by
  let L (g y : G) := a (g*y)/a y
  have aux (g : G) : ∃ y ∈ D, g ∈ D^16 →
      ∑ x ∈ D^20, ‖a (x*g)-a x * L g y‖^2 ≤ 4*δ^2*D.card := by
    by_cases hg : g ∈ D^16
    · suffices ∃ y ∈ D, ∑ x ∈ D^20, ‖a (x*g)-a x * L g y‖^2 ≤ 4*δ^2*D.card by
        obtain ⟨y,hy,p⟩ := this
        exact ⟨y,hy,fun _ => p⟩
      apply exists_le_of_sum_le (f := fun y => ∑ x ∈ D^20, ‖a (x*g)-a x * L g y‖^2)
        (g := fun _ => 4*δ^2*D.card) ⟨1,one⟩
      have l : ∑ y ∈ D, ∑ x ∈ D^20, defect a (x*g) y ≤ cost D a := by
        rw [sum_comm]
        apply le_trans _ (sum_inj_le (fun x => x*g) (fun _ _ h => mul_right_cancel h)
          (X := D^20) (Y := D^40) (fun _ hx => into_power (j := 20) (l := 16) (n := 40) one (by decide) hx hg)
          (fun z => ∑ y ∈ D^40, defect a z y) (fun _ => sum_nonneg (fun _ _ => sq_nonneg _)))
        exact sum_le_sum (fun _ _ => sum_le_sum_of_subset_of_nonneg
          (CP.mem_higher one (by decide)) (fun _ _ _ => sq_nonneg _))
      have r : ∑ y ∈ D, ∑ x ∈ D^20, defect a x (g*y) ≤ cost D a := by
        rw [sum_comm]
        apply le_trans _ (sum_le_sum_of_subset_of_nonneg (pow_subset_pow_right one
          (by decide : 20 ≤ 40)) (f := fun x => ∑ y ∈ D^40, defect a x y)
          (fun _ _ _ => sum_nonneg (fun _ _ => sq_nonneg _)))
        exact sum_le_sum (fun x _ => sum_inj_le (fun y => g*y) (fun _ _ h => mul_left_cancel h)
          (fun _ hy => into_power (j := 16) (l := 1) (n := 40) one (show 16+1 ≤ 40 by decide) hg (by simpa using hy))
          (defect a x) (fun _ => sq_nonneg _))
      have p (x y : G) : ‖a (x*g)-a x * L g y‖^2 ≤
          2*defect a (x*g) y + 2*defect a x (g*y) := by
        have eq : ‖a (x*g)-a x * L g y‖ = ‖a (x*g)*a y-a x*a (g*y)‖ := by
          unfold L
          rw [← mul_one ‖_‖,← u y,← norm_mul,sub_mul,mul_assoc,div_mul_cancel₀ _ (unit_ne (u y))]
        rw [eq,defect,defect,norm_sub_rev (a (x*g*y)),mul_assoc]
        exact tri2 _ _ _
      apply (sum_le_sum (s := D) (fun y _ => sum_le_sum (s := D^20)
        (fun x _ => p x y))).trans
      simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
      linarith
    exact ⟨1,one,fun h => (hg h).elim⟩
  choose y _ e using aux
  exact ⟨fun g => L g (y g),fun g => by unfold L; rw [norm_div,u,u,div_one],
    by unfold L; rw [one_mul,div_self (unit_ne (u _))],e⟩

end BGT.NA
