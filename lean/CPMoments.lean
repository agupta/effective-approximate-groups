module
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Real.Archimedean
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
/-! Elementary second moments for uniform sampling with replacement. -/
noncomputable section
namespace BGT.CP
open Classical Finset
open scoped BigOperators

variable {α β : Type} [Fintype α] [Fintype β]

theorem avg_pair (f : α × β → ℝ) :
    (𝔼 x, f x) = 𝔼 a, 𝔼 b, f (a,b) := by
  rw [← expect_product',univ_product_univ]

theorem avg_prod (m : ℕ) (f : α → ℝ) :
    (𝔼 x : Fin m → α, ∏ i, f (x i)) = (𝔼 a, f a)^m := by
  rw [expect_eq_sum_div_card,← Fintype.prod_sum (κ := fun _ : Fin m => α) (fun _ => f),
    expect_eq_sum_div_card]
  simp [div_pow]

variable [Nonempty α]

theorem sample_moments (q : ℕ) (f : α → ℝ) (zero : (𝔼 a, f a) = 0) :
    (𝔼 x : Fin q → α, ∑ i, f (x i)) = 0 ∧
    (𝔼 x : Fin q → α, (∑ i, f (x i))^2) = q*(𝔼 a, f a ^ 2) := by
  induction q with
  | zero => simp
  | succ q ih =>
    let e : α × (Fin q → α) ≃ (Fin (q+1) → α) := Fin.consEquiv (fun _ : Fin (q+1) => α)
    let g (x : Fin q → α) := ∑ i, f (x i)
    have h (x : α × (Fin q → α)) : (∑ i, f (e x i)) = f x.1 + g x.2 := by
      simp [Fin.sum_univ_succ,e,g]
    have a : (𝔼 x, g x) = 0 := ih.1
    have b : (𝔼 x, g x ^ 2) = q*(𝔼 a, f a ^ 2) := ih.2
    constructor
    · rw [← Fintype.expect_equiv e (fun x => f x.1 + g x.2) _ (fun x => (h x).symm),
        avg_pair]
      simp only [expect_add_distrib,expect_const univ_nonempty,a,zero,add_zero]
    rw [← Fintype.expect_equiv e (fun x => (f x.1 + g x.2)^2) _
      (fun x => congrArg (· ^ 2) (h x).symm),avg_pair]
    simp only [add_sq,expect_add_distrib,expect_const univ_nonempty,← mul_expect,a,b,
      mul_zero,add_zero]
    push_cast
    ring

theorem sample_variance {q : ℕ} (hq : 0 < q) (f : α → ℝ) (h : ℝ)
    (avg : (𝔼 a, f a) = h) (bound : ∀ a, f a ^ 2 ≤ f a) :
    (𝔼 x : Fin q → α, ((𝔼 i, f (x i)) - h)^2) ≤ h/q := by
  let g (a : α) := f a - h
  have z : (𝔼 a, g a) = 0 := by
    simp only [g,expect_sub_distrib,expect_const univ_nonempty,avg,sub_self]
  have v : (𝔼 a, g a ^ 2) ≤ h := by
    simp only [g,sub_sq,expect_add_distrib,expect_sub_distrib,← expect_mul,← mul_expect,
      expect_const univ_nonempty,avg]
    nlinarith [(expect_le_expect (s := univ) (fun i _ => bound i)).trans_eq avg]
  have p : 0 < (q:ℝ) := by exact_mod_cast hq
  haveI : Nonempty (Fin q) := Fin.pos_iff_nonempty.mp hq
  have eq (x : Fin q → α) : ((𝔼 i, f (x i)) - h)^2 = (∑ i, g (x i))^2 / (q:ℝ)^2 := by
    rw [← div_pow]
    have e : (𝔼 i, g (x i)) = (∑ i, g (x i)) / (q:ℝ) := by simp [expect_eq_sum_div_card]
    rw [← e]
    simp [g,expect_sub_distrib]
  simp_rw [eq]
  rw [← expect_div,(sample_moments q g z).2]
  field_simp
  exact v

theorem sample_first {q : ℕ} (hq : 0 < q) (f : α → ℝ) (h : ℝ)
    (avg : (𝔼 a, f a) = h) :
    (𝔼 x : Fin q → α, 𝔼 i, f (x i)) = h := by
  haveI : Nonempty (Fin q) := Fin.pos_iff_nonempty.mp hq
  let g (a : α) := f a - h
  have z : (𝔼 a, g a) = 0 := by
    simp only [g,expect_sub_distrib,expect_const univ_nonempty,avg,sub_self]
  have e := (sample_moments q g z).1
  have d : (𝔼 x : Fin q → α, 𝔼 i, g (x i)) = 0 := by
    have eq (x : Fin q → α) : (𝔼 i, g (x i)) = (∑ i, g (x i)) / (q:ℝ) := by simp [expect_eq_sum_div_card]
    simp_rw [eq]
    rw [← expect_div,e,zero_div]
  simp only [g,expect_sub_distrib,expect_const univ_nonempty] at d
  exact sub_eq_zero.mp d

theorem sample_second {q : ℕ} (hq : 0 < q) (f : α → ℝ) (h : ℝ)
    (avg : (𝔼 a, f a) = h) (bound : ∀ a, f a ^ 2 ≤ f a) :
    (𝔼 x : Fin q → α, (𝔼 i, f (x i))^2) ≤ h^2+h/q := by
  have d := sample_variance hq f h avg bound
  simp only [sub_sq,expect_add_distrib,expect_sub_distrib,← expect_mul,← mul_expect,
    expect_const univ_nonempty,sample_first hq f h avg] at d
  linarith

end BGT.CP
