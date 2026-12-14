module
public import EffectiveBGT.NACorrect

@[expose] public noncomputable section
namespace BGT.NA
open Classical Finset
open scoped BigOperators Pointwise

variable {G : Type} [Group G] [DecidableEq G] {D U : Finset G}
  {δ : ℝ} {a z : G → ℂ} {g h : G}

def test (D : Finset G) (a : G → ℂ) (g h : G) :=
  𝔼 x ∈ D, ‖a (x*g)-a (x*h)‖^2

omit [DecidableEq G] in
theorem test_nn (D : Finset G) (a : G → ℂ) (g h : G) : 0 ≤ test D a g h :=
  expect_nonneg (fun _ _ => sq_nonneg _)

namespace Correct
variable (c : Correct D a z δ)
include c

theorem bound (one : (1:G) ∈ D) (hg : g ∈ D^16) (hh : h ∈ D^16) :
    (𝔼 x ∈ D, errorAt a z h (x*g)) ≤ 4*δ^2 := by
  rw [expect_eq_sum_div_card,div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr ⟨_,one⟩))]
  apply le_trans _ (c.error h hh)
  exact sum_inj_le (fun x => x*g) (fun _ _ h => mul_right_cancel h)
    (fun _ hx => mul_mem one (by decide) hx hg) _ (fun _ => sq_nonneg _)

theorem basic (one : (1:G) ∈ D) (hg : g ∈ D^16) :
    (𝔼 x ∈ D, errorAt a z g x) ≤ 4*δ^2 := by
  simpa only [mul_one] using c.bound one (one_mem_pow one) hg

theorem mult (one : (1:G) ∈ D) (u : ∀ x, ‖a x‖ = 1) (p : 0 ≤ δ)
    (hg : g ∈ D^16) (hh : h ∈ D^16) (ht : g*h ∈ D^16) :
    ‖z (g*h)-z g*z h‖ ≤ 6*δ := by
  have b (x : G) :
      ‖z (g*h)-z g*z h‖^2 ≤
        3*errorAt a z (g*h) x + 3*errorAt a z h (x*g) + 3*errorAt a z g x := by
    have e := tri3 (a x * z (g*h)) (a (x*(g*h))) (a (x*g)*z h) (a x*z g*z h)
    rw [mul_assoc (a x) (z g),← mul_sub,norm_mul,u,one_mul,norm_sub_rev (a x * z (g*h)),
      ← mul_assoc,← mul_assoc,← sub_mul,norm_mul,c.unit,mul_one] at e
    simpa only [errorAt,mul_assoc x g h] using e
  have s := expect_le_expect (s := D) (fun x _ => b x)
  rw [expect_const (show D.Nonempty from ⟨_,one⟩)] at s
  simp only [expect_add_distrib,← mul_expect] at s
  have sq : ‖z (g*h)-z g*z h‖^2 ≤ (6*δ)^2 := by
    linarith only [s,c.basic one ht,c.basic one hg,c.bound one hg hh]
  exact le_of_sq_le_sq sq (by positivity)

theorem upper (one : (1:G) ∈ D) (u : ∀ x, ‖a x‖ = 1)
    (hg : g ∈ D^16) (hh : h ∈ D^16) :
    ‖z g-z h‖^2 ≤ 3*test D a g h + 24*δ^2 := by
  have b (x : G) : ‖z g-z h‖^2 ≤
      3*errorAt a z g x + 3*‖a (x*g)-a (x*h)‖^2 + 3*errorAt a z h x := by
    have e := tri3 (a x*z g) (a (x*g)) (a (x*h)) (a x*z h)
    rw [← mul_sub,norm_mul,u,one_mul,norm_sub_rev (a x*z g)] at e
    exact e
  have s := expect_le_expect (s := D) (fun x _ => b x)
  rw [expect_const (show D.Nonempty from ⟨_,one⟩)] at s
  simp only [expect_add_distrib,← mul_expect] at s
  unfold test
  linarith only [s,c.basic one hg,c.basic one hh]

theorem lower (one : (1:G) ∈ D) (u : ∀ x, ‖a x‖ = 1)
    (hg : g ∈ D^16) (hh : h ∈ D^16) :
    test D a g h ≤ 3*‖z g-z h‖^2 + 24*δ^2 := by
  have b (x : G) : ‖a (x*g)-a (x*h)‖^2 ≤
      3*errorAt a z g x + 3*‖z g-z h‖^2 + 3*errorAt a z h x := by
    have e := tri3 (a (x*g)) (a x*z g) (a x*z h) (a (x*h))
    rw [← mul_sub,norm_mul,u,one_mul,norm_sub_rev (a x*z h)] at e
    exact e
  have s := expect_le_expect (s := D) (fun x _ => b x)
  simp only [expect_add_distrib,← mul_expect,expect_const (show D.Nonempty from ⟨_,one⟩)] at s
  unfold test
  linarith only [s,c.basic one hg,c.basic one hh]

end Correct
end BGT.NA
