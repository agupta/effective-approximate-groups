module
public import EffectiveBGT.NAGap

@[expose] public noncomputable section
/-! Parseval on the cyclic box, summed over the finite window. -/
namespace BGT.NA.Net
open Classical Finset CP
open scoped BigOperators Pointwise

variable {G : Type} [Group G] [DecidableEq G] {D E : Finset G}
  {T k : ℕ} (N : Net D E T) [NeZero T]
  (C : Cutoff D E (layers k T))

def row (x : G) (z : N.Box) := C.f k (x*N.w z)

def weight (χ : Dual N.Box) := (∑ x ∈ N.window, ‖hat (N.row C x) χ‖^2) /
  ((Fintype.card N.Box:ℝ)^2 * C.energy k)

theorem weight_nn (χ : Dual N.Box) : 0 ≤ N.weight C χ :=
  div_nonneg (sum_nonneg (fun _ _ => sq_nonneg _))
    (mul_nonneg (sq_nonneg _) (sum_nonneg (fun _ _ => sq_nonneg _)))

theorem mass (one : (1:G) ∈ D) (sym : ∀ a ∈ D, a⁻¹ ∈ D) : ∑ χ, N.weight C χ = 1 := by
  have ep := C.positive one sym k
  unfold weight
  rw [← sum_div,sum_comm]
  simp only [parseval,← mul_sum,energy]
  rw [sum_comm (s := N.window)]
  simp only [row,N.full C one,sum_const,card_univ,nsmul_eq_mul]
  rw [sq,mul_assoc,div_self (by positivity)]

theorem pair (one : (1:G) ∈ D) (sym : ∀ a ∈ D, a⁻¹ ∈ D) (s t : N.Box) :
    ∑ χ, N.weight C χ * ‖ev χ s-ev χ t‖^2 =
    (𝔼 z : N.Box, C.sep k N.window (N.w (z*s)) (N.w (z*t))) / C.energy k := by
  have ep := C.positive one sym k
  have b : 0 < (Fintype.card N.Box:ℝ) := by positivity
  simp only [weight,div_mul_eq_mul_div,← sum_div,sum_mul]
  rw [sum_comm]
  simp only [fourier_separation,← mul_sum,separation]
  rw [sum_comm (s := N.window),Fintype.expect_eq_sum_div_card]
  unfold row Cutoff.sep
  field_simp

end BGT.NA.Net
