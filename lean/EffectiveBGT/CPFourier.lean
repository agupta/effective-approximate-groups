module
public import EffectiveBGT.CPOrbit
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

@[expose] public noncomputable section
/-! Detect a Bohr neighbourhood from a small translation error in counting
norm. The selected spectrum is defined by a mean squared difference of
phases. This allows for an arbitrary common phase on the sample set. -/
namespace BGT.CP
open Classical Finset
open scoped BigOperators Pointwise ComplexConjugate

variable {G : Type} [CommGroup G]
abbrev Dual (G : Type) [CommGroup G] := AddChar (Additive G) ℂ
def ev (χ : Dual G) (x : G) := χ (Additive.ofMul x)

@[simp] theorem ev_one (χ : Dual G) : ev χ 1 = 1 := χ.map_zero_eq_one

theorem ev_mul (χ : Dual G) (x y : G) : ev χ (x*y) = ev χ x * ev χ y :=
  χ.map_add_eq_mul (Additive.ofMul x) (Additive.ofMul y)

variable [Fintype G]

@[simp] theorem norm_ev (χ : Dual G) (x : G) : ‖ev χ x‖ = 1 := χ.norm_apply _
theorem ev_inv (χ : Dual G) (x : G) : ev χ x⁻¹ = conj (ev χ x) :=
  χ.map_neg_eq_conj (Additive.ofMul x)

def hat (f : G → ℝ) (χ : Dual G) := ∑ x, f x * ev χ x

theorem hat_norm (f : G → ℝ) (χ : Dual G) :
    ((‖hat f χ‖ ^ 2 : ℝ):ℂ) =
      ∑ x, ∑ y, (f x * f y : ℂ) * ev χ (x*y⁻¹) := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,hat,map_sum,sum_mul]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  rw [ev_mul,ev_inv,map_mul,Complex.conj_ofReal]
  ring

theorem parseval (f : G → ℝ) :
    (∑ χ, ‖hat f χ‖^2) = Fintype.card G * energy f := by
  classical
  have eq (x y : G) : (∑ χ : Dual G, ev χ (x*y⁻¹)) =
      if x = y then (Fintype.card G : ℂ) else 0 := by
    have d : Additive.ofMul (x*y⁻¹) = 0 ↔ x = y :=
      Additive.ofMul.injective.eq_iff (b := 1) |>.trans mul_inv_eq_one
    rw [ev_sum_aux,AddChar.sum_apply_eq_ite,← Fintype.card_congr (Additive.ofMul (α := G))]
    simp only [d]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,hat_norm,Complex.ofReal_mul,energy,Complex.ofReal_natCast]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  simp only [← mul_sum,eq,mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true,Complex.ofReal_pow]
  ring
where
  ev_sum_aux (x : G) : (∑ χ : Dual G, ev χ x) = ∑ χ : Dual G, χ (Additive.ofMul x) := rfl

theorem hat_shift (f : G → ℝ) (s : G) (χ : Dual G) :
    hat (fun x => f (x*s)) χ = hat f χ * conj (ev χ s) := by
  unfold hat
  rw [sum_mul]
  apply Fintype.sum_equiv (Equiv.mulRight s)
  intro x
  change _ = (f (x*s) * ev χ (x*s) : ℂ) * _
  rw [ev_mul,← ev_inv, mul_assoc, mul_assoc,← ev_mul,mul_inv_cancel,ev_one,mul_one]

theorem fourier_separation (f : G → ℝ) (s t : G) :
    (∑ χ, ‖hat f χ‖^2 * ‖ev χ s - ev χ t‖^2) = Fintype.card G * separation f s t := by
  apply Eq.trans _ (parseval (fun x => f (x*s)-f (x*t)))
  apply sum_congr rfl
  intro χ _
  have sub : hat (fun x => f (x*s)-f (x*t)) χ =
      hat (fun x => f (x*s)) χ - hat (fun x => f (x*t)) χ := by
    simp only [hat,Complex.ofReal_sub,sub_mul,sum_sub_distrib]
  rw [sub,hat_shift,hat_shift,← mul_sub,← map_sub,norm_mul,RCLike.norm_conj,_root_.mul_pow]

def scatter (U : Finset G) (χ : Dual G) :=
  𝔼 s ∈ U, 𝔼 t ∈ U, ‖ev χ s - ev χ t‖^2

omit [Fintype G] in
theorem scatter_nn (U : Finset G) (χ : Dual G) : 0 ≤ scatter U χ :=
  expect_nonneg (fun _ _ => expect_nonneg (fun _ _ => sq_nonneg _))

theorem scatter_bound {U : Finset G} (ne : U.Nonempty) (f : G → ℝ)
    (periods : ∀ s ∈ U, ∀ t ∈ U, separation f s t ≤ energy f/1000000) :
    (∑ χ, ‖hat f χ‖^2 * scatter U χ) ≤ Fintype.card G * (energy f/1000000) := by
  simp only [scatter,mul_expect,← expect_sum_comm,fourier_separation]
  exact expect_le ne (fun s hs => expect_le ne (fun t ht =>
    mul_le_mul_of_nonneg_left (periods s hs t ht) (by positivity)))

theorem near_spectrum {U : Finset G} (ne : U.Nonempty) (f : G → ℝ)
    (periods : ∀ s ∈ U, ∀ t ∈ U, separation f s t ≤ energy f/1000000)
    {v : G} (near : ∀ χ, scatter U χ ≤ 1/1000 → ‖ev χ v - 1‖ ≤ 1/10) :
    separation f v 1 ≤ energy f/10 := by
  have w (χ : Dual G) :
      ‖hat f χ‖^2 * ‖ev χ v - ev χ 1‖^2 ≤
        ‖hat f χ‖^2 / 100 + 4000 * (‖hat f χ‖^2 * scatter U χ) := by
    rw [ev_one,div_eq_mul_one_div,mul_left_comm 4000,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    by_cases h : scatter U χ ≤ 1/1000
    · linarith [pow_le_pow_left₀ (norm_nonneg _) (near χ h) 2,scatter_nn U χ]
    have b : ‖ev χ v - 1‖ ≤ 2 := (norm_sub_le ..).trans (by simp; norm_num)
    linarith [pow_le_pow_left₀ (norm_nonneg _) b 2]
  have b := sum_le_sum (s := univ) (fun χ _ => w χ)
  rw [fourier_separation,sum_add_distrib,← sum_div,parseval,← mul_sum] at b
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card G by positivity)
  have e : 0 ≤ energy f := sum_nonneg (fun _ _ => sq_nonneg _)
  linarith [scatter_bound ne f periods,mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card G)) e]

end BGT.CP
