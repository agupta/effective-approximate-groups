module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.NormNum.GCD

@[expose] public noncomputable section
namespace BGT.CP
open Classical Finset
open scoped BigOperators Pointwise

theorem phase_chord {z : ℂ} (norm : ‖z‖ = 1) :
    ‖z-1‖ ≤ |z.arg| ∧ |z.arg| ≤ 2*‖z-1‖ := by
  have e : Complex.exp (Complex.I*z.arg) = z := by
    simpa [norm,mul_comm Complex.I] using Complex.norm_mul_exp_arg_mul_I z
  constructor
  · simpa only [e,Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := z.arg)
  have w := Complex.norm_exp_I_mul_ofReal_sub_one z.arg
  rw [e,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at w
  have a : |z.arg / 2| ≤ Real.pi / 2 := by
    rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact div_le_div_of_nonneg_right (Complex.abs_arg_le_pi _) (by norm_num)
  have b : (1:ℝ)/2 ≤ 2/Real.pi :=
    (div_le_div_iff₀ (by norm_num) Real.pi_pos).mpr (by linarith [Real.pi_le_four])
  have t := (mul_le_mul_of_nonneg_right b (abs_nonneg _)).trans (Real.mul_abs_le_abs_sin a)
  rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at t
  linarith

theorem arg_short {z : ℂ} {a : ℝ} (eq : (z.arg : Real.Angle) = a) (b : |a| ≤ 3/2) :
    z.arg = a := by
  rw [← Complex.arg_coe_angle_toReal_eq_arg z,eq]
  exact Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr
    ⟨by linarith [Real.two_le_pi,(abs_le.mp b).1], by linarith [Real.two_le_pi,(abs_le.mp b).2]⟩

/-- Characters on a subgroup containing A. The extension off this subgroup
is immaterial. The detection implication only needs to hold on A⁸. -/
structure Spectrum {G : Type} [Group G] [DecidableEq G] (A U : Finset G) where
  I : Type
  finite : Fintype I
  H : Subgroup G
  inc : ∀ a ∈ A, a ∈ H
  char : I → G → ℂ
  unit : ∀ i x, ‖char i x‖ = 1
  map : ∀ i, ∀ x ∈ H, ∀ y ∈ H, char i (x*y) = char i x * char i y
  bias : ∀ i, (𝔼 s ∈ U, 𝔼 t ∈ U, ‖char i s - char i t‖^2) ≤ 1/1000
  detect : ∀ x ∈ A^8, (∀ i, ‖char i x-1‖ ≤ 1/10) → x ∈ A^4

attribute [instance] Spectrum.finite
namespace Spectrum
variable {G : Type} [Group G] [DecidableEq G] {A U : Finset G} (S : Spectrum A U)
  {x y : G}

def phase (x : G) (i : S.I) := (S.char i x).arg

theorem member {n : ℕ} (h : x ∈ A^n) : x ∈ S.H := by
  induction n generalizing x with
  | zero =>
    simp only [pow_zero,Finset.mem_one] at h
    exact h.symm ▸ S.H.one_mem
  | succ n ih =>
    rw [pow_succ] at h
    obtain ⟨a,ma,b,mb,rfl⟩ := Finset.mem_mul.mp h
    exact S.H.mul_mem (ih ma) (S.inc b mb)

theorem nz (i : S.I) (x : G) : S.char i x ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [S.unit]; exact one_ne_zero)

theorem char_one (i : S.I) : S.char i 1 = 1 := by
  have e := S.map i 1 S.H.one_mem 1 S.H.one_mem
  rw [one_mul] at e
  exact mul_left_cancel₀ (S.nz i 1) (e.symm.trans (mul_one _).symm)

theorem char_inv (i : S.I) (hx : x ∈ S.H) : S.char i x⁻¹ = (S.char i x)⁻¹ := by
  have e := S.map i x hx x⁻¹ (S.H.inv_mem hx)
  rw [mul_inv_cancel,S.char_one] at e
  exact eq_inv_of_mul_eq_one_right e.symm

theorem phase_one : S.phase 1 = 0 := by ext; simp [phase,S.char_one]

theorem phase_mul (hx : x ∈ S.H) (hy : y ∈ S.H) (i : S.I)
    (b : |S.phase x i + S.phase y i| ≤ 3/2) :
    S.phase (x*y) i = S.phase x i + S.phase y i := by
  apply arg_short _ b
  rw [S.map i x hx y hy,Complex.arg_mul_coe_angle (S.nz i x) (S.nz i y),Real.Angle.coe_add]
  rfl

theorem phase_inv (hx : x ∈ S.H) (i : S.I) (b : |S.phase x i| ≤ 3/2) :
    S.phase x⁻¹ i = -S.phase x i := by
  apply arg_short _ (by rwa [abs_neg])
  rw [S.char_inv i hx,Complex.arg_inv_coe_angle,Real.Angle.coe_neg]
  rfl

theorem phase_sub (hx : x ∈ S.H) (hy : y ∈ S.H) (i : S.I)
    (b : |S.phase x i - S.phase y i| ≤ 3/2) :
    S.phase (x*y⁻¹) i = S.phase x i - S.phase y i := by
  apply arg_short _ b
  rw [S.map i x hx y⁻¹ (S.H.inv_mem hy),S.char_inv i hy,← div_eq_mul_inv,
    Complex.arg_div_coe_angle (S.nz i x) (S.nz i y),Real.Angle.coe_sub]
  rfl

theorem phase_bound (hx : x ∈ S.H) (hy : y ∈ S.H) (i : S.I) :
    |S.phase (x*y⁻¹) i| ≤ 2*‖S.char i x - S.char i y‖ := by
  apply (phase_chord (S.unit i _)).2.trans
  rw [S.map i x hx y⁻¹ (S.H.inv_mem hy),S.char_inv i hy,← div_eq_mul_inv,
    div_sub_one (S.nz _ _),norm_div,S.unit,div_one]

def small (a : ℝ) (x : G) := ∀ i, |S.phase x i| ≤ a

theorem inside (h : x ∈ A^8) (b : S.small (1/10) x) : x ∈ A^4 :=
  S.detect x h (fun i => (phase_chord (S.unit i _)).1.trans (b i))

theorem closed {a b : ℝ} (hx : x ∈ A^4) (hy : y ∈ A^4) (p : S.small a x)
    (q : S.small b y) (le : a+b ≤ 1/10) :
    x*y ∈ A^4 ∧ S.small (a+b) (x*y) ∧ S.phase (x*y) = S.phase x + S.phase y := by
  have t (i : S.I) := (abs_add_le ..).trans (add_le_add (p i) (q i))
  have e : S.phase (x*y) = S.phase x + S.phase y :=
    funext (fun i => S.phase_mul (S.member hx) (S.member hy) i ((t i).trans (by linarith)))
  have u : S.small (a+b) (x*y) := fun i => by rw [e]; exact t i
  exact ⟨S.inside (by rw [show (8:ℕ) = 4+4 by decide,pow_add]; exact mul_mem_mul hx hy)
    (fun i => (u i).trans le),u,e⟩

end Spectrum
end BGT.CP
