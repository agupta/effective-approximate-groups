module
public import EffectiveBGT.CPMoments
public import EffectiveBGT.CPPhases
public import EffectiveBGT.CPSparse
public import Mathlib.CategoryTheory.Category.Basic

@[expose] public noncomputable section
/-! Multiplicative amplification for simultaneous approximation of
characters. One empirical translation error costs a factor of the
reciprocal sample width in mean square. All sums use finite supports. -/
namespace BGT.CP
open Classical Finset
open scoped BigOperators Pointwise

variable {α G : Type} {q : ℕ}

theorem variance [Fintype α] [Nonempty α] (hq : 0 < q) (f : α → ℝ) :
    (𝔼 x : Fin q → α, ((𝔼 i, f (x i)) - (𝔼 a, f a))^2) ≤ (𝔼 a, f a ^ 2)/q := by
  let h := 𝔼 a, f a
  let g (a : α) := f a - h
  have z : (𝔼 a, g a) = 0 := by
    simp only [g,expect_sub_distrib,expect_const univ_nonempty,h,sub_self]
  have v : (𝔼 a, g a ^ 2) ≤ 𝔼 a, f a ^ 2 := by
    simp only [g,sub_sq,expect_add_distrib,expect_sub_distrib,← expect_mul,← mul_expect,
      expect_const univ_nonempty]
    unfold h
    nlinarith
  have p : 0 < (q:ℝ) := by exact_mod_cast hq
  have : Nonempty (Fin q) := Fin.pos_iff_nonempty.mp hq
  have eq (x : Fin q → α) : ((𝔼 i, f (x i)) - h)^2 = (∑ i, g (x i))^2 / (q:ℝ)^2 := by
    rw [← div_pow]
    have e : (𝔼 i, g (x i)) = (∑ i, g (x i)) / (q:ℝ) := by simp [expect_eq_sum_div_card]
    rw [← e]
    simp [g,expect_sub_distrib]
  change (𝔼 x : Fin q → α, ((𝔼 i, f (x i)) - h)^2) ≤ _
  simp_rw [eq]
  rw [← expect_div,(sample_moments q g z).2]
  field_simp
  exact v

theorem norm_avg [Fintype α] (f : α → ℂ) : ‖𝔼 x, f x‖ ≤ 𝔼 x, ‖f x‖ := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le ..) (by positivity)

theorem mean_subtype {β : Type} [AddCommMonoid β] [Module ℚ≥0 β]
    (U : Finset G) (f : G → β) : (𝔼 x : ↥U, f x.val) = 𝔼 x ∈ U, f x := by
  simp [expect,Finset.sum_attach]

variable [Group G] [DecidableEq G] {A B C U : Finset G}

namespace Spectrum
variable (S : Spectrum A U)

def avg (i : S.I) := 𝔼 x : ↥U, S.char i x.val

theorem avg_large (ne : U.Nonempty) (i : S.I) : 1/2 ≤ ‖S.avg i‖ := by
  have : Nonempty ↥U := ⟨⟨_,ne.choose_spec⟩⟩
  obtain ⟨s,_,hs⟩ := attain (f := fun s => 𝔼 x ∈ U, ‖S.char i s - S.char i x‖^2) ne
  have sm := hs.trans (S.bias i)
  have bd : ‖S.char i s - S.avg i‖ ≤ 1/2 := by
    unfold avg
    rw [← expect_const (M := ℂ) (s := (univ : Finset ↥U)) univ_nonempty (S.char i s),
      ← expect_sub_distrib]
    apply (norm_avg _).trans
    rw [mean_subtype U (fun x => ‖S.char i s - S.char i x‖)]
    apply le_trans (b := 𝔼 x ∈ U, (‖S.char i s-S.char i x‖^2+1/4))
    · apply expect_le_expect
      intro x _
      nlinarith [sq_nonneg (‖S.char i s-S.char i x‖ - 1/2)]
    rw [expect_add_distrib,expect_const ne]
    linarith
  have t := (norm_sub_norm_le ..).trans bd
  rw [S.unit] at t
  linarith

end Spectrum

def moved (B : Finset G) (f : G → ℝ) (u y : G) : ℝ :=
  if y*u⁻¹ ∈ B then f (y*u⁻¹) else 0

def diff (B U : Finset G) (f : G → ℝ) (x : Fin q → ↥U) (y : G) : ℝ :=
  (𝔼 i, moved B f (x i).val y) - (𝔼 u : ↥U, moved B f u.val y)

def mass (B : Finset G) (f : G → ℝ) := ∑ y ∈ B, f y ^ 2

theorem shift_sum {β : Type} [AddCommMonoid β] {u : G} (inc : ∀ b ∈ B, b*u ∈ C)
    (f : G → β) :
    (∑ y ∈ C, if y*u⁻¹ ∈ B then f y else 0) = ∑ b ∈ B, f (b*u) := by
  rw [← sum_filter]
  exact sum_bij' (fun y _ => y*u⁻¹) (fun b _ => b*u)
    (fun _ h => (mem_filter.mp h).2)
    (fun b h => mem_filter.mpr ⟨inc b h,by simpa using h⟩)
    (fun _ _ => inv_mul_cancel_right ..) (fun _ _ => mul_inv_cancel_right ..)
    (fun _ _ => by simp)

theorem mass_moved {u : G} (inc : ∀ b ∈ B, b*u ∈ C) (f : G → ℝ) :
    mass C (moved B f u) = mass B f := by
  unfold mass
  simp only [moved,ite_pow,zero_pow (by decide : 2 ≠ 0)]
  rw [shift_sum inc]
  simp

theorem avg_mass (ne : U.Nonempty) (hq : 0 < q) (inc : B * U ⊆ C) (f : G → ℝ) :
    (𝔼 x : Fin q → ↥U, mass C (diff B U f x)) ≤ mass B f / q := by
  have : Nonempty ↥U := ⟨⟨_,ne.choose_spec⟩⟩
  unfold mass
  rw [expect_sum_comm]
  apply (sum_le_sum (s := C) fun y _ =>
    variance hq (fun u : ↥U => moved B f u.val y)).trans
  rw [← sum_div,← expect_sum_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact expect_le univ_nonempty (fun u _ =>
    (mass_moved (fun b h => inc (mul_mem_mul h u.property)) f).le)

namespace Spectrum
variable (S : Spectrum A U)

def coeff (B : Finset G) (f : G → ℝ) (i : S.I) : ℂ :=
  ∑ y ∈ B, f y * S.char i y

theorem coeff_le (B : Finset G) (f : G → ℝ) (i : S.I) :
    ‖S.coeff B f i‖^2 ≤ B.card * mass B f := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le B (fun y => (f y : ℂ)*S.char i y)) 2).trans
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,S.unit,mul_one]
  simpa [mass] using sum_mul_sq_le_sq_mul_sq B (fun _ => (1:ℝ)) (fun y => |f y|)

theorem coeff_moved (hb : ∀ b ∈ B, b ∈ S.H) {u : G} (hu : u ∈ S.H)
    (inc : ∀ b ∈ B, b*u ∈ C) (f : G → ℝ) (i : S.I) :
    S.coeff C (moved B f u) i = S.coeff B f i * S.char i u := by
  unfold coeff
  simp only [moved,apply_ite Complex.ofReal,Complex.ofReal_zero,ite_mul,zero_mul]
  rw [shift_sum inc,sum_mul]
  exact sum_congr rfl fun b h => by rw [mul_inv_cancel_right,S.map _ _ (hb _ h) _ hu,mul_assoc]

def deviation (i : S.I) (x : Fin q → ↥U) :=
  (𝔼 j, S.char i (x j).val) - S.avg i

theorem coeff_diff (hb : ∀ b ∈ B, b ∈ S.H) (sub : U ⊆ A)
    (inc : B * U ⊆ C) (f : G → ℝ) (i : S.I) (x : Fin q → ↥U) :
    S.coeff C (diff B U f x) i = S.coeff B f i * S.deviation i x := by
  have eq (u : ↥U) := S.coeff_moved hb (S.inc _ (sub u.property))
    (fun b h => inc (mul_mem_mul h u.property)) f i
  simp only [coeff] at eq
  simp only [coeff,diff,Complex.ofReal_sub,Complex.ofReal_expect,sub_mul,sum_sub_distrib,
    expect_mul,← expect_sum_comm,eq,deviation,avg,mul_sub,mul_expect]

end Spectrum
end BGT.CP
