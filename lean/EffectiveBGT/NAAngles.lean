module
public import EffectiveBGT.NAUniform
public import EffectiveBGT.NASpectrum

@[expose] public noncomputable section
namespace BGT.NA
open Classical Finset
open scoped BigOperators Pointwise

variable {G : Type} [Group G] [DecidableEq G] {D U : Finset G}
  {δ ε : ℝ} {a z : G → ℂ} {g h : G}

theorem arg_close {x y : ℂ} {b : ℝ} (ux : ‖x‖ = 1) (uy : ‖y‖ = 1)
    (err : ‖x-y‖ ≤ 6*δ) (eq : (y.arg:Real.Angle) = b)
    (p : |b| ≤ 3/2) (sm : δ ≤ 1/1000) :
    |x.arg - b| ≤ 12*δ := by
  have v := unit_ne uy
  have e := (CP.phase_chord (z := x/y) (by rw [norm_div,ux,uy,div_one])).2
  rw [div_sub_one v,norm_div,uy,div_one] at e
  have r : |(x/y).arg| ≤ 12*δ := by linarith
  have q : x.arg = (x/y).arg + b := by
    have t : (x.arg:Real.Angle) = ((x/y).arg + b:ℝ) := by
      rw [Real.Angle.coe_add,Complex.arg_div_coe_angle (unit_ne ux) v,eq,sub_add_cancel]
    rw [← Complex.arg_coe_angle_toReal_eq_arg x,t]
    exact Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr
      ⟨by linarith [Real.two_le_pi,abs_le.mp p,abs_le.mp r],
       by linarith [Real.two_le_pi,abs_le.mp p,abs_le.mp r]⟩
  rwa [q,add_sub_cancel_right]

namespace Correct
variable (c : Correct D a z δ)
include c

theorem add (one : (1:G) ∈ D) (u : ∀ x, ‖a x‖ = 1) (p : 0 ≤ δ) (sm : δ ≤ 1/1000)
    (hg : g ∈ D^8) (hh : h ∈ D^8) (small : |(z g).arg+(z h).arg| ≤ 3/2) :
    |(z (g*h)).arg-((z g).arg+(z h).arg)| ≤ 12*δ := by
  have l := c.mult one u p (pow_subset_pow_right one (by decide) hg)
    (pow_subset_pow_right one (by decide) hh) (into_power one (by decide) hg hh)
  apply arg_close (c.unit _) (by rw [norm_mul,c.unit,c.unit,one_mul]) l _ small sm
  rw [Complex.arg_mul_coe_angle (unit_ne (c.unit _)) (unit_ne (c.unit _)),Real.Angle.coe_add]

theorem sub (one : (1:G) ∈ D) (sym : ∀ x ∈ D, x⁻¹ ∈ D)
    (u : ∀ x, ‖a x‖ = 1) (p : 0 ≤ δ) (sm : δ ≤ 1/1000)
    (hg : g ∈ D^8) (hh : h ∈ D^8) {t : ℂ} (ht : ‖t‖ = 1)
    (small : |(z g/t).arg-(z h/t).arg| ≤ 3/2) :
    |(z (g*h⁻¹)).arg - ((z g/t).arg-(z h/t).arg)| ≤ 12*δ := by
  have r : g*h⁻¹ ∈ D^16 := into_power one (by decide) hg (CP.power_sym sym hh)
  have l := c.mult one u p r (pow_subset_pow_right one (by decide) hh)
    (by rw [inv_mul_cancel_right]; exact pow_subset_pow_right one (by decide) hg)
  rw [inv_mul_cancel_right] at l
  have b : ‖z (g*h⁻¹)-z g/z h‖ ≤ 6*δ := by
    rw [← mul_one ‖_‖,← c.unit h,← norm_mul,sub_mul,div_mul_cancel₀ _ (unit_ne (c.unit h)),
      norm_sub_rev]
    exact l
  apply arg_close (c.unit _) (by rw [norm_div,c.unit,c.unit,div_one]) b _ small sm
  rw [Real.Angle.coe_sub,Complex.arg_div_coe_angle (unit_ne (c.unit _)) (unit_ne (c.unit _)),
    Complex.arg_div_coe_angle (unit_ne (c.unit _)) (unit_ne ht),
    Complex.arg_div_coe_angle (unit_ne (c.unit _)) (unit_ne ht),sub_sub_sub_cancel_right]

end Correct

theorem phases {I : Type} [Fintype I] (one : (1:G) ∈ D) (sym : ∀ x ∈ D, x⁻¹ ∈ D)
    (ne : U.Nonempty) (sub : U ⊆ D) (p : 0 ≤ δ) (sm : δ ≤ 1/1000)
    (le : 12*δ ≤ ε) (a z : I → G → ℂ)
    (u : ∀ i g, ‖a i g‖ = 1)
    (c : ∀ i, Correct D (a i) (z i) δ)
    (bias : ∀ i, (𝔼 s ∈ U, 𝔼 t ∈ U, ‖z i s-z i t‖^2) ≤ 1/1000)
    (detect : ∀ g ∈ D^16, (∀ i, ‖z i g-1‖ ≤ 1/10) → g ∈ D^8) :
    ∃ S : Spectrum D U ε, Fintype.card S.I = Fintype.card I := by
  have good (i : I) : ∃ t ∈ U, (𝔼 x ∈ U, ‖z i t - z i x‖^2) ≤ 1/1000 := by
    obtain ⟨t,mt,lt⟩ := CP.attain (f := fun t => 𝔼 x ∈ U, ‖z i t-z i x‖^2) ne
    exact ⟨t,mt,lt.trans (bias _)⟩
  choose t _ ht using good
  let b (i : I) (x : G) := (z i x/z i (t i)).arg
  have avg (i) : (𝔼 x ∈ U, b i x ^ 2) ≤ 4/1000 := by
    apply le_trans _ (show (𝔼 x ∈ U, 4*‖z i (t i)-z i x‖^2) ≤
        4/1000 by rw [← mul_expect]; linarith [ht i])
    apply expect_le_expect
    intro x _
    rw [norm_sub_rev]
    have l : |b i x| ≤ 2*‖z i x-z i (t i)‖ := by
      have e := (CP.phase_chord (z := z i x/z i (t i))
        (by rw [norm_div,(c i).unit,(c i).unit,div_one])).2
      rwa [div_sub_one (unit_ne ((c i).unit _)),norm_div,(c i).unit,div_one] at e
    nlinarith only [sq_abs (b i x),pow_le_pow_left₀ (abs_nonneg _) l 2]
  refine ⟨⟨I,inferInstance,fun x i => (z i x).arg,funext (by intro i; simp [(c i).one]),
    fun _ hx _ hy i l => ((c i).add one (u i) p sm hx hy l).trans le,?_,b,
    fun _ _ => (Complex.abs_arg_le_pi _).trans Real.pi_le_four,avg,?_,
    fun _ hg h => detect _ hg (fun i => (CP.phase_chord ((c i).unit _)).1.trans (h i))⟩,rfl⟩
  · intro x hx y hy i h
    simpa only [div_one] using ((c i).sub one sym (u i) p sm hx hy (t := 1) norm_one
      (by simpa only [div_one] using h)).trans le
  intro x hx y hy i h
  exact ((c i).sub one sym (u i) p sm (CP.mem_higher one (by decide) (sub hx))
    (CP.mem_higher one (by decide) (sub hy)) ((c i).unit (t i)) (h.trans (by norm_num))).trans le

end BGT.NA
