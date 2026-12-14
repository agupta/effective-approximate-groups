module
public import EffectiveBGT.NAAngles

@[expose] public noncomputable section
/-! An averaged Fourier experiment suffices for the dimension argument.
Only one mean bound is required for product errors. -/
namespace BGT.NA
open Classical Finset
open scoped BigOperators Pointwise

variable {G : Type} [Group G] [DecidableEq G] {D U : Finset G}
  {δ ε : ℝ} {a z : G → ℂ} {g h : G}

def spread (D U : Finset G) (a : G → ℂ) := 𝔼 s ∈ U, 𝔼 t ∈ U, test D a s t

omit [DecidableEq G] in
theorem spread_nn (D U : Finset G) (a : G → ℂ) : 0 ≤ spread D U a :=
  expect_nonneg (fun _ _ => expect_nonneg (fun _ _ => test_nn ..))

theorem biased (one : (1:G) ∈ D) (sub : U ⊆ D) (ne : U.Nonempty) (p : 0 ≤ δ)
    (sm : δ ≤ 1/1000) (u : ∀ x, ‖a x‖ = 1) (c : Correct D a z δ)
    (bd : spread D U a ≤ 1/4000) :
    (𝔼 s ∈ U, 𝔼 t ∈ U, ‖z s-z t‖^2) ≤ 1/1000 := by
  apply le_trans (expect_le_expect (s := U) (fun s hs => expect_le_expect (s := U)
    (fun t ht => c.upper one u (CP.mem_higher one (by decide) (sub hs))
      (CP.mem_higher one (by decide) (sub ht)))))
  simp only [expect_add_distrib,← mul_expect,expect_const ne]
  unfold spread at bd
  nlinarith

structure Raw (D U : Finset G) (δ : ℝ) where
  I : Type
  finite : Fintype I
  a : I → G → ℂ
  unit : ∀ i g, ‖a i g‖ = 1
  w : I → ℝ
  nn : ∀ i, 0 ≤ w i
  mass : ∑ i, w i = 1
  product : ∑ i, w i * cost D (a i) ≤ δ^2*(D.card:ℝ)^2/1000
  bias : ∑ i, w i * spread D U (a i) ≤ 1/100000
  gap : ∀ g ∈ D^16, g ∉ D^8 → 1/2 ≤ ∑ i, w i * test D (a i) g 1

attribute [instance] Raw.finite
namespace Raw
variable (R : Raw D U δ)

def good := univ.filter (fun i : R.I => cost D (R.a i) ≤ δ^2*(D.card:ℝ)^2 ∧
  spread D U (R.a i) ≤ 1/4000)

theorem mem_good {i : R.I} : i ∈ R.good ↔ cost D (R.a i) ≤ δ^2*(D.card:ℝ)^2 ∧
    spread D U (R.a i) ≤ 1/4000 := by simp [good]

theorem member (one : (1:G) ∈ D) (p : 0 < δ)
    (hg : g ∈ D^16) (close : ∀ i ∈ R.good, test D (R.a i) g 1 ≤ 1/10) : g ∈ D^8 := by
  by_contra miss
  let b := δ^2*(D.card:ℝ)^2
  have pos : 0 < b := by
    have := card_pos.mpr (show D.Nonempty from ⟨_,one⟩)
    unfold b
    positivity
  have l (i : R.I) :
      test D (R.a i) g 1 ≤ 1/10 + 4*(cost D (R.a i)/b) + 16000*spread D U (R.a i) := by
    have nn := spread_nn D U (R.a i)
    have cn := div_nonneg (cost_nn D (R.a i)) pos.le
    by_cases h : i ∈ R.good
    · linarith [close i h]
    have up : test D (R.a i) g 1 ≤ 4 := by
      apply expect_le ⟨1,one⟩
      intro x _
      have t : ‖R.a i (x*g)-R.a i (x*1)‖ ≤ 2 :=
        (norm_sub_le ..).trans (by rw [R.unit,R.unit]; norm_num)
      exact (pow_le_pow_left₀ (norm_nonneg _) t 2).trans (by norm_num)
    by_cases c : cost D (R.a i) ≤ b
    · have u := not_le.mp (fun t => h (R.mem_good.mpr ⟨c,t⟩))
      linarith
    have high := (one_le_div pos).mpr (le_of_not_ge c)
    linarith
  have s := sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (l i) (R.nn i))
  have eq (i : R.I) : R.w i * (1/10 + 4*(cost D (R.a i)/b) + 16000*spread D U (R.a i)) =
      R.w i*(1/10) + 4*(R.w i*cost D (R.a i))/b + 16000*(R.w i*spread D U (R.a i)) := by ring
  simp only [eq,sum_add_distrib,← sum_div,← sum_mul,← mul_sum,R.mass] at s
  have q : 4*(∑ i, R.w i*cost D (R.a i))/b ≤ 4/1000 := by
    rw [div_le_iff₀ pos]
    unfold b
    linarith [R.product]
  linarith only [s,q,R.bias,R.gap g hg miss]

theorem spectrum (one : (1:G) ∈ D) (sym : ∀ x ∈ D, x⁻¹ ∈ D)
    (sub : U ⊆ D) (ne : U.Nonempty) (p : 0 < δ) (sm : δ ≤ 1/1000)
    (le : 12*δ ≤ ε) : ∃ S : Spectrum D U ε, Fintype.card S.I ≤ Fintype.card R.I := by
  have e (i : ↥R.good) : ∃ z, Correct D (R.a i.val) z δ :=
    correct one (R.unit _) (R.mem_good.mp i.property).1
  choose z c using e
  have detect (g : G) (hg : g ∈ D^16) (near : ∀ i, ‖z i g-1‖ ≤ 1/10) : g ∈ D^8 := by
    apply R.member one p hg
    intro i hi
    let j : ↥R.good := ⟨i,hi⟩
    have v := (c j).lower one (R.unit i) hg (one_mem_pow one)
    rw [(c j).one] at v
    exact v.trans (by nlinarith [pow_le_pow_left₀ (norm_nonneg _) (near j) 2])
  obtain ⟨S,h⟩ := phases one sym ne sub p.le sm le _ z (fun _ => R.unit _) c
    (fun i => biased one sub ne p.le sm (R.unit _) (c i) (R.mem_good.mp i.property).2) detect
  exact ⟨S,by rw [h,Fintype.card_coe]; exact card_le_univ _⟩

end Raw
end BGT.NA
