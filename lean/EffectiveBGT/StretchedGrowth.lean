module
public import EffectiveBGT.StretchedStatement
public import EffectiveBGT.GapReal
public import EffectiveBGT.GapLift
public import EffectiveBGT.GrowthBalls

/-! The growth gap from the short series, slow conjugation and integral characters. -/

@[expose] public section
namespace BGT
open Finset Gap
open scoped Pointwise


theorem stretchedGrowthGap : StretchedGrowthGap := by
  intro G inst dec S one sym top R big vol
  change ((S^R).card:ℝ) ≤ (R:ℝ)^exponent R at vol
  have sp : 1 ≤ (S.card:ℝ) := by exact_mod_cast (show 1 ≤ S.card from card_pos.mpr ⟨_,one⟩)
  rcases le_or_gt (exponent R) (1/2) with low|high
  · have : Finite G := Balls.small_growth one sym top big low
      (vol.trans (le_mul_of_one_le_right (by positivity) sp))
    exact ⟨⊥,inferInstance,inferInstance⟩
  obtain ⟨u,L,h,rad,cap⟩ := interpolate big high
  have bound : ((S^(L^20000)).card:ℝ) ≤ ((L^u:ℕ):ℝ) :=
    (Nat.cast_le.mpr (card_le_card (pow_subset_pow_right one rad))).trans
      (vol.trans ((Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast (show 1 ≤ R by omega) : 1 ≤ (R:ℝ)) (by linarith)).trans cap))
  exact discrete_generated h ⟨one,sym⟩ top (Nat.cast_le.mp bound)

theorem stretchedGrowthSmallAlphabet : StretchedGrowthSmallAlphabet := by
  intro G inst dec S one sym top R big d size vol
  rcases le_or_gt d (1/2) with low|high
  · have : Finite G := Balls.small_growth one sym top big low vol
    exact ⟨⊥,inferInstance,inferInstance⟩
  obtain ⟨u,L,h,rad,cap⟩ := interpolate big high
  have rp : 0 < (R:ℝ) := by exact_mod_cast (show 0 < R by omega)
  have bound : ((S^(L^20000)).card:ℝ) ≤ ((L^u:ℕ):ℝ) := by
    calc
      _ ≤ ((S^R).card:ℝ) := Nat.cast_le.mpr (card_le_card (pow_subset_pow_right one rad))
      _ ≤ (R:ℝ)^d * (R:ℝ)^(1+16*d) :=
        vol.trans (mul_le_mul_of_nonneg_left size (by positivity))
      _ ≤ _ := by
        rw [← Real.rpow_add rp,show d+(1+16*d) = 1+17*d by ring]
        exact cap
  exact discrete_generated h ⟨one,sym⟩ top (Nat.cast_le.mp bound)

end BGT
