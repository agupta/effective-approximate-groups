module

public import EffectiveBGT.NAExperiment
public import EffectiveBGT.NAShrink
public import EffectiveBGT.ConstPower
public import EffectiveBGT.ConstPowerNetStatement

@[expose] public noncomputable section

namespace BGT.NA
open Classical Finset
open scoped BigOperators Pointwise

variable {k m B : ℕ}

theorem tol_pos (k m : ℕ) : 0 < tolInv k m := Nat.mul_pos (by decide) (precision_pos ..)

theorem width_bound (p : 0 < k) (m : ℕ) : 10000000 ≤ width k m := by
  apply le_trans _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos (tol_pos k m)))
  exact Nat.le_mul_of_pos_right _ (Nat.pow_pos p)

theorem cost_bound (p : 0 < k) (m : ℕ) :
    45/(width k m:ℝ)*(k:ℝ)^2 ≤ (1/(tolInv k m:ℝ))^2/1000 := by
  have t := tol_pos k m
  unfold width
  push_cast
  field_simp
  norm_num

theorem tol_le (k m : ℕ) :
    1/(tolInv k m:ℝ) ≤ 1/1000 ∧
      12*(1/(tolInv k m:ℝ)) ≤ 1/(precision (CP.coords k) (2*m):ℝ) := by
  have t := precision_pos (CP.coords k) (2*m)
  constructor
  · apply one_div_le_one_div_of_le (by norm_num)
    exact_mod_cast Nat.le_mul_of_pos_right 1000 t
  unfold tolInv
  push_cast
  field_simp
  norm_num

theorem loss_mono {b : ℕ} (k m : ℕ) (p : 0 < k) (h : b ≤ B) :
    shrinkLoss k m b ≤ shrinkLoss k m B := by
  have t : 0 < width k m := lt_of_lt_of_le (by decide) (width_bound p m)
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.pow_le_pow_right t h))

theorem netReduction : NetReduction := by
  intro k m p T G inst dec D E one sym growth steps N
  have t := width_bound p m
  have pt : 0 < T := lt_of_lt_of_le (by decide : 0 < 10000000) t
  have : NeZero T := ⟨pt.ne'⟩
  have pd : 0 < (tolInv k m:ℝ) := by exact_mod_cast tol_pos k m
  obtain ⟨U,sub,ne,card,R,c⟩ := N.experiment steps.cutoff one sym p t growth (cost_bound p m)
  obtain ⟨sm,le⟩ := tol_le k m
  obtain ⟨S,hS⟩ := R.spectrum one sym sub ne (by positivity) sm le
  have grow : (D^10).card ≤ 2^CP.depth k * U.card := by
    apply ((card_le_card (pow_subset_pow_right one (by decide : 10 ≤ 80))).trans growth).trans
    apply (Nat.mul_le_mul (le_self_pow₀ p (by decide : 5 ≠ 0)) card).trans
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (CP.depth_bound k)
  have pe : 0 ≤ 1/(precision (CP.coords k) (2*m):ℝ) := by positivity
  obtain ⟨W,a,b,d,e,f⟩ := S.shrink (m := m) one sym sub ne (CP.depth_pos k) grow pe le_rfl
  refine ⟨W,a,b,d,?_,f⟩
  unfold shrinkLoss
  rw [mul_assoc]
  apply card.trans
  apply Nat.mul_le_mul_left
  apply e.trans
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos _) (hS.trans_eq c))

end BGT.NA
