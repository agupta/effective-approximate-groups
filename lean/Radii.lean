module
public import Boxes

@[expose] public section
noncomputable section
namespace BGT.Local.Chart
variable {P D t : ℕ}

theorem two_pow_mono {i j : ℕ} (le : i ≤ j) : (2:ℝ)^i ≤ 2^j :=
  pow_le_pow_right₀ (by norm_num) le

theorem limit_floor (D : ℕ) {P t : ℕ} (p : P ≤ 2^t) :
    1 / (2:ℝ)^(t + 8*D^2 + 14) ≤ limit D P := by
  induction D generalizing t P with
  | zero =>
    rw [limit,le_min_iff]
    have le : (P:ℝ) ≤ 2^t := by exact_mod_cast p
    have u : (1:ℝ) ≤ 2^t := one_le_pow₀ (by norm_num)
    constructor
    · apply one_div_le_one_div_of_le (by norm_num)
      exact (show (10000:ℝ) ≤ 2^14 by norm_num).trans (two_pow_mono (by omega))
    apply one_div_le_one_div_of_le (by positivity)
    rw [pow_add]
    norm_num
    linarith
  | succ D ih =>
    rw [limit,le_min_iff]
    constructor
    · apply one_div_le_one_div_of_le (by norm_num)
      exact (show (10000:ℝ) ≤ 2^14 by norm_num).trans (two_pow_mono (by omega))
    have step : P*(2^8)^(D+1) ≤ 2^(t+8*(D+1)) := by
      rw [pow_add 2 t,pow_mul]
      exact Nat.mul_le_mul_right _ p
    apply le_trans _ (ih step)
    exact one_div_le_one_div_of_le (by positivity) (two_pow_mono (by nlinarith))

theorem growth_le_pow (D : ℕ) : growth D ≤ (2:ℝ)^(34*D) := by
  rw [growth,pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem factor_le_pow (D : ℕ) : factor D ≤ 2^(3 + 35*D) := by
  have b : 4*D*10000000000^D ≤ 2^2*2^D*(2^34)^D :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 4 Nat.lt_two_pow_self.le)
      (Nat.pow_le_pow_left (by decide) _)
  have p : 0 < 2^2*2^D*(2^34)^D := by positivity
  unfold factor
  calc
    _ ≤ 2^2*2^D*(2^34)^D + 2^2*2^D*(2^34)^D := Nat.add_le_add b p
    _ = _ := by
      rw [← two_mul,← pow_mul,← pow_add,← pow_add,← pow_succ']
      congr 1
      omega

theorem normalC_le_pow (D : ℕ) : normalC D ≤ (2:ℝ)^((3+35*D)*D) := by
  rw [normalC,pow_mul]
  exact_mod_cast Nat.pow_le_pow_left (factor_le_pow D) D

theorem succ_le_pow (D : ℕ) : (D:ℝ)+1 ≤ 2^D := by
  exact_mod_cast (show D+1 ≤ 2^D from Nat.lt_two_pow_self)

/-- The cutoff survives all the coefficient increases in the central quotients,
as well as the auxiliary boxes for triangularity and the tree word domains. -/
theorem cutoff_floor (p : P ≤ 2^D) :
    1 / (2:ℝ)^(64*(D+1)^2) ≤ cutoff D P := by
  rw [cutoff,le_min_iff,le_min_iff,le_min_iff]
  have g := growth_pos D
  have c := zero_lt_one.trans_le (normalC_one D)
  refine ⟨le_trans ?_ (limit_floor D p),?_,?_,?_⟩
  · exact one_div_le_one_div_of_le (by positivity) (two_pow_mono (by nlinarith))
  · rw [div_div]
    apply one_div_le_one_div_of_le (by positivity)
    calc
      _ ≤ (2:ℝ)^24 * (2^(34*D) * 2^D) :=
        mul_le_mul (by norm_num) (mul_le_mul (growth_le_pow D) (succ_le_pow D)
          (by positivity) (by positivity)) (by positivity) (by positivity)
      _ ≤ _ := by rw [← pow_add,← pow_add]; exact two_pow_mono (by nlinarith)
  · apply one_div_le_one_div_of_le (by positivity)
    apply (mul_le_mul (succ_le_pow D) (normalC_le_pow D) c.le (by positivity)).trans
    rw [← pow_add]
    exact two_pow_mono (by nlinarith)
  · rw [div_div]
    apply one_div_le_one_div_of_le (by positivity)
    have small : (10:ℝ) ≤ 2^4 := by norm_num
    apply (mul_le_mul_of_nonneg_right small (by positivity)).trans
    rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul,← pow_add]
    exact two_pow_mono (by nlinarith)

def halvings (D : ℕ) := 128 * (D+1)^2

theorem scale_reached (p : P ≤ 2^D) :
    (1/1000:ℝ)/2^(halvings D) ≤ cutoff D P / growth D := by
  apply le_trans _ (div_le_div_of_nonneg_right (cutoff_floor p) (growth_pos D).le)
  rw [div_div,div_div]
  apply one_div_le_one_div_of_le (by have := growth_pos D; positivity)
  have e := mul_le_mul_of_nonneg_left (growth_le_pow D)
    (by positivity : 0 ≤ (2:ℝ)^(64*(D+1)^2))
  rw [← pow_add] at e
  exact e.trans ((two_pow_mono (show 64*(D+1)^2 + 34*D ≤ halvings D by
    unfold halvings; nlinarith)).trans (le_mul_of_one_le_left (by positivity) (by norm_num)))

end BGT.Local.Chart
