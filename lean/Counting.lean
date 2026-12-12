module
public import Packing

@[expose] public section
noncomputable section
namespace BGT.Local.Paths
open Spectral

theorem slope_eq (K : ℝ) : slope K = 32 * (H K:ℝ)^164 := by
  unfold slope scale testLength
  rw [inv_pow,div_inv_eq_mul,Nat.cast_pow,← pow_mul,mul_assoc,← pow_add]

theorem defect_eq (K : ℝ) : defect K = 1024 * (H K:ℝ)^284 := by
  have p : 0 < (H K:ℝ) := Nat.cast_pos.mpr (H_pos K)
  have e : (H K:ℝ)^164 * ((H K:ℝ)^22)⁻¹ = (H K:ℝ)^142 := by
    rw [show 164 = 142 + 22 from rfl,pow_add,mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]
  rw [defect,slope_eq,scale,mul_assoc,e,mul_pow,← pow_mul]
  norm_num

theorem stretch_le (K : ℝ) : stretch K ≤ 1057000000 * (H K:ℝ)^284 := by
  have p : 1 ≤ (H K:ℝ) := by linarith [H_large K]
  rw [stretch,slope_eq,defect_eq]
  linarith only [one_le_pow₀ (n := 284) p,
    pow_le_pow_right₀ p (by decide : 164 ≤ 284)]

theorem densityScale_le (K : ℝ) :
    15 * densityScale K (1/1000) ≤ H K ^ 263 := by
  have big : 1000000000000000000 ≤ (H K:ℝ) := by
    exact_mod_cast (show 1000000000000000000 ≤ H K from
      (show 1000000000000000000 ≤ (2:ℕ)^60 by decide).trans (Nat.pow_le_pow_left (le_max_left _ _) _))
  have p : 1 ≤ (H K:ℝ) := by linarith
  have s : stretch K * scale K ≤ 1057000000 * (H K:ℝ)^262 := by
    apply (mul_le_mul_of_nonneg_right (stretch_le K) (scale_pos K).le).trans
    rw [scale,show 284 = 262 + 22 from rfl,pow_add,mul_assoc,mul_assoc,
      mul_inv_cancel₀ (by positivity),mul_one]
  have z := (stretch_spec K).1
  have w := scale_pos K
  have a := Nat.ceil_lt_add_one (by positivity :
    0 ≤ 10 * stretch K * scale K / (1/1000))
  have b := mul_le_mul_of_nonneg_right big (pow_nonneg (zero_le_one.trans p) 262)
  have t : 15 * (densityScale K (1/1000):ℝ) ≤ (H K:ℝ)^263 := by
    rw [densityScale,Nat.cast_add,Nat.cast_one,pow_succ]
    linarith only [a,s,b,one_le_pow₀ (n := 262) p]
  exact_mod_cast t

theorem resolution_le (K : ℝ) :
    3 * resolution K (densityScale K (1/1000)) ≤ H K ^ 403 := by
  rw [resolution,testLength]
  calc
    _ = H K ^ 120 * (15 * densityScale K (1/1000)) * H K ^ 20 := by ring
    _ ≤ H K ^ 120 * H K ^ 263 * H K ^ 20 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (densityScale_le K))
    _ = _ := by rw [← pow_add,← pow_add]

theorem cells_le {h d : ℕ} (ph : 0 < h) (pd : 0 < d) (le : 3*d ≤ h^403) :
    cellCount h d ≤ h ^ (1211 * h^1614) := by
  let l := h*d^2
  have pl : 0 < l := by unfold l; positivity
  have dl : d ≤ h^403 := by omega
  have ll : l ≤ h^807 := by
    apply (Nat.mul_le_mul_left h (Nat.pow_le_pow_left dl 2)).trans
    rw [← pow_mul,← pow_succ']
  have base : 2*h*(d*l)+1 ≤ h^1211 := by
    calc
      _ ≤ 2*h*(d*l) + h*(d*l) := Nat.add_le_add_left (show 0 < h*(d*l) by positivity) _
      _ = h*(3*d)*l := by ring
      _ ≤ h*h^403*h^807 := Nat.mul_le_mul (Nat.mul_le_mul_left h le) ll
      _ = _ := by rw [← pow_succ',← pow_add]
  have exp : l*l ≤ h^1614 := by
    have e := Nat.mul_le_mul ll ll
    rw [← pow_add,show 807 + 807 = 1614 from rfl] at e
    exact e
  rw [pow_mul]
  exact (Nat.pow_le_pow_left base (l*l)).trans
    (Nat.pow_le_pow_right (pow_pos ph _) exp)

theorem densityCount_le (K : ℝ) :
    densityCount K (1/1000) ≤ H K ^ (1211 * H K ^ 1614) := by
  apply cells_le (H_pos K) _ (resolution_le K)
  have := H_pos K
  unfold resolution testLength densityScale
  positivity

theorem packingCount_le (K : ℝ) :
    packingCount K ≤ H K ^ (1212 * H K ^ 1614) := by
  apply (Nat.mul_le_mul_left (H K) (densityCount_le K)).trans
  rw [← pow_succ']
  apply Nat.pow_le_pow_right (H_pos K)
  have p := Nat.one_le_pow 1614 _ (H_pos K)
  omega

theorem log_cells (h : ℕ) :
    h ^ (1212 * h ^ 1614) ≤ 2 ^ (1212 * h ^ 1615) := by
  apply (Nat.pow_le_pow_left (Nat.lt_two_pow_self.le : h ≤ 2 ^ h) _).trans
  rw [← pow_mul,mul_left_comm h 1212,← pow_succ']

/-- The ceiling logarithm of the packing coefficient controls the rank. -/
theorem packing_exponent (K : ℝ) :
    Nat.clog 2 (packingCount K) ≤ (max 2 ⌈K⌉₊)^97000 := by
  let k := max 2 ⌈K⌉₊
  have hk : 2 ≤ k := le_max_left _ _
  have small : 1212 ≤ k ^ 11 :=
    (show 1212 ≤ (2:ℕ)^11 by decide).trans (Nat.pow_le_pow_left hk _)
  apply (Nat.clog_le_of_le_pow ((packingCount_le K).trans (log_cells _))).trans
  apply (Nat.mul_le_mul_right _ small).trans
  rw [H,← pow_mul,← pow_add]
  apply pow_le_pow_right₀ (show 1 ≤ k by omega)
  decide

end BGT.Local.Paths
