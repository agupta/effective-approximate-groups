module
public import Gauge

@[expose] public section
noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral Classical

section
variable {b t : ℝ} (big : 4096 ≤ b)
include big

theorem test_cost (ht : 0 ≤ t) (hi : t ≤ 2*(b^30)⁻¹) :
    2*(200*(b^22)⁻¹)^2*b + 8*t^2 ≤ ((b^20)⁻¹)^2 := by
  have hp : 0 < b := by linarith
  have h1 : 1 ≤ b := by linarith
  calc
    _ ≤ 2*(200*(b^22)⁻¹)^2*b + 8*(2*(b^22)⁻¹)^2 := by
      have e := hi.trans (mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hp _)
        (pow_le_pow_right₀ h1 (show 22 ≤ 30 by decide))) (by norm_num))
      gcongr
    _ ≤ _ := by
      field_simp
      have p := mul_le_mul_of_nonneg_right (show 80032 ≤ b^2 by nlinarith) hp.le
      nlinarith [pow_le_pow_right₀ h1 (show 3 ≤ 4 by decide)]

theorem test_small : b*((b^20)⁻¹)^2 < 1 := by
  have hp : 0 < b := by linarith
  field_simp
  exact one_lt_pow₀ (by linarith) (by decide)

theorem run_small : (100*(b^22)⁻¹)^2 ≤ 1/8 := by
  have hp : 0 < b := by linarith
  field_simp
  nlinarith [pow_le_pow_right₀ (show 1 ≤ b by linarith) (show 2 ≤ 44 by decide)]

theorem sharp_cost {j : ℝ} (hj : 0 < j) :
    4*(100*(b^22)⁻¹)^2 + 32*j^2*((4*b*(b^30)^3)^2*(b*(j⁻¹)^2)) ≤
      j^2*((b^120/j)*(b^22)⁻¹)^2 := by
  have hp : 0 < b := by linarith
  have h1 : 1 ≤ b := by linarith
  field_simp
  have e := pow_le_pow_right₀ h1 (show 228 ≤ 240 by decide)
  have f := mul_le_mul_of_nonneg_right big (show 0 ≤ b^227 by positivity)
  have g := le_self_pow₀ h1 (show 227 ≠ 0 by decide)
  linarith

theorem dense_cost {n j d : ℝ} (hn : 0 < n) (ej : j = b^120*n) (ed : d = 5*j*b^20) :
    j * (5*d⁻¹) ≤ (b^20)⁻¹ ∧
    (2*(5*d⁻¹)^2 + 2*(b*(j⁻¹)^2))*(((b^30)⁻¹)⁻¹)^2 ≤ (n⁻¹*(b^22)⁻¹)^2 := by
  have hp : 0 < b := by linarith
  have h1 : 1 ≤ b := by linarith
  have hj : 0 < j := by rw [ej]; positivity
  have hd : 5*d⁻¹ ≤ j⁻¹ := by
    rw [ed]
    field_simp
    exact one_le_pow₀ h1
  constructor
  · rw [ed]
    exact le_of_eq (by field_simp)
  calc
    _ ≤ (2*(j⁻¹)^2 + 2*(b*(j⁻¹)^2))*(((b^30)⁻¹)⁻¹)^2 := by
      have : 0 < d := by rw [ed]; positivity
      gcongr
    _ ≤ _ := by
      rw [ej,inv_inv]
      field_simp
      nlinarith [pow_le_pow_right₀ h1 (show 2 ≤ 136 by decide)]

end

def testLength (K : ℝ) := H K ^ 120
def resolution (K : ℝ) (n : ℕ) := 5 * (testLength K * n) * H K ^ 20
def coverCount (K : ℝ) (n : ℕ) := cellCount (H K) (resolution K n)
def scale (K : ℝ) := ((H K:ℝ)^22)⁻¹

theorem testLength_pos (K : ℝ) : 0 < testLength K := pow_pos (H_pos K) _
theorem scale_pos (K : ℝ) : 0 < scale K := inv_pos.mpr (pow_pos (Nat.cast_pos.mpr (H_pos K)) _)

variable {G : Type} {L : Local G} {A : Finset G} {K : ℝ}

/-- The output of the second spectral cut. The same length function is
used for the power tests and for cells at every finer scale. -/
structure Tests (L : Local G) (A : Finset G) (K : ℝ) where
  q : G → ℝ
  nonneg : ∀ g, 0 ≤ q g
  zero : q L.e = 0
  inv : ∀ {g}, g ∈ L.power A 12 → q (L.inv g) = q g
  add : ∀ {x y z}, x ∈ L.power A 12 → y ∈ L.power A 12 → L.mul x y z → q z ≤ q x + q y
  detect : ∀ {g}, g ∈ L.power A 12 → q g ≤ 200 → g ∈ L.power A 4
  sharp : ∀ {g j}, 0 < j → Run L {x | x ∈ L.power A 4 ∧ q x ≤ 100} g j →
    q g ≤ (testLength K:ℝ)/j
  dense : ∀ n : ℕ, 0 < n → ∃ F ⊆ A, A.card ≤ coverCount K n * F.card ∧
    ∀ s ∈ F, ∀ t ∈ F, ∀ g, L.mul s (L.inv t) g → q g ≤ (n:ℝ)⁻¹

end BGT.Local.Paths
