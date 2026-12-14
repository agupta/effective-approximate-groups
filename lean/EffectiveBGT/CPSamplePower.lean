module
public import EffectiveBGT.CPMoments
public import EffectiveBGT.CPParams
public import Mathlib.Algebra.Order.Ring.Pow

@[expose] public noncomputable section
/-! Multiplicative estimator. The small-mean error is charged to the first
moment, so there is no factor involving the size of the ambient group. -/
namespace BGT.CP
open Classical Finset
open scoped BigOperators


theorem blocks_pos (k : ℕ) : 0 < blocks k := by unfold blocks; omega

theorem blocks_bound (k : ℕ) :
    (1/2:ℝ)^(blocks k) * k ≤ 1/1000000000 := by
  rw [blocks,one_div,inv_pow,pow_add,inv_mul_le_iff₀ (by positivity)]
  have b : (k:ℝ) ≤ 2 ^ Nat.clog 2 k := by exact_mod_cast Nat.le_pow_clog (by decide) k
  linarith [show (0:ℝ) ≤ 2 ^ Nat.clog 2 k by positivity]

variable {m q : ℕ}

theorem inflation (hm : 0 < m) (eq : q = width m) :
    (1+4/(q:ℝ))^m ≤ 1+1/1000000000 := by
  have pq : (10000000000:ℝ)*m = q := by rw [eq,width]; push_cast; rfl
  have p : 0 < (q:ℝ) := pq ▸ (by positivity : 0 < (10000000000:ℝ)*m)
  have w : 4/(q:ℝ) ≤ 1 := (div_le_iff₀ p).mpr (by
    linarith [show (1:ℝ) ≤ m by exact_mod_cast hm])
  have e : (m:ℝ)*(-(4/(q:ℝ))) = -1/2500000000 := by
    field_simp
    linarith
  have b := one_add_mul_le_pow (R := ℝ) (a := -(4/(q:ℝ))) (by linarith) m
  rw [e] at b
  have t := mul_le_mul_of_nonneg_right b (pow_nonneg
    (by positivity : (0:ℝ) ≤ 1+4/q) m)
  rw [← mul_pow] at t
  have z : ((1 + -(4/(q:ℝ))) * (1 + 4/q))^m ≤ 1 :=
    pow_le_one₀ (mul_nonneg (by linarith) (by positivity)) (by nlinarith [sq_nonneg (4/(q:ℝ))])
  linarith

theorem error_power (hm : 0 < m) (eq : q = width m) {h : ℝ} (hn : 0 ≤ h) :
    (h^2+h/(q:ℝ))^m - (h^m)^2 ≤
      (1/1000000000)*(h^m)^2 + (1/2)^m*h := by
  have pw : 4 ≤ q := by rw [eq,width]; omega
  have w : (1:ℝ)/q ≤ 1/4 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast pw)
  rcases le_total (1/4:ℝ) h with hi|lo
  · have u : h^2+h/(q:ℝ) ≤ (1+4/(q:ℝ))*h^2 := by
      rw [add_mul,one_mul,div_mul_eq_mul_div]
      exact add_le_add_right (div_le_div_of_nonneg_right (by nlinarith) (by positivity)) _
    have b := pow_le_pow_left₀ (by positivity) u m
    rw [_root_.mul_pow,pow_right_comm h 2 m] at b
    linarith [mul_le_mul_of_nonneg_right (inflation hm eq) (sq_nonneg (h^m)),
      show (0:ℝ) ≤ (1/2)^m*h by positivity]
  have u : h^2+h/(q:ℝ) ≤ 1/2*h := by
    rw [div_eq_mul_one_div]
    nlinarith [mul_le_mul_of_nonneg_left w hn]
  have b := pow_le_pow_left₀ (by positivity) u m
  rw [_root_.mul_pow] at b
  have e : h^m ≤ h := pow_le_of_le_one hn (by linarith) hm.ne'
  linarith [mul_le_mul_of_nonneg_left e (by positivity : (0:ℝ) ≤ (1/2)^m),sq_nonneg (h^m)]

abbrev Tuple (α : Type) (m q : ℕ) := Fin m → Fin q → α

def estimate {α : Type} (f : α → ℝ) (x : Tuple α m q) :=
  ∏ i, 𝔼 j, f (x i j)

theorem power_variance {α : Type} [Fintype α] [Nonempty α]
    (hm : 0 < m) (eq : q = width m) (f : α → ℝ) (h : ℝ)
    (avg : (𝔼 a, f a) = h) (bound : ∀ a, f a ^ 2 ≤ f a) :
    (𝔼 x : Tuple α m q, (estimate f x - h^m)^2) ≤
      (1/1000000000)*(h^m)^2 + (1/2)^m*h := by
  have hn : 0 ≤ h := by
    rw [← avg]
    exact expect_nonneg (fun a _ => (sq_nonneg _).trans (bound a))
  have hq : 0 < q := by rw [eq,width]; positivity
  have first : (𝔼 x : Tuple α m q, estimate f x) = h^m :=
    (avg_prod m (fun y : Fin q → α => 𝔼 j, f (y j))).trans (by rw [sample_first hq f h avg])
  have sec : (𝔼 x : Tuple α m q, (estimate f x)^2) ≤ (h^2+h/(q:ℝ))^m := by
    simp only [estimate,← prod_pow]
    rw [avg_prod m (fun y : Fin q → α => (𝔼 j, f (y j))^2)]
    exact pow_le_pow_left₀ (expect_nonneg (fun _ _ => sq_nonneg _))
      (sample_second hq f h avg bound) _
  simp only [sub_sq,expect_add_distrib,expect_sub_distrib,← expect_mul,← mul_expect,first,
    expect_const univ_nonempty]
  linarith [error_power hm eq hn]

/-- At least half the sample space has error below the chosen threshold. -/
theorem half_good {α : Type} [Fintype α] (f : α → ℝ) {v : ℝ} (hv : 0 < v)
    (nn : ∀ x, 0 ≤ f x) (bd : (𝔼 x, f x) ≤ v/2) :
    Fintype.card α ≤ 2 * (univ.filter fun x => f x ≤ v).card := by
  let S := univ.filter fun x => f x ≤ v
  let T := univ \ S
  have l : (T.card:ℝ)*v ≤ ∑ x, f x := by
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun x _ _ => nn x))
    exact sum_le_sum (fun x hx => le_of_not_ge (by
      intro h; exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,h⟩)))
  by_cases n : Fintype.card α = 0
  · omega
  rw [Fintype.expect_eq_sum_div_card,div_le_iff₀ (by positivity)] at bd
  have b : 2 * T.card ≤ Fintype.card α := by
    have e : 2 * (T.card:ℝ) ≤ Fintype.card α := by
      apply le_of_mul_le_mul_right _ hv
      linarith
    exact_mod_cast e
  have e : T.card = Fintype.card α - S.card := by rw [show T = univ \ S from rfl, card_sdiff_of_subset (subset_univ _),card_univ]
  change Fintype.card α ≤ 2*S.card
  omega

end BGT.CP
