module
public import EffectiveBGT.CPPadding
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.CategoryTheory.Category.Init

@[expose] public noncomputable section
/-! Coding a concentrated phase vector. The common central arc has one
code. Recording its exceptional coordinates costs strictly less than
one bit per coordinate on average. -/
namespace BGT.CP
open Classical Finset
open scoped BigOperators Pointwise

variable {G : Type} {U : Finset G}

theorem attain {f : G → ℝ} (ne : U.Nonempty) :
    ∃ x ∈ U, f x ≤ 𝔼 y ∈ U, f y := by
  obtain ⟨x,hx,h⟩ := exists_min_image U f ne
  exact ⟨x,hx,le_expect ne h⟩

theorem most (f : G → ℝ) {v : ℝ} (hv : 0 < v)
    (nn : ∀ x, 0 ≤ f x) (bd : (𝔼 x ∈ U, f x) ≤ v/2) :
    U.card ≤ 2 * (U.filter fun x => f x ≤ v).card := by
  let S := U.filter fun x => f x ≤ v
  let T := U \ S
  have l : (T.card:ℝ)*v ≤ ∑ x ∈ U, f x := by
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show T ⊆ U from sdiff_subset) (fun x _ _ => nn x))
    exact sum_le_sum (fun x hx => le_of_not_ge (by
      intro h; exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩)))
  by_cases n : U.card = 0
  · omega
  rw [expect_eq_sum_div_card,div_le_iff₀ (by positivity)] at bd
  have b : 2 * T.card ≤ U.card := by
    have e : 2 * (T.card:ℝ) ≤ U.card := by
      apply le_of_mul_le_mul_right _ hv
      linarith
    exact_mod_cast e
  have e : T.card = U.card - S.card := card_sdiff_of_subset (filter_subset ..)
  change U.card ≤ 2*S.card
  omega

abbrev Letter := Option (Fin 9)

def weight (c : Letter) := if c = none then 64 else 1

def encode (a : ℝ) (h : |a| ≤ 4) : Letter :=
  if |a| ≤ 1/2 then none else some (Spectral.bin 4 1 a (by simpa using h))

theorem same_word {a b : ℝ} {ha : |a| ≤ 4} {hb : |b| ≤ 4}
    (eq : encode a ha = encode b hb) : |a-b| ≤ 1 := by
  unfold encode at eq
  split_ifs at eq with h j
  · exact (abs_sub ..).trans (by linarith)
  simpa using Spectral.bin_dist (by decide : 0 < 1) (Option.some.inj eq)

variable {d n : ℕ}

theorem weight_sum (n : ℕ) :
    (∑ w : Fin n → Letter, ∏ i, weight (w i)) = 73^n := by
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Letter) (fun _ => weight)]
  simp [Fintype.sum_option,weight]

theorem weight_bound (x : Vec (16*d)) (h : ∀ i, |x i| ≤ 4)
    (good : (∑ i, x i ^ 2) ≤ (d:ℝ)/4) :
    64^(15*d) ≤ ∏ i, weight (encode (x i) (h i)) := by
  let B := univ.filter (fun i => ¬ |x i| ≤ 1/2)
  have bd : B.card ≤ d := by
    have l : (B.card:ℝ)*(1/4) ≤ ∑ i, x i ^ 2 := by
      rw [← nsmul_eq_mul,← sum_const]
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ B) (by intros; positivity))
      apply sum_le_sum
      intro i hi
      have a := lt_of_not_ge (mem_filter.mp hi).2
      nlinarith [sq_abs (x i)]
    exact_mod_cast (show (B.card:ℝ) ≤ d by linarith)
  have count := card_filter_add_card_filter_not (s := univ) (fun i => |x i| ≤ 1/2)
  rw [card_univ,Fintype.card_fin] at count
  have eq (i) : weight (encode (x i) (h i)) = if |x i| ≤ 1/2 then 64 else 1 := by
    unfold encode
    split <;> simp [weight]
  simp_rw [eq]
  rw [← prod_filter,prod_const]
  apply Nat.pow_le_pow_right (by decide)
  unfold B at bd
  omega

theorem inexpensive (hd : 0 < d) (ne : U.Nonempty) (b : G → Vec (16*d))
    (bound : ∀ x i, |b x i| ≤ 4) (avg : ∀ i, (𝔼 x ∈ U, b x i ^ 2) ≤ 4/1000) :
    ∃ X ⊆ U, U.card ≤ 2*2^(10*d)*X.card ∧
      ∀ x ∈ X, ∀ y ∈ X, ∀ i, |b x i - b y i| ≤ 1 := by
  let C (x : G) (i : Fin (16*d)) := encode (b x i) (bound x i)
  let W (w : Fin (16*d) → Letter) := ∏ i, weight (w i)
  let F (w) := U.filter fun x => C x = w
  let f (x : G) := ∑ i, b x i ^ 2
  let V := U.filter fun x => f x ≤ (d:ℝ)/4
  have bd : (𝔼 x ∈ U, f x) ≤ ((d:ℝ)/4)/2 := by
    unfold f
    rw [expect_sum_comm]
    apply (sum_le_sum (s := univ) (fun i _ => avg i)).trans
    simp
    linarith
  have v : U.card ≤ 2*V.card := most _ (by positivity) (by intros; unfold f; positivity) bd
  obtain ⟨w,_,max⟩ := exists_max_image univ (fun w => (F w).card)
    ⟨C ne.choose,mem_univ _⟩
  have l : V.card * 64^(15*d) ≤ (F w).card * (73^(16*d)) := by
    calc
      _ = ∑ _ ∈ V, 64^(15*d) := by simp
      _ ≤ ∑ x ∈ V, W (C x) :=
        sum_le_sum (fun x hx => weight_bound _ (bound x) (mem_filter.mp hx).2)
      _ ≤ ∑ x ∈ U, W (C x) := sum_le_sum_of_subset (filter_subset ..)
      _ = ∑ y, (F y).card * W y := by
        rw [← sum_fiberwise U C]
        apply sum_congr rfl
        intro y _
        rw [show (F y).card * W y = ∑ _ ∈ F y, W y by simp]
        exact sum_congr rfl fun x hx => congrArg W (mem_filter.mp hx).2
      _ ≤ ∑ y, (F w).card * W y :=
        sum_le_sum fun y hy => Nat.mul_le_mul_right _ (max _ hy)
      _ = _ := by rw [← Finset.mul_sum,weight_sum]
  have z : 73^(16*d) ≤ 64^(15*d)*2^(10*d) := by
    rw [pow_mul,pow_mul,pow_mul,← _root_.mul_pow]
    exact Nat.pow_le_pow_left (by decide) d
  have size : V.card ≤ 2^(10*d)*(F w).card := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 64^(15*d) by positivity)
    exact l.trans ((Nat.mul_le_mul_left _ z).trans_eq (by ring))
  refine ⟨F w,filter_subset ..,v.trans ((Nat.mul_le_mul_left _ size).trans_eq
    (mul_assoc ..).symm),?_⟩
  intro x hx y hy i
  exact same_word (ha := bound x i) (hb := bound y i)
    (congrFun ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) i)

end BGT.CP
