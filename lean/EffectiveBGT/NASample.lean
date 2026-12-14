module
public import EffectiveBGT.NASignal
public import EffectiveBGT.CPOrbit
public import Mathlib.CategoryTheory.Category.Basic

@[expose] public noncomputable section
/-! Multiplicative sampling for the smoothed signal. The sampling
cost is independent of the degree of smoothing. -/
namespace BGT.NA.Cutoff
open Classical Finset CP
open scoped BigOperators Pointwise

variable {G : Type} [Group G] [DecidableEq G] {D E : Finset G}
  {m k : ℕ} (C : Cutoff D E m)

abbrev Samples (D : Finset G) (k : ℕ) := Tuple ↥D (blocks k) (width (blocks k))

def err (k : ℕ) (a : Samples D k) :=
  ∑ x ∈ D^4, (estimate (C.hit x) a - C.f k x)^2

theorem err_le (k : ℕ) (a : Samples D k) (X : Finset G) (s : G) :
    ∑ x ∈ X, (estimate (C.hit (x*s)) a - C.f k (x*s))^2 ≤ C.err k a := by
  apply sum_local (S := D^4) (f := fun x => (estimate (C.hit x) a - C.f k x)^2)
    (fun _ => sq_nonneg _) _ X (fun x => x*s) (fun _ _ h => mul_right_cancel h)
  intro x hx
  simp [estimate,C.hit_zero hx,C.f_zero k hx,zero_pow (blocks_pos k).ne']

theorem many (one : (1:G) ∈ D) (sym : ∀ a ∈ D, a⁻¹ ∈ D)
    (growth : (D^4).card ≤ k*D.card) :
    Fintype.card (Samples D k) ≤
      2 * (univ.filter fun a => C.err k a ≤ C.energy k/10000000).card := by
  have : Nonempty ↥D := ⟨⟨1,one⟩⟩
  have b := C.lower one sym k
  have p := C.positive one sym k
  apply half_good _ (by positivity) (fun _ => sum_nonneg (fun _ _ => sq_nonneg _))
  rw [expect_sum_comm]
  refine (sum_le_sum (fun x _ => power_variance (blocks_pos k) rfl (C.hit x) (C.mean x)
    rfl (C.hit_sq x))).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have up : ∑ x ∈ D^4, C.mean x ≤ k*(D.card:ℝ) := by
    apply (sum_le_sum (s := D^4) (fun x _ => C.mean_le one x)).trans
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast growth
  have d := (mul_le_mul_of_nonneg_left up (by positivity : 0 ≤ (1/2:ℝ)^(blocks k)))
  rw [← mul_assoc] at d
  have c := d.trans (mul_le_mul (blocks_bound k) b (by positivity) (by norm_num))
  change 1/1000000000 * C.energy k + _ ≤ _
  linarith

theorem sample (one : (1:G) ∈ D) (sym : ∀ a ∈ D, a⁻¹ ∈ D)
    (growth : (D^4).card ≤ k*D.card) :
    ∃ U ⊆ D, U.Nonempty ∧ D.card ≤ shrink k * U.card ∧
      ∀ s ∈ U, ∀ t ∈ U, ∀ X, C.sep k X s t ≤ C.energy k/1000000 := by
  have dbl := (card_le_card (pow_subset_pow_right one (by decide : 2 ≤ 4))).trans growth
  obtain ⟨U,sub,sz,same⟩ := orbit one sym dbl (univ.filter fun a =>
    C.err k a ≤ C.energy k/10000000) (C.many one sym growth)
  have ne := card_pos.mp (Nat.pos_of_mul_pos_left
    ((card_pos.mpr (show D.Nonempty from ⟨1,one⟩)).trans_le sz))
  refine ⟨U,sub,ne,sz,?_⟩
  intro s hs t ht X
  obtain ⟨a,ma,b,mb,e⟩ := same s hs t ht
  have eq (x : G) : estimate (C.hit (x*s)) a = estimate (C.hit (x*t)) b := by
    apply prod_congr rfl
    intro i _
    apply expect_congr rfl
    intro j _
    have w := congrArg Inv.inv (e i j)
    simp only [mul_inv_rev,inv_inv] at w
    rw [hit,hit,mul_assoc,mul_assoc,w]
  have bound : C.sep k X s t ≤ 2*C.err k a + 2*C.err k b := by
    apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left (C.err_le k a X s)
      (by norm_num : (0:ℝ) ≤ 2)) (mul_le_mul_of_nonneg_left (C.err_le k b X t)
      (by norm_num : (0:ℝ) ≤ 2)))
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro x _
    rw [eq]
    nlinarith [sq_nonneg (2*estimate (C.hit (x*t)) b - C.f k (x*s) - C.f k (x*t))]
  linarith [(mem_filter.mp ma).2,(mem_filter.mp mb).2,C.positive one sym k]

end BGT.NA.Cutoff
