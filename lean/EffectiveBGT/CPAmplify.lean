module
public import EffectiveBGT.CPTransform
public import EffectiveBGT.CPSamplePower

@[expose] public noncomputable section
/-! Average all subproducts of independent translation errors.
This charges just one factor |A|/|U| for all the blocks together. -/
namespace BGT.CP
open Classical Finset
open scoped BigOperators Pointwise

variable {G : Type} [Group G] [DecidableEq G] {A U : Finset G} {q m n : ℕ}

def cost (U : Finset G) {q : ℕ} :
    (m : ℕ) → Tuple ↥U m q → Finset G → (G → ℝ) → ℝ
  | 0, _, B, f => mass B f
  | m+1, x, B, f =>
    cost U m (fun j => x j.succ) B f +
    q * cost U m (fun j => x j.succ) (B*U) (diff B U f (x 0))

theorem cost_nn (x : Tuple ↥U m q) (B : Finset G) (f : G → ℝ) :
    0 ≤ cost U m x B f := by
  induction m generalizing B f with
  | zero => exact sum_nonneg (fun _ _ => sq_nonneg _)
  | succ m ih => rw [cost]; exact add_nonneg (ih ..) (mul_nonneg (by positivity) (ih ..))

theorem cost_avg (ne : U.Nonempty) (hq : 0 < q) (m : ℕ) (B : Finset G) (f : G → ℝ) :
    (𝔼 x : Tuple ↥U m q, cost U m x B f) ≤ 2^m * mass B f := by
  have : Nonempty ↥U := ⟨⟨_,ne.choose_spec⟩⟩
  induction m generalizing B f with
  | zero => simp [cost]
  | succ m ih =>
    let e : (Fin q → ↥U) × (Tuple ↥U m q) ≃ Tuple ↥U (m+1) q :=
      Fin.consEquiv (fun _ : Fin (m+1) => Fin q → ↥U)
    rw [← Fintype.expect_equiv e (fun x => cost U (m+1) (e x) B f) _ (fun _ => rfl),
      avg_pair]
    have eq (x : Fin q → ↥U) (y : Tuple ↥U m q) :
        cost U (m+1) (e (x,y)) B f =
          cost U m y B f + q * cost U m y (B*U) (diff B U f x) := by
      simp only [cost,e,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
    simp only [eq,expect_add_distrib,← mul_expect,expect_const univ_nonempty]
    rw [pow_succ',mul_assoc,two_mul]
    apply add_le_add (ih _ _)
    apply le_trans (mul_le_mul_of_nonneg_left
      (expect_le_expect (s := univ) (fun x _ => ih (B*U) (diff B U f x))) (by positivity))
    rw [← mul_expect,mul_left_comm]
    have p : 0 < (q:ℝ) := by exact_mod_cast hq
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mul_comm,← le_div_iff₀ p]
    exact avg_mass ne hq (Finset.Subset.refl _) f

def good (U : Finset G) (m q : ℕ) :=
  univ.filter fun x : Tuple ↥U m q => cost U m x U (fun _ => 1) ≤ 2^(m+1)*U.card

theorem good_many (ne : U.Nonempty) (hq : 0 < q) (m : ℕ) :
    Fintype.card (Tuple ↥U m q) ≤ 2*(good U m q).card := by
  have p := card_pos.mpr ne
  apply half_good _ (by positivity) (fun _ => cost_nn ..)
  apply (cost_avg ne hq m ..).trans
  simp [mass,pow_succ]
  linarith

namespace Spectrum
variable (S : Spectrum A U)

def product (i : S.I) (x : Tuple ↥U m q) :=
  ∏ j, (1 + (q:ℝ) * ‖S.deviation i (x j)‖^2)

theorem product_bound (one : (1:G) ∈ A) (sub : U ⊆ A)
    (i : S.I) (x : Tuple ↥U m q) (B : Finset G) (f : G → ℝ) (hb : B ⊆ A^n) :
    ‖S.coeff B f i‖^2 * S.product i x ≤ ((A^(n+m)).card:ℝ) * cost U m x B f := by
  induction m generalizing n B f with
  | zero =>
    simp only [product,Fin.prod_univ_zero,mul_one,Nat.add_zero,cost]
    exact (S.coeff_le B f i).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast card_le_card hb) (sum_nonneg (by intros; positivity)))
  | succ m ih =>
    let y : Tuple ↥U m q := fun j => x j.succ
    have l := ih y B f (hb.trans (pow_subset_pow_right one (Nat.le_succ n)))
    have r := ih y (B*U) (diff B U f (x 0))
      (show B*U ⊆ A^(n+1) by rw [pow_succ]; exact mul_subset_mul hb sub)
    rw [S.coeff_diff (fun _ h => S.member (hb h)) sub (Finset.Subset.refl _) f i,
      norm_mul,_root_.mul_pow] at r
    have eq : S.product i x =
        (1 + (q:ℝ)*‖S.deviation i (x 0)‖^2)*S.product i y := Fin.prod_univ_succ _
    rw [eq,cost,show n+(m+1) = n+1+m by omega]
    change _ ≤ _ * (cost U m y B f + q*cost U m y (B*U) (diff B U f (x 0)))
    linarith only [l,mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α := ℝ) q)]

theorem product_good (one : (1:G) ∈ A) (sub : U ⊆ A) (ne : U.Nonempty)
    {k : ℕ} (sz : A.card ≤ 2^m * U.card)
    (growth : (A^(m+1)).card ≤ k^m * A.card)
    (i : S.I) {x : Tuple ↥U m q} (hx : x ∈ good U m q) :
    S.product i x ≤ 8*(4*k:ℝ)^m := by
  have e : S.coeff U (fun _ => 1) i = S.avg i * (U.card:ℂ) := by
    have p : (U.card:ℂ) ≠ 0 := by exact_mod_cast (card_pos.mpr ne).ne'
    rw [avg,mean_subtype U (S.char i),expect_eq_sum_div_card,div_mul_cancel₀ _ p]
    simp [coeff]
  have h := S.product_bound one sub i x U (fun _ => 1) (by rwa [pow_one])
  rw [e,norm_mul,Complex.norm_natCast,add_comm 1] at h
  have g : ((A^(m+1)).card:ℝ) ≤ k^m * (2^m*(U.card:ℝ)) := by
    exact_mod_cast growth.trans (Nat.mul_le_mul_left _ sz)
  have p : 0 < (U.card:ℝ) := by exact_mod_cast card_pos.mpr ne
  apply le_of_mul_le_mul_left _ (show 0 < ((1/2:ℝ)*U.card)^2 by positivity)
  have nn : 0 ≤ S.product i x := prod_nonneg (by intros; positivity)
  apply (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (S.avg_large ne i) p.le) 2)
    nn).trans
  apply h.trans
  apply (mul_le_mul g (mem_filter.mp hx).2 (cost_nn ..) (by positivity)).trans
  rw [pow_succ,_root_.mul_pow 4,show (4:ℝ) = 2*2 by norm_num,_root_.mul_pow (2:ℝ) 2 m]
  exact le_of_eq (by ring)

end Spectrum
end BGT.CP
