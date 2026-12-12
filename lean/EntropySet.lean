module

public import FiniteRuzsa
public import Mathlib.Algebra.Group.Pointwise.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From arbitrary probability laws to a set with small right differences

The selection by information cost follows Green, Manners and Tao,
*Sumsets and entropy revisited*, Lemma 3.1. We use Gibbs' inequality
also for the cardinality bound, so no change of order or commutativity
is needed in passing from the law to a difference set.
-/

@[expose] public section
noncomputable section

namespace BGT.Law
open scoped Pointwise

variable {X G : Type*} [Group G] [Fintype G]

open Classical in
def flag (S : Set X) (x : X) : ℝ := if x ∈ S then 1 else 0

theorem flag_in {S : Set X} {x : X} (hx : x ∈ S) : flag S x = 1 := by
  classical
  exact if_pos hx

theorem flag_out {S : Set X} {x : X} (hx : x ∉ S) : flag S x = 0 := by
  classical
  exact if_neg hx

/-- The selected support points have uniformly bounded code length. -/
def good (P Q : Law G) : Set G :=
  {x | 0 < P x ∧ (P.rdiv Q).score Q x ≤ Q.entropy + 4 * P.dist Q}

theorem good_mass (P Q : Law G) : 1/2 ≤ P.avg (flag (P.good Q)) := by
  let R := P.rdiv Q
  let S := P.good Q
  have hmin (x : G) (hx : 0 < P x) : Q.entropy ≤ R.score Q x :=
    score_lower _ _ _ (fun _ => rdiv_pos hx)
  rcases (dist_nonneg P Q).eq_or_lt with he|hd
  · have hs : P.avg (fun x => R.score Q x - Q.entropy) = 0 := by
      rw [avg_sub, avg_const, show P.avg (R.score Q) = R.entropy from (rdiv_entropy P Q).symm]
      unfold R
      linarith only [entropy_gap_right P Q, entropy_right P Q, he]
    have hn (x : G) (_ : x ∈ Finset.univ) : 0 ≤ P x * (R.score Q x - Q.entropy) := by
      rcases (P.nonneg x).eq_or_lt with hx|hx
      · rw [← hx, zero_mul]
      exact mul_nonneg hx.le (sub_nonneg.mpr (hmin x hx))
    have ha := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hs
    have hu : P.avg (flag S) = 1 := by
      apply Eq.trans _ (P.avg_const 1)
      apply avg_congr
      intro x hx
      have hh := (mul_eq_zero.mp (ha x (Finset.mem_univ _))).resolve_left hx.ne'
      apply flag_in
      refine ⟨hx, ?_⟩
      change R.score Q x ≤ _
      linarith
    change 1/2 ≤ P.avg (flag S)
    linarith
  · have hh : P.avg (fun x => Q.entropy + 4 * P.dist Q - flag S x * (4 * P.dist Q)) ≤
        P.avg (R.score Q) := by
      apply avg_mono
      intro x hx
      by_cases hg : x ∈ S
      · rw [flag_in hg, one_mul, add_sub_cancel_right]
        exact hmin x hx
      rw [flag_out hg, zero_mul, sub_zero]
      exact le_of_not_ge (fun hh => hg ⟨hx, hh⟩)
    rw [avg_sub, avg_const, avg_mul,
      show P.avg (R.score Q) = (P.rdiv Q).entropy from (rdiv_entropy P Q).symm] at hh
    change 1/2 ≤ P.avg (flag S)
    nlinarith only [hh, entropy_gap_right P Q, hd]

theorem good_nonempty (P Q : Law G) : (P.good Q).Nonempty := by
  by_contra hn
  have hh : P.avg (flag (P.good Q)) = 0 :=
    (P.avg_congr (g := fun _ => 0) fun x _ => flag_out (fun h => hn ⟨x, h⟩)).trans
      (P.avg_const 0)
  linarith only [P.good_mass Q, hh]

/-- Compare the original law to uniform weights on `S` and a translated
reference law off `S`. The comparison weights have mass at most two. -/
theorem patch_bound (P Q : Law G) (S : Set G) (hS : S.Nonempty) :
    P.entropy ≤ (P.rdiv Q).entropy + P.avg (flag S) *
      (Real.log (Nat.card S) - Q.entropy) + 1 := by
  classical
  let R := P.rdiv Q
  let U := uniform S hS
  let w (y x : G) := if x ∈ S then U x else R (x / y)
  have hc (y : G) (hy : 0 < Q y) :
      P.entropy ≤ P.avg (fun x => -Real.log (w y x)) + 1 := by
    have hn (x : G) : 0 ≤ w y x := by unfold w; split; exact U.nonneg _; exact R.nonneg _
    have hp (x : G) (hx : 0 < P x) : 0 < w y x := by
      by_cases hs : x ∈ S
      · unfold w
        rw [if_pos hs]
        exact (uniform_pos _ _).mpr hs
      unfold w
      rw [if_neg hs]
      exact rdiv_pos hx hy
    have hsum : ∑ x, w y x ≤ 2 := by
      have hh : ∑ x, w y x ≤ ∑ x, (U x + R (x / y)) := by
        apply Finset.sum_le_sum
        intro x _
        unfold w
        split
        · exact le_add_of_nonneg_right (R.nonneg _)
        · exact le_add_of_nonneg_left (U.nonneg _)
      have hr : ∑ x, R (x / y) = 1 := by
        simp only [div_eq_mul_inv]
        exact (Equiv.sum_comp (Equiv.mulRight y⁻¹) R).trans R.total
      rw [Finset.sum_add_distrib, U.total, hr] at hh
      linarith only [hh]
    linarith only [hsum, P.gibbs (w y) hn hp]
  have hi := Q.le_avg (f := fun y => P.avg (fun x => -Real.log (w y x)) + 1) hc
  rw [avg_add, avg_const, avg_comm Q P (fun y x => -Real.log (w y x))] at hi
  apply hi.trans
  rw [rdiv_entropy, ← avg_mul, ← avg_add]
  apply add_le_add_left
  apply avg_mono
  intro x hx
  by_cases hs : x ∈ S
  · have he : Q.avg (fun y => -Real.log (w y x)) = Real.log (Nat.card S) := by
      simp only [w, if_pos hs, avg_const]
      exact uniform_info S hS hs
    rw [he, flag_in hs, one_mul]
    linarith only [score_lower (P.rdiv Q) Q x (fun _ => rdiv_pos hx)]
  · rw [flag_out hs, zero_mul, add_zero]
    simp only [w, if_neg hs]
    exact le_rfl

theorem good_card (P Q : Law G) :
    Q.entropy - 4 * P.dist Q - 2 ≤ Real.log (Nat.card (P.good Q)) := by
  have hh := P.patch_bound Q _ (P.good_nonempty Q)
  have hp := P.good_mass Q
  have hd := P.dist_nonneg Q
  by_contra! h
  have hl : Real.log (Nat.card (P.good Q)) - Q.entropy < 0 := by linarith
  have hm := mul_le_mul_of_nonpos_right hp hl.le
  linarith only [hm, hh, entropy_gap_left P Q, h]

theorem good_distance (P Q : Law G) :
    (uniform (P.good Q) (P.good_nonempty Q)).dist Q ≤ 6 * P.dist Q + 1 := by
  let S := P.good Q
  let U := uniform S (P.good_nonempty Q)
  have he : (U.rdiv Q).entropy ≤ Q.entropy + 4 * P.dist Q := by
    apply (entropy_rdiv_le U Q (P.rdiv Q) ?_).trans
    · exact U.avg_le fun _ hx => ((uniform_pos _ _).mp hx).2
    · exact fun _ hx _ hy => rdiv_pos ((uniform_pos _ _).mp hx).1 hy
  have hu : U.entropy = Real.log (Nat.card (P.good Q)) := uniform_entropy _ _
  change (U.rdiv Q).entropy - (U.entropy + Q.entropy) / 2 ≤ _
  linarith only [hu, he, P.good_card Q]

theorem good_difference (P Q : Law G) :
    let S := P.good Q
    Real.log (Nat.card (S * S⁻¹)) ≤ Real.log (Nat.card S) + 12 * P.dist Q + 2 := by
  intro S
  let R := P.rdiv Q
  let V := R.rdiv R
  let U := uniform (S * S⁻¹) ((P.good_nonempty Q).mul (P.good_nonempty Q).inv)
  have h (z : G) (hz : 0 < U z) : 0 < V z ∧ V.info z ≤ Q.entropy + 8 * P.dist Q := by
    obtain ⟨x, hx, y, hy, rfl⟩ := (uniform_pos _ _).mp hz
    have hy' : y⁻¹ ∈ S := Set.mem_inv.mp hy
    dsimp only
    rw [show x * y = x / y⁻¹ by rw [div_eq_mul_inv, inv_inv]]
    constructor
    · obtain ⟨u, hu⟩ := Q.exists_pos
      have hh := rdiv_pos (rdiv_pos hx.1 hu) (rdiv_pos hy'.1 hu)
      rwa [div_div_div_cancel_right] at hh
    · apply (pointwise R R Q x y⁻¹ (fun _ => rdiv_pos hx.1) (fun _ => rdiv_pos hy'.1)).trans
      unfold R
      linarith only [hx.2, hy'.2]
  have hg : U.entropy ≤ Q.entropy + 8 * P.dist Q :=
    (U.compare V fun z hz => (h z hz).1).trans (avg_le _ fun z hz => (h z hz).2)
  unfold U at hg
  rw [uniform_entropy] at hg
  unfold S at *
  linarith only [hg, P.good_card Q]

end BGT.Law
