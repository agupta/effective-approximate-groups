module

public import FiniteLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Entropic Ruzsa distance in an arbitrary finite group

The product law uses independent copies and the quotient `x * y⁻¹`.
The key pointwise inequality uses `(x / y) * (y / u) = x / u`. It needs
no interchange of factors.
-/

@[expose] public section
noncomputable section

namespace BGT.Law
variable {G : Type*} [Group G] [Fintype G]

/-- Distribution of the right quotient of two independent samples. -/
def rdiv (P Q : Law G) : Law G where
  mass z := ∑ y, P (z * y) * Q y
  nonneg z := Finset.sum_nonneg fun y _ => mul_nonneg (P.nonneg _) (Q.nonneg _)
  total := by
    rw [Finset.sum_comm]
    have he (y : G) : ∑ z, P (z * y) = 1 := (Equiv.sum_comp (Equiv.mulRight y) P).trans P.total
    simp only [← Finset.sum_mul, he, one_mul, Q.total]

/-- Entropic Ruzsa distance using right quotients. -/
def dist (P Q : Law G) : ℝ := (P.rdiv Q).entropy - (P.entropy + Q.entropy) / 2

/-- Average code length against `R` for a translate of the inverse law of `Q`. -/
def score (R Q : Law G) (x : G) : ℝ := Q.avg fun u => R.info (x / u)

omit [Group G] in
theorem exists_pos (P : Law G) : ∃ x, 0 < P x := by
  by_contra! h
  have he : ∑ x, P x ≤ 0 := Finset.sum_nonpos (fun x _ => h x)
  rw [P.total] at he
  exact one_pos.not_ge he

theorem rdiv_apply (P Q : Law G) (z : G) : P.rdiv Q z = ∑ y, P (z * y) * Q y := rfl

theorem rdiv_pos {P Q : Law G} {x y : G} (hx : 0 < P x) (hy : 0 < Q y) :
    0 < P.rdiv Q (x / y) := by
  rw [rdiv_apply]
  apply lt_of_lt_of_le _ (Finset.single_le_sum (fun z _ =>
    mul_nonneg (P.nonneg _) (Q.nonneg _)) (Finset.mem_univ y))
  rw [div_mul_cancel]
  exact mul_pos hx hy

theorem rdiv_support {P Q : Law G} {z : G} (hz : 0 < P.rdiv Q z) :
    ∃ x, 0 < P x ∧ ∃ y, 0 < Q y ∧ x / y = z := by
  have h : ∃ y, 0 < P (z * y) * Q y := by
    by_contra! hh
    exact hz.not_ge (Finset.sum_nonpos fun y _ => hh y)
  obtain ⟨y, hy⟩ := h
  exact ⟨z * y, pos_of_mul_pos_left hy (Q.nonneg _), y,
    pos_of_mul_pos_right hy (P.nonneg _), mul_div_cancel_right _ _⟩

theorem rdiv_swap (P Q : Law G) (z : G) : P.rdiv Q z = Q.rdiv P z⁻¹ := by
  rw [rdiv_apply, rdiv_apply]
  apply Fintype.sum_equiv (Equiv.mulLeft z)
  intro x
  change P (z * x) * Q x = Q (z⁻¹ * (z * x)) * P (z * x)
  rw [inv_mul_cancel_left, mul_comm]

theorem rdiv_entropy_swap (P Q : Law G) : (P.rdiv Q).entropy = (Q.rdiv P).entropy := by
  unfold entropy avg info
  apply Fintype.sum_equiv (Equiv.inv G)
  intro z
  rw [rdiv_swap]
  rfl

theorem dist_comm (P Q : Law G) : P.dist Q = Q.dist P := by
  rw [dist, dist, rdiv_entropy_swap, add_comm]

theorem rdiv_avg (P Q : Law G) (f : G → ℝ) :
    (P.rdiv Q).avg f = P.avg (fun x => Q.avg (fun y => f (x / y))) := by
  rw [avg_comm P Q (fun x y => f (x / y))]
  unfold avg
  simp only [rdiv_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Fintype.sum_equiv (Equiv.mulRight y)
  intro z
  change P (z * y) * Q y * f z = Q y * (P (z * y) * f (z * y / y))
  rw [mul_div_cancel_right, mul_assoc, mul_left_comm]

theorem rdiv_entropy (P Q : Law G) : (P.rdiv Q).entropy = P.avg ((P.rdiv Q).score Q) :=
  rdiv_avg _ _ _

theorem score_lower (R Q : Law G) (x : G) (h : ∀ u, 0 < Q u → 0 < R (x / u)) :
    Q.entropy ≤ R.score Q x := by
  have he : ∑ u, R (x / u) = 1 := ((Equiv.divLeft x).sum_comp R).trans R.total
  have hg := Q.gibbs (fun u => R (x / u)) (fun _ => R.nonneg _) h
  rw [he, add_sub_cancel_right] at hg
  exact hg

theorem entropy_right (P Q : Law G) : Q.entropy ≤ (P.rdiv Q).entropy := by
  rw [rdiv_entropy]
  exact P.le_avg fun x hx => score_lower _ _ x (fun _ => rdiv_pos hx)

theorem entropy_left (P Q : Law G) : P.entropy ≤ (P.rdiv Q).entropy :=
  (entropy_right Q P).trans_eq (rdiv_entropy_swap Q P)

theorem dist_nonneg (P Q : Law G) : 0 ≤ P.dist Q := by
  unfold dist
  linarith only [entropy_left P Q, entropy_right P Q]

theorem entropy_gap_left (P Q : Law G) :
    (P.rdiv Q).entropy - P.entropy ≤ 2 * P.dist Q := by
  unfold dist
  linarith only [entropy_right P Q]

theorem entropy_gap_right (P Q : Law G) :
    (P.rdiv Q).entropy - Q.entropy ≤ 2 * P.dist Q := by
  unfold dist
  linarith only [entropy_left P Q]

theorem entropy_rdiv_le (P Q R : Law G)
    (h : ∀ x, 0 < P x → ∀ y, 0 < Q y → 0 < R (x / y)) :
    (P.rdiv Q).entropy ≤ P.avg (R.score Q) := by
  have hh : ∀ z, 0 < P.rdiv Q z → 0 < R z := by
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := rdiv_support hz
    exact h x hx y hy
  exact ((P.rdiv Q).compare R hh).trans_eq (rdiv_avg _ _ _)

omit [Fintype G] in
theorem common_quotient (x y u : G) : x / y * (y / u) = x / u := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel_right]

/-- Match two translated laws using the same sample from `Q`. -/
theorem pointwise (R T Q : Law G) (x y : G)
    (hR : ∀ u, 0 < Q u → 0 < R (x / u))
    (hT : ∀ u, 0 < Q u → 0 < T (y / u)) :
    (R.rdiv T).info (x / y) ≤ R.score Q x + T.score Q y - Q.entropy := by
  let v := R.rdiv T (x / y)
  have hv : 0 < v := by
    obtain ⟨u, hu⟩ := Q.exists_pos
    have := rdiv_pos (hR u hu) (hT u hu)
    rwa [div_div_div_cancel_right] at this
  let w (u : G) := R (x / u) * T (y / u) / v
  have hw (u : G) : 0 ≤ w u := div_nonneg (mul_nonneg (R.nonneg _) (T.nonneg _)) hv.le
  have hs : ∑ u, w u = 1 := by
    have he : ∑ u, R (x / u) * T (y / u) = v := by
      unfold v
      rw [rdiv_apply]
      apply Fintype.sum_equiv (Equiv.divLeft y)
      intro u
      rw [Equiv.divLeft_apply, common_quotient]
    unfold w
    simp only [div_eq_mul_inv (R _ * T _), ← Finset.sum_mul, he, mul_inv_cancel₀ hv.ne']
  have hg := Q.gibbs w hw (fun u hu => div_pos (mul_pos (hR u hu) (hT u hu)) hv)
  rw [hs, add_sub_cancel_right] at hg
  have he : Q.avg (fun u => -Real.log (w u)) =
      R.score Q x + T.score Q y - (R.rdiv T).info (x / y) := by
    unfold score
    rw [← avg_add, ← Q.avg_const ((R.rdiv T).info _), ← avg_sub]
    apply avg_congr
    intro u hu
    have hr := hR u hu
    have ht := hT u hu
    change -Real.log (R (x / u) * T (y / u) / v) =
      -Real.log (R (x / u)) + -Real.log (T (y / u)) - -Real.log v
    rw [Real.log_div (mul_pos hr ht).ne' hv.ne', Real.log_mul hr.ne' ht.ne']
    ring
  linarith only [hg, he]

/-- Entropy triangle inequality with the middle variable on the right
in both quotient laws. -/
theorem entropy_triangle (P Q S : Law G) :
    (P.rdiv S).entropy ≤ (P.rdiv Q).entropy + (S.rdiv Q).entropy - Q.entropy := by
  let R := P.rdiv Q
  let T := S.rdiv Q
  have h (x : G) (hx : 0 < P x) (y : G) (hy : 0 < S y) :
      0 < R.rdiv T (x / y) := by
    obtain ⟨u, hu⟩ := Q.exists_pos
    have := rdiv_pos (rdiv_pos hx hu) (rdiv_pos hy hu)
    rwa [div_div_div_cancel_right] at this
  apply (entropy_rdiv_le P S (R.rdiv T) h).trans
  calc
    _ ≤ P.avg (fun x => S.avg (fun y => R.score Q x + T.score Q y - Q.entropy)) := by
      apply P.avg_mono
      intro x hx
      exact S.avg_mono fun y hy => pointwise R T Q x y (fun _ => rdiv_pos hx) (fun _ => rdiv_pos hy)
    _ = _ := by
      simp only [avg_sub, avg_add, avg_const]
      rw [rdiv_entropy P Q, rdiv_entropy S Q]

theorem dist_triangle (P Q S : Law G) : P.dist S ≤ P.dist Q + S.dist Q := by
  unfold dist
  linarith only [entropy_triangle P Q S]

end BGT.Law
