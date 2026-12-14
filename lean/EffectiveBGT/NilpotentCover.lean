module

public import EffectiveBGT.PowerCover
public import EffectiveBGT.TopSection

/-!
# The polynomial covering induction for all nilpotency classes

The abelian input is needed for the centre and the base case. The inductive
hypothesis is used first on the quotient by the centre and then on a section.
The cost of passing to the section depends on the class only through the
previous covering bound.
-/

@[expose] public noncomputable section

namespace BGT.Poly
open Subgroup (center)
open scoped Pointwise IsMulCommutative

universe u

variable {m n k d r : ℕ}

/-- The two uses of the same lower-class theorem, including all power and
cost bookkeeping. -/
theorem PowerCover.step (ih : PowerCover.{u} (r+1) m n k d)
    (hm : 2 ≤ m) (hd : abelianCost m k ≤ d) (hn : 35 ≤ 2 * n + 5) :
    PowerCover.{u} (r+2) m (2 * n + 5) k (m * k * d ^ 26) := by
  intro G _ _ _ hc hexp A h
  have hc' : Group.nilpotencyClass (G ⧸ center G) ≤ r+1 := by
    rw [Group.nilpotencyClass_quotient_center]
    omega
  have hi := h.image (modCenter G) (l := n) (by omega)
  obtain ⟨P, hP, hp⟩ := ih _ hc' (exponent_quotient hexp _) _ hi
  have hz := h.slice (center G) (r := 16) (l := 2) (by decide) (by omega)
  obtain ⟨N, hN, hnc⟩ := abelianCover hm (exponent_subgroup hexp (center G)) hz.nonempty
    (hz.doubling le_rfl)
  obtain ⟨H, I, hnormal, hH, hI, hc''⟩ :=
    h.topSection P N ((Subgroup.nilpotencyClass_le P).trans hc') hP hp hN (hnc.trans hd)
  have hs := h.slice H (r := 2) (l := n + 2) le_rfl (by omega)
  have hb := hs.image (QuotientGroup.mk' I) (l := n) le_rfl
  obtain ⟨R, hR, hr⟩ := ih _ hc'' (exponent_quotient (exponent_subgroup hexp H) I) _ hb
  obtain ⟨J, hJ, hj⟩ := h.liftCover (by omega) hexp H I (by omega) hH hI R hR hr
  exact ⟨J, hJ, hj.trans_eq (by ring)⟩

/-- The order of the power to test is `6 * 2^s - 5`. -/
def testLength : ℕ → ℕ
  | 0 => 1
  | s+1 => 2 * testLength s + 5

theorem testLength_eq (s : ℕ) : testLength s + 5 = 6 * 2 ^ s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [testLength, pow_succ, ← mul_assoc, ← ih]
    omega

theorem testLength_mono : Monotone testLength :=
  monotone_nat_of_le_succ (fun i => by change testLength i ≤ 2 * testLength i + 5; omega)

/-- Exact recursive cost before simplification. -/
def nilCost (m k : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => abelianCost m k
  | s+2 => m * k * nilCost m k (s+1) ^ 26

theorem nilCost_ge (hm : 0 < m) (hk : 0 < k) (s : ℕ) :
    abelianCost m k ≤ nilCost m k (s+1) := by
  induction s with
  | zero => exact le_rfl
  | succ s ih =>
    rw [show s + 1 + 1 = s + 2 by rfl, nilCost]
    exact (ih.trans (Nat.le_self_pow (by decide : 26 ≠ 0) _)).trans
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos hm hk))

/-- The power bound for every finite nilpotent group of bounded exponent. -/
theorem nil_power (s : ℕ) (hm : 2 ≤ m) (hk : 0 < k) :
    PowerCover.{u} s m (testLength s) k (nilCost m k s) := by
  induction s with
  | zero =>
    intro G _ _ _ hc _ A h
    have : Subsingleton G := Group.nilpotencyClass_zero_iff_subsingleton.mp (by omega)
    exact ⟨⊥, by rw [Subgroup.card_bot]; exact h.pos, (cosets_le_index _ _).trans (by simp [nilCost])⟩
  | succ s ih =>
    cases s with
    | zero =>
      intro G _ _ _ hc hexp A h
      let := commGroupOfNilpotencyClass hc
      exact abelianCover hm hexp h.nonempty (h.doubling (by decide))
    | succ s =>
      cases s with
      | zero =>
        intro G _ _ _ hc hexp A h
        exact h.classTwo le_rfl hm hexp hc
      | succ s =>
        apply ih.step hm (nilCost_ge (by omega) hk _)
        have h : 19 ≤ testLength (s + 1 + 1) :=
          testLength_mono (by omega : 2 ≤ s + 1 + 1)
        omega

end BGT.Poly
