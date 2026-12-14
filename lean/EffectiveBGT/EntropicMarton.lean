module

public import EffectiveBGT.EntropicStatement
public import EffectiveBGT.EntropyProjection
public import EffectiveBGT.MartonNilpotent

/-!
# Entropic Marton theorem for all fixed nilpotency classes and exponents

Apply the set theorem and the entropy transfer to successively squared
groups. The two projection inequalities on the same subgroup give a
common subgroup for the two laws, with no additive loss.
-/

@[expose] public noncomputable section

namespace BGT

namespace Law

universe u

variable {G : Type u} [Group G] [Fintype G] [Group.IsNilpotent G] {s m : ℕ}

def setCost (s m : ℕ) : ℕ := 128 * m ^ 3 * 52 ^ s

theorem nil_setBound (hm : 2 ≤ m) (hc : Group.nilpotencyClass G ≤ s) (hexp : ∀ x : G, x ^ m = 1) :
    SetBound G (setCost s m) := by
  intro S hs k hk hd
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hd
  obtain ⟨H, X, _, _, _, _, hh, hx, hcov⟩ :=
    martonNilpotentDiff s m k hm hk G hc hexp S (Set.toFinite _) hs hd
  rw [← Nat.card_coe_set_eq] at hh hx
  exact ⟨H, X, hh, hx, hcov⟩

theorem nil_bound (hm : 2 ≤ m) (hc : Group.nilpotencyClass G ≤ s)
    (hexp : ∀ x : G, x ^ m = 1) (n : ℕ) :
    Bound G (13 + 24 * (setCost s m : ℝ)) ((2 + 8 * (setCost s m : ℝ)) * (1/2)^n) := by
  induction n generalizing G with
  | zero =>
    rw [pow_zero, mul_one]
    exact entropy_transfer (nil_setBound hm hc hexp)
  | succ n ih =>
    have hc' : Group.nilpotencyClass (G × G) ≤ s := by
      rw [Group.nilpotencyClass_prod, max_self]
      exact hc
    have hexp' (x : G × G) : x ^ m = 1 := Prod.ext (by simp [hexp]) (by simp [hexp])
    rw [pow_succ, ← mul_assoc, mul_one_div]
    exact (ih hc' hexp').halve

/-- Law-valued interface to the entropic theorem. -/
theorem entropic_nilpotent (hm : 2 ≤ m) (hc : Group.nilpotencyClass G ≤ s)
    (hexp : ∀ x : G, x ^ m = 1) (P Q : Law G) :
    ∃ H : Subgroup G, P.dist (haar H) + Q.dist (haar H) ≤
      (13 + 3072 * (m : ℝ) ^ 3 * 52 ^ s) * P.dist Q := by
  have he : 0 < 2 + 8 * (setCost s m : ℝ) := by positivity
  obtain ⟨H, hh⟩ := Bound.exact_of_powers he (nil_bound hm hc hexp) P Q
  refine ⟨H, hh.trans_eq ?_⟩
  unfold setCost
  push_cast
  ring

end Law

/-- Finite-sum formulation of the entropic Marton theorem. -/
theorem entropicMartonNilpotent : EntropicMartonNilpotent := by
  intro s m hm G _ _ _ hc hexp p q hp ep hq eqn
  exact Law.entropic_nilpotent hm hc hexp ⟨p, hp, ep⟩ ⟨q, hq, eqn⟩

end BGT
