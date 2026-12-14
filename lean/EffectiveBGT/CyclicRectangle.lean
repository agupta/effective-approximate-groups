module

public import EffectiveBGT.Bilinear
public import EffectiveBGT.CyclicCompression
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow

/-!
# Dense rectangles for cyclic pairs

Apply the stronger, fourth-power index estimate to the intermediate group.
This pays for both losses when we subsequently compress the triple product.
-/

@[expose] public noncomputable section

namespace BGT.Poly
namespace CyclicPair

variable {X Y Z W : Type*} [Group X] [CommGroup Y] [CommGroup Z] [CommGroup W]
  {F : X →* X →* Y} {B : Y →* X →* Z}

theorem map (h : CyclicPair F B) (f : Z →* W) : CyclicPair F (B.compr₂ f) := by
  refine ⟨h.skew, ?_⟩
  intro x y z
  have hc := congrArg f (h.cyclic x y z)
  rw [map_mul, map_mul, map_one] at hc
  exact hc

/-- Descend both pairings after the outer pairing is controlled on a rectangle. -/
theorem descend (h : CyclicPair F B) (M : Subgroup Y) (L : Subgroup X) (D : Subgroup Z)
    (hb : ∀ y ∈ M, ∀ x ∈ L, B y x ∈ D) :
    ∃ B' : Y ⧸ M →* L →* Z ⧸ D,
      CyclicPair (((F.comp L.subtype).compl₂ L.subtype).compr₂ (QuotientGroup.mk' M)) B' ∧
      ∀ y (x : L), B' (QuotientGroup.mk' M y) x = QuotientGroup.mk' D (B y x.val) := by
  let B' := QuotientGroup.lift M ((B.compl₂ L.subtype).compr₂ (QuotientGroup.mk' D)) (by
    intro w hw
    apply MonoidHom.mem_ker.mpr
    apply MonoidHom.ext
    intro z
    exact (QuotientGroup.eq_one_iff _).mpr (hb w hw z.val z.property))
  refine ⟨B', ⟨?_, ?_⟩, fun _ _ => rfl⟩
  · intro x y
    exact (congrArg (QuotientGroup.mk' M) (h.skew x.val y.val)).trans (map_inv _ _)
  · intro x y z
    exact (h.map (QuotientGroup.mk' D)).cyclic x.val y.val z.val

/-- A dense rectangle for the outer pairing alone suffices. -/
theorem rectangle [Finite X] [Finite Y] [Finite Z] (h : CyclicPair F B)
    (T : Set Y) (S : Set X) (U : Set Z) (q : ℕ)
    (hT : T.Nonempty) (hS : S.Nonempty)
    (hb : ∀ y ∈ T, ∀ x ∈ S, B y x ∈ U)
    (hq : Nat.card Y * Nat.card X * Nat.card U ≤ q * (Nat.card T * Nat.card S)) :
    ∃ (K : Subgroup X) (E : Subgroup Z), K.index ≤ q ^ 8 ∧ Nat.card E ≤ q ^ 8 ∧
      ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, B (F x y) z ∈ E := by
  obtain ⟨M, L, D, hm, _, _, hD⟩ := compress_rectangle B T S U q hT hS hb hq
  obtain ⟨B', h', he⟩ := h.descend M L D hD
  obtain ⟨K, E, hK, hE, hB⟩ := h'.compress
  have hM : 0 < M.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  change K.index ≤ M.index ^ 2 at hK
  change Nat.card E ≤ M.index ^ 3 at hE
  let p := QuotientGroup.mk' D
  refine ⟨K.map L.subtype, E.comap p, ?_, ?_, ?_⟩
  · rw [Subgroup.index_map_subtype]
    exact (Nat.mul_le_mul (hK.trans (Nat.pow_le_pow_right hM (by decide : 2 ≤ 4)))
      (le_max_left _ _)).trans hm
  · rw [card_comap_mul_of_surjective p (QuotientGroup.mk'_surjective D),
      show p.ker = D from QuotientGroup.ker_mk' D]
    exact (Nat.mul_le_mul (hE.trans (Nat.pow_le_pow_right hM (by decide : 3 ≤ 4)))
      (le_max_right _ _)).trans hm
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    change QuotientGroup.mk' D (B (F x.val y.val) z.val) ∈ E
    rw [← he]
    exact hB x hx y hy z hz

end CyclicPair
end BGT.Poly
