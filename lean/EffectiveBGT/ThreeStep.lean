module

public import EffectiveBGT.CentralModels
public import EffectiveBGT.CyclicRectangle
public import EffectiveBGT.TwoStep

/-!
# Polynomial subgroup covers in nilpotency class three

Combining the central rectangle with the cyclic compression theorem gives
a quotient of class at most two on a subgroup meeting the set in few cosets.
Both losses are polynomial, allowing the two-step theorem to be applied twice.
-/

@[expose] public noncomputable section

namespace BGT.Poly
open scoped Pointwise
open scoped commutatorElement IsMulCommutative
open Subgroup (center)

variable {G : Type*} [Group G]

theorem classTwo_of_triples [Group.IsNilpotent G] (I : Subgroup G) [I.Normal]
    (h : ∀ a b c : G, ⁅⁅a,b⁆,c⁆ ∈ I) : Group.nilpotencyClass (G ⧸ I) ≤ 2 := by
  apply Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp
  apply Subgroup.lowerCentralSeries_succ_eq_bot (n := 1)
  apply Subgroup.commutator_le.mpr
  intro x _ y _
  apply Subgroup.mem_center_iff.mpr
  intro z
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective I x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective I y
  obtain ⟨c, rfl⟩ := QuotientGroup.mk'_surjective I z
  symm
  apply commutatorElement_eq_one_iff_mul_comm.mp
  rw [← map_commutatorElement, ← map_commutatorElement]
  exact (QuotientGroup.eq_one_iff _).mpr (h a b c)

def twoCost (m k : ℕ) : ℕ := m * k * abelianCost m k ^ 26

theorem abelianCost_le_twoCost {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    abelianCost m k ≤ twoCost m k :=
  (Nat.le_self_pow (by decide : 26 ≠ 0) _).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos hm hk))

variable [Finite G] {A : Set G} {m k n d : ℕ}

namespace Small

/-- Class-two projection models give class-two sections by cyclic compression. -/
theorem threeSection_of_models [Group.IsNilpotent G] (h : Small A k n)
    (P : Subgroup (G ⧸ center G)) (N : Subgroup (center G))
    (hc : commutator P ≤ center P)
    (hP : Nat.card P ≤ Nat.card (modCenter G '' A))
    (hp : cosets (modCenter G '' A) P ≤ d)
    (hN : Nat.card N ≤ Nat.card (part (A ^ 16) (center G)))
    (hnc : cosets (part (A ^ 16) (center G)) N ≤ d) :
    ∃ (H : Subgroup G) (I : Subgroup H) (_ : I.Normal),
      cosets A H ≤ d ^ 25 ∧
      Nat.card I ≤ d ^ 25 * Nat.card (part (part (A ^ 32) H) I) ∧
      Group.nilpotencyClass (H ⧸ I) ≤ 2 := by
  let Z := center G
  let π := modCenter G
  let f := QuotientGroup.mk' N
  obtain ⟨T, S, U, ht, hs, hb, hq⟩ := h.topRectangle P N hP hp hnc
  obtain ⟨K, D, hk, hd, hc'⟩ := ((cyclic_lift P.subtype hc).map f).rectangle T S U
    (d ^ 3) ht hs hb hq
  let H := (K.map P.subtype).comap π
  let E := (D.comap f).map Z.subtype
  let I := E.subgroupOf H
  obtain ⟨hn, hH, hI⟩ := h.liftModel P N hp hN hnc K D hk hd
  rw [show (d ^ 3) ^ 8 * d = d ^ 25 from by ring] at hH hI
  refine ⟨H, I, hn, hH, hI, classTwo_of_triples I ?_⟩
  intro x y z
  obtain ⟨a, ha, ea⟩ := (show π x ∈ K.map P.subtype from x.property)
  obtain ⟨b, hbb, eb⟩ := (show π y ∈ K.map P.subtype from y.property)
  obtain ⟨c, hcc, ec⟩ := (show π z ∈ K.map P.subtype from z.property)
  have e : π ⁅x.val, y.val⁆ = P.subtype (commPair hc a b).val := by
    change π ⁅x.val, y.val⁆ = P.subtype ⁅a, b⁆
    rw [map_commutatorElement, map_commutatorElement, ea, eb]
  change ⁅⁅x.val,y.val⁆,z.val⁆ ∈ E
  refine ⟨topPair P.subtype (commPair hc a b) c, hc' a ha b hbb c hcc, ?_⟩
  exact topPair_apply _ _ _ e ec.symm

theorem classThreeSection [Group.IsNilpotent G] (h : Small A k n) (hn : 33 ≤ n)
    (hm : 2 ≤ m) (hexp : ∀ x : G, x ^ m = 1) (hc : Group.nilpotencyClass G ≤ 3) :
    ∃ (H : Subgroup G) (I : Subgroup H) (_ : I.Normal),
      cosets A H ≤ twoCost m k ^ 25 ∧
      Nat.card I ≤ twoCost m k ^ 25 * Nat.card (part (part (A ^ 32) H) I) ∧
      Group.nilpotencyClass (H ⧸ I) ≤ 2 := by
  have hc' : Group.nilpotencyClass (G ⧸ center G) ≤ 2 := by
    rw [Group.nilpotencyClass_quotient_center]
    omega
  have hi := h.image (modCenter G) (l := 19) (by omega)
  obtain ⟨P, hP, hp⟩ := hi.classTwo le_rfl hm (exponent_quotient hexp _) hc'
  have hz := h.slice (center G) (r := 16) (l := 2) (by decide) hn
  obtain ⟨N, hN, hnc⟩ := abelianCover hm (exponent_subgroup hexp (center G)) hz.nonempty
    (hz.doubling le_rfl)
  exact h.threeSection_of_models P N
    (central_of_class_two ((Subgroup.nilpotencyClass_le P).trans hc')) hP hp hN
    (hnc.trans (abelianCost_le_twoCost (by omega) h.k_pos))

theorem classThree [Group.IsNilpotent G] (h : Small A k n) (hn : 43 ≤ n)
    (hm : 2 ≤ m) (hexp : ∀ x : G, x ^ m = 1) (hc : Group.nilpotencyClass G ≤ 3) :
    ∃ J : Subgroup G, Nat.card J ≤ Nat.card A ∧
      cosets A J ≤ m * k * twoCost m k ^ 26 := by
  obtain ⟨H, I, hnormal, hH, hI, hc'⟩ := h.classThreeSection (by omega) hm hexp hc
  have hb := h.slice H (r := 2) (l := 21) le_rfl hn
  have hi := hb.image (QuotientGroup.mk' I) (l := 19) le_rfl
  obtain ⟨R, hR, hr⟩ := hi.classTwo le_rfl hm (exponent_quotient (exponent_subgroup hexp H) I) hc'
  obtain ⟨J, hJ, hj⟩ := h.liftCover (by omega) hexp H I (by omega) hH hI R hR hr
  exact ⟨J, hJ, hj.trans_eq (by unfold twoCost; ring)⟩

end Small
end BGT.Poly
