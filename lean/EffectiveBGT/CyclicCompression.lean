module

public import EffectiveBGT.Slice
import Mathlib.Tactic.Ring.RingNF

/-!
# Compressing two consecutive pairings using a cyclic identity

Suppose a trilinear expression factors through a group of order `d` and
satisfies the cyclic identity for triple commutators. On a subgroup of index
at most `d²` all its values lie in a subgroup of order at most `d³`. This
uses no field structure or exponent assumption.
-/

@[expose] public noncomputable section

namespace BGT.Poly

variable {X Y Z : Type*} [Group X] [CommGroup Y] [CommGroup Z]

def restrictPair (F : X →* X →* Y) (K : Subgroup X) (D : Subgroup Y)
    (h : ∀ x ∈ K, ∀ y ∈ K, F x y ∈ D) : K →* K →* D :=
  MonoidHom.mk' (fun x : K => ((F x.val).comp K.subtype).codRestrict D
    (fun y => h x.val x.property y.val y.property)) (by
      intro x y
      apply MonoidHom.ext
      intro z
      apply Subtype.ext
      change F (x.val * y.val) z.val = F x.val z.val * F y.val z.val
      rw [map_mul, MonoidHom.mul_apply])

/-- The factorisation of a triple product and the cyclic relation used below. -/
structure CyclicPair (F : X →* X →* Y) (B : Y →* X →* Z) : Prop where
  skew : ∀ x y, F y x = (F x y)⁻¹
  cyclic : ∀ x y z, B (F x y) z * B (F y z) x * B (F z x) y = 1

namespace CyclicPair

variable {F : X →* X →* Y} {B : Y →* X →* Z}

theorem restrict (h : CyclicPair F B) (K : Subgroup X) (D : Subgroup Y)
    (hD : ∀ x ∈ K, ∀ y ∈ K, F x y ∈ D) :
    CyclicPair (restrictPair F K D hD) ((B.comp D.subtype).compl₂ K.subtype) :=
  ⟨fun x y => Subtype.ext (h.skew x.val y.val), fun x y z => h.cyclic x.val y.val z.val⟩

/-- On the kernel of a row, its entire image pairs into one output column. -/
theorem row_mem (h : CyclicPair F B) (a : X)
    (w : Y) (hw : w ∈ (F a).range) (z : X) (hz : z ∈ (F a).ker) :
    B w z ∈ (B.flip a).range := by
  obtain ⟨y, rfl⟩ := hw
  have hc := h.cyclic a y z
  rw [h.skew a z, MonoidHom.mem_ker.mp hz, inv_one, map_one, MonoidHom.one_apply,
    mul_one] at hc
  refine ⟨(F y z)⁻¹, ?_⟩
  rw [map_inv]
  exact (eq_inv_of_mul_eq_one_left hc).symm

def reduce (h : CyclicPair F B) (a : X) :
    Y ⧸ (F a).range →* (F a).ker →* Z ⧸ (B.flip a).range :=
  QuotientGroup.lift (F a).range
    ((B.compl₂ (F a).ker.subtype).compr₂ (QuotientGroup.mk' (B.flip a).range)) (by
      intro w hw
      apply MonoidHom.mem_ker.mpr
      apply MonoidHom.ext
      intro z
      exact QuotientGroup.eq_one_iff _ |>.mpr (h.row_mem a w hw z.val z.property))

theorem reduce_apply (h : CyclicPair F B) (a : X) (w : Y) (z : (F a).ker) :
    h.reduce a (QuotientGroup.mk' (F a).range w) z =
      QuotientGroup.mk' (B.flip a).range (B w z.val) := rfl

theorem reduced (h : CyclicPair F B) (a : X) :
    let K := (F a).ker
    CyclicPair (((F.comp K.subtype).compl₂ K.subtype).compr₂ (QuotientGroup.mk' (F a).range))
      (h.reduce a) := by
  intro K
  constructor
  · intro x y
    exact (congrArg (QuotientGroup.mk' (F a).range) (h.skew x.val y.val)).trans (map_inv _ _)
  · intro x y z
    have hc := congrArg (QuotientGroup.mk' (B.flip a).range) (h.cyclic x.val y.val z.val)
    rw [map_mul, map_mul, map_one] at hc
    exact hc

variable [Finite X] [Finite Y] [Finite Z]

/-- A cyclic trilinear map with small intermediate group admits a
simultaneously small input restriction and output subgroup. -/
theorem compress (h : CyclicPair F B) :
    ∃ (L : Subgroup X) (D : Subgroup Z),
      L.index ≤ Nat.card Y ^ 2 ∧ Nat.card D ≤ Nat.card Y ^ 3 ∧
      ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L, B (F x y) z ∈ D := by
  classical
  generalize he : Nat.card Y = d
  induction d using Nat.strong_induction_on generalizing X Y Z with
  | ind d ih =>
    have hd : 0 < d := he ▸ Nat.card_pos
    by_cases small : d ≤ 1
    · have hY : Nat.card Y = 1 := by omega
      have := (Nat.card_eq_one_iff_unique.mp hY).1
      have hd₁ : d = 1 := by omega
      refine ⟨⊤, ⊥, by simp [hd₁], by simp [hd₁], ?_⟩
      intro x _ y _ z _
      rw [Subsingleton.elim (F x y) 1, map_one, MonoidHom.one_apply]
      exact Subgroup.one_mem _
    have := Fintype.ofFinite X
    obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ
      (fun x => Nat.card (F x).range) Finset.univ_nonempty
    let t := Nat.card (F a).range
    have ht : 0 < t := Nat.card_pos
    by_cases ht' : t ^ 3 < d
    · obtain ⟨K, R, hK, hR, _, hF⟩ := compress_slices F t (fun x => ha x (Finset.mem_univ _))
      have hr : Nat.card R < d :=
        (hR.trans (Nat.pow_le_pow_right ht (by decide : 2 ≤ 3))).trans_lt ht'
      obtain ⟨L, D, hL, hD, hB⟩ := ih _ hr
        (h.restrict K R (fun x _ y hy => hF x y hy)) rfl
      refine ⟨L.map K.subtype, D, ?_, hD.trans (Nat.pow_le_pow_left hr.le _), ?_⟩
      · rw [Subgroup.index_map_subtype]
        calc
          _ ≤ (t ^ 2) ^ 2 * t ^ 2 :=
            Nat.mul_le_mul (hL.trans (Nat.pow_le_pow_left hR _)) hK
          _ = (t ^ 3) ^ 2 := by ring
          _ ≤ d ^ 2 := Nat.pow_le_pow_left ht'.le _
      · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
        exact hB x hx y hy z hz
    · let K := (F a).ker
      let U := (F a).range
      let E := (B.flip a).range
      let q := QuotientGroup.mk' E
      let r := Nat.card (Y ⧸ U)
      have hd' : d ≤ t ^ 3 := le_of_not_gt ht'
      have ht₁ : 1 < t := by
        by_contra! hle
        exact small (hd'.trans ((Nat.pow_le_pow_left hle 3).trans_eq (one_pow _)))
      have hrt : r * t = d := U.index_mul_card.trans he
      have hr : r < d := by
        rw [← hrt]
        exact (mul_one r).symm.trans_lt (Nat.mul_lt_mul_of_pos_left ht₁ Nat.card_pos)
      obtain ⟨L, D, hL, hD, hB⟩ := ih r hr (h.reduced a) rfl
      refine ⟨L.map K.subtype, D.comap q, ?_, ?_, ?_⟩
      · rw [Subgroup.index_map_subtype, show K.index = t from Subgroup.index_ker _]
        calc
          _ ≤ r ^ 2 * t ^ 2 := Nat.mul_le_mul hL (Nat.le_self_pow (by decide) _)
          _ = d ^ 2 := by rw [← mul_pow, hrt]
      · have hE : Nat.card E ≤ d := (Nat.card_le_card_of_surjective _
            (MonoidHom.rangeRestrict_surjective (B.flip a))).trans_eq he
        rw [card_comap_mul_of_surjective q (QuotientGroup.mk'_surjective E) D,
          show q.ker = E from QuotientGroup.ker_mk' E]
        exact (Nat.mul_le_mul hD (hE.trans hd')).trans_eq (by rw [← mul_pow, hrt])
      · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
        exact hB x hx y hy z hz

end CyclicPair

end BGT.Poly
