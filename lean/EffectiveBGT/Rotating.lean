module

public import EffectiveBGT.Slice

/-!
# A rank reduction with a varying target subgroup

The ordinary slice lemma pays both for an input restriction and an output
subgroup. A reciprocity hypothesis forces that output into the subgroup
prescribed for the new domain. The common radical is still preserved.
-/

@[expose] public noncomputable section

namespace BGT.Poly

variable {X Y Z : Type*} [Group X] [Group Y] [CommGroup Z]

/-- If a row on `L` vanishes modulo `R K`, it vanishes on `K` modulo `R L`. -/
def Reciprocal (B : X →* Y →* Z) (R : Subgroup Y → Subgroup Z) : Prop :=
  ∀ K L : Subgroup Y, L ≤ K → ∀ x : X,
    (∀ y ∈ L, B x y ∈ R K) → ∀ y ∈ K, B x y ∈ R L

namespace Reciprocal

variable {B : X →* Y →* Z} {R : Subgroup Y → Subgroup Z}

theorem range_le (h : Reciprocal B R) (a : X) (L : Subgroup (B a).ker) :
    (B a).range ≤ R (L.map (B a).ker.subtype) := by
  rintro _ ⟨y, rfl⟩
  refine h ⊤ _ le_top a ?_ y (Subgroup.mem_top _)
  rintro _ ⟨z, _, rfl⟩
  rw [show B a ((B a).ker.subtype z) = 1 from MonoidHom.mem_ker.mp z.property]
  exact Subgroup.one_mem _

theorem mem_iff (h : Reciprocal B R) (a : X) (L : Subgroup (B a).ker) (z : Z) :
    QuotientGroup.mk' (B a).range z ∈ (R (L.map (B a).ker.subtype)).map
      (QuotientGroup.mk' (B a).range) ↔ z ∈ R (L.map (B a).ker.subtype) := by
  let q := QuotientGroup.mk' (B a).range
  let D := R (L.map (B a).ker.subtype)
  change z ∈ (D.map q).comap q ↔ _
  have hq : q.ker ≤ D := by
    rw [show q.ker = (B a).range from QuotientGroup.ker_mk' _]
    exact h.range_le a L
  rw [Subgroup.comap_map_eq_self hq]

theorem reduce (h : Reciprocal B R) (a : X) :
    let g := B a
    let q := QuotientGroup.mk' g.range
    Reciprocal ((B.compl₂ g.ker.subtype).compr₂ q)
      (fun L => (R (L.map g.ker.subtype)).map q) := by
  intro g q K L hL x hx y hy
  refine (h.mem_iff a L (B x y.val)).mpr ?_
  refine h _ _ (Subgroup.map_mono hL) x ?_ y.val ⟨y, hy, rfl⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (h.mem_iff a K _).mp (hx z hz)

/-- Successive kernel restrictions suffice to reach the prescribed subgroup. -/
theorem compress [Finite Z] (h : Reciprocal B R) (t : ℕ)
    (ht : ∀ x, Nat.card (B x).range ≤ t) :
    ∃ L : Subgroup Y, L.index ≤ t ^ 2 ∧
      (∀ y, (∀ x, B x y = 1) → y ∈ L) ∧ ∀ x y, y ∈ L → B x y ∈ R L := by
  induction t using Nat.strong_induction_on generalizing Y Z with
  | ind t ih =>
    have ht₀ : 0 < t := Nat.card_pos.trans_le (ht 1)
    by_cases small : t ≤ 1
    · have h₁ : t = 1 := Nat.le_antisymm small ht₀
      subst t
      refine ⟨⊤, by simp, fun _ _ => Subgroup.mem_top _, ?_⟩
      intro x y _
      have he := Nat.le_antisymm (ht x) Nat.card_pos
      have := (Nat.card_eq_one_iff_unique.mp he).1
      have hy : B x y = 1 :=
        congrArg Subtype.val (Subsingleton.elim (⟨B x y, y, rfl⟩ : (B x).range) 1)
      rw [hy]
      exact Subgroup.one_mem _
    by_cases attained : ∃ a, Nat.card (B a).range = t
    · obtain ⟨a, ha⟩ := attained
      let g := B a
      let q := QuotientGroup.mk' g.range
      let B' := (B.compl₂ g.ker.subtype).compr₂ q
      have bound (x : X) : Nat.card (B' x).range ≤ t.sqrt := by
        change Nat.card (q.comp ((B x).comp g.ker.subtype)).range ≤ _
        rw [MonoidHom.range_comp, MonoidHom.range_comp, Subgroup.range_subtype]
        apply Nat.le_sqrt.mpr
        rw [← sq]
        apply Nat.le_of_mul_le_mul_left _ ht₀
        calc
          _ = Nat.card g.range * Nat.card ((g.ker.map (B x)).map q) ^ 2 := by rw [← ha]
          _ ≤ Nat.card (g * B x).range * Nat.card (B x).range := slice_drop _ _
          _ ≤ t * t := by
            rw [show g * B x = B (a * x) from (map_mul B a x).symm]
            exact Nat.mul_le_mul (ht _) (ht _)
      obtain ⟨L, hL, hrad, hB⟩ :=
        ih _ (Nat.sqrt_lt_self (lt_of_not_ge small)) (h.reduce a) bound
      have hs : t.sqrt ^ 2 ≤ t := by rw [sq]; exact Nat.le_sqrt.mp le_rfl
      refine ⟨L.map g.ker.subtype, ?_, ?_, ?_⟩
      · rw [Subgroup.index_map_subtype, Subgroup.index_ker, show Nat.card g.range = t from ha, sq]
        exact Nat.mul_le_mul_right _ (hL.trans hs)
      · intro y hy
        refine ⟨⟨y, MonoidHom.mem_ker.mpr (hy a)⟩, hrad _ ?_, rfl⟩
        intro x
        change q (B x y) = 1
        rw [hy, map_one]
      · rintro x _ ⟨y, hy, rfl⟩
        exact (h.mem_iff a L _).mp (hB x y hy)
    · have h' (x : X) : Nat.card (B x).range ≤ t - 1 :=
        Nat.le_sub_one_of_lt (lt_of_le_of_ne (ht x) (fun h => attained ⟨x, h⟩))
      obtain ⟨L, hL, hrad, hB⟩ := ih _ (Nat.sub_lt ht₀ Nat.one_pos) h h'
      exact ⟨L, hL.trans (Nat.pow_le_pow_left (Nat.sub_le t 1) 2), hrad, hB⟩

end Reciprocal
end BGT.Poly
