module

public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Ring

/-!
# Compressing families of homomorphisms

The rank-drop step for matrices in Lampert's proof of the linear bound for
trilinear forms has a group-cardinality version. Passing to the quotient by
the common image on the kernel is enough. No base field is required.
-/

@[expose] public section
open scoped Pointwise

namespace BGT.Poly

variable {X Y Z : Type*} [Group X] [Group Y] [CommGroup Z]

theorem card_subgroup_mul_relIndex {H K : Subgroup X} (h : H ≤ K) :
    Nat.card H * H.relIndex K = Nat.card K := by
  rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe h).toEquiv]
  exact (H.subgroupOf K).card_mul_index

theorem card_map_mul_ker (f : X →* Y) (H : Subgroup X) :
    Nat.card (H.map f) * Nat.card f.ker = Nat.card (H ⊔ f.ker : Subgroup X) := by
  rw [← Subgroup.relIndex_ker, ← Subgroup.relIndex_sup_right, mul_comm]
  exact card_subgroup_mul_relIndex le_sup_right

theorem card_map_mul_of_ker_le (f : X →* Y) {H : Subgroup X} (h : f.ker ≤ H) :
    Nat.card (H.map f) * Nat.card f.ker = Nat.card H := by
  rw [card_map_mul_ker, sup_eq_left.mpr h]

theorem card_comap_mul_of_surjective (f : X →* Y) (hf : Function.Surjective f)
    (H : Subgroup Y) : Nat.card (H.comap f) = Nat.card H * Nat.card f.ker := by
  have hh : f.ker ≤ H.comap f := fun x hx => by
    change f x ∈ H
    rw [MonoidHom.mem_ker.mp hx]
    exact H.one_mem
  have he : (H.comap f).map f = H := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      obtain ⟨x, rfl⟩ := hf y
      exact ⟨x, hy, rfl⟩
  rw [← card_map_mul_of_ker_le f hh, he]

theorem card_range_mul_ker (f : X →* Y) :
    Nat.card f.range * Nat.card f.ker = Nat.card X := by
  rw [← Subgroup.index_ker]
  exact f.ker.index_mul_card

/-- An elementary size bound for the image of a pointwise quotient. -/
theorem card_range_div_le [Finite Z] (g f : Y →* Z) :
    Nat.card g.range ≤ Nat.card (g * f).range * Nat.card f.range := by
  suffices (g.range : Set Z) ⊆ ((g * f).range : Set Z) / (f.range : Set Z) from
    (Nat.card_mono (Set.toFinite _) this).trans Set.natCard_div_le
  rintro z ⟨y, rfl⟩
  exact ⟨(g * f) y, ⟨y, rfl⟩, f y, ⟨y, rfl⟩, by simp⟩

/-- If two slices have image size at most `t` and so does their product,
quotienting by one and restricting to its kernel saves the square root
of its image size in the other slice. -/
theorem slice_drop [Finite Z] (g f : Y →* Z) :
    Nat.card g.range * Nat.card ((g.ker.map f).map (QuotientGroup.mk' g.range)) ^ 2 ≤
      Nat.card (g * f).range * Nat.card f.range := by
  let C := g.range
  let U := g.ker.map f
  let q := QuotientGroup.mk' U
  let p := QuotientGroup.mk' C
  have hU : U ≤ f.range := by
    rintro z ⟨y, _, rfl⟩
    exact ⟨y, rfl⟩
  have hU' : U ≤ (g * f).range := by
    rintro z ⟨y, hy, rfl⟩
    exact ⟨y, by simp [MonoidHom.mem_ker.mp hy]⟩
  have hq : q.ker = U := QuotientGroup.ker_mk' _
  have hp : p.ker = C := QuotientGroup.ker_mk' _
  have hprod : q.comp g * q.comp f = q.comp (g * f) := by ext; simp
  have h := card_range_div_le (q.comp g) (q.comp f)
  rw [hprod, MonoidHom.range_comp, MonoidHom.range_comp, MonoidHom.range_comp] at h
  have h₁ : Nat.card (C.map q) * Nat.card U = Nat.card (U.map p) * Nat.card C := by
    calc
      _ = Nat.card (C ⊔ U : Subgroup Z) := by simpa only [hq] using card_map_mul_ker q C
      _ = _ := by rw [sup_comm]; simpa only [hp] using (card_map_mul_ker p U).symm
  have h₂ : Nat.card (U.map p) ≤ Nat.card U :=
    Nat.le_of_dvd Nat.card_pos (Subgroup.card_map_dvd U p)
  have he (H : Subgroup Z) (hH : U ≤ H) : Nat.card (H.map q) * Nat.card U = Nat.card H := by
    simpa only [hq, sup_eq_left.mpr hH] using card_map_mul_ker q H
  change Nat.card C * Nat.card (U.map p) ^ 2 ≤ _
  calc
    _ = Nat.card (C.map q) * Nat.card U * Nat.card (U.map p) := by rw [h₁]; ring
    _ ≤ Nat.card ((g * f).range.map q) * Nat.card (f.range.map q) *
        Nat.card U * Nat.card U := Nat.mul_le_mul (Nat.mul_le_mul_right _ h) h₂
    _ = (Nat.card ((g * f).range.map q) * Nat.card U) *
        (Nat.card (f.range.map q) * Nat.card U) := by ring
    _ = _ := by rw [he _ hU', he _ hU]

/-- Uniformly small slices can be compressed simultaneously. The subgroup
in the second variable contains its full radical. The bound is independent of
the exponent, and the two input groups need not commute. -/
theorem compress_slices [Finite Z] (B : X →* Y →* Z) (t : ℕ)
    (ht : ∀ x, Nat.card (B x).range ≤ t) :
    ∃ (L : Subgroup Y) (D : Subgroup Z), L.index ≤ t ^ 2 ∧ Nat.card D ≤ t ^ 2 ∧
      (∀ y, (∀ x, B x y = 1) → y ∈ L) ∧ ∀ x y, y ∈ L → B x y ∈ D := by
  induction t using Nat.strong_induction_on generalizing Y Z with
  | h t ih =>
    have ht₀ : 0 < t := Nat.card_pos.trans_le (ht 1)
    by_cases small : t ≤ 1
    · have h₁ : t = 1 := Nat.le_antisymm small ht₀
      subst t
      refine ⟨⊤, ⊥, by simp, by simp, fun _ _ => Subgroup.mem_top _, ?_⟩
      intro x y _
      have h := Nat.le_antisymm (ht x) Nat.card_pos
      have := (Nat.card_eq_one_iff_unique.mp h).1
      exact congrArg Subtype.val (Subsingleton.elim (⟨B x y, y, rfl⟩ : (B x).range) 1)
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
      obtain ⟨L, D, hL, hD, hrad, hB⟩ := ih _ (Nat.sqrt_lt_self (lt_of_not_ge small)) B' bound
      have hs : t.sqrt ^ 2 ≤ t := by rw [sq]; exact Nat.le_sqrt.mp le_rfl
      refine ⟨L.map g.ker.subtype, D.comap q, ?_, ?_, ?_, ?_⟩
      · rw [Subgroup.index_map_of_injective _ (Subgroup.subtype_injective _),
          Subgroup.range_subtype, Subgroup.index_ker, show Nat.card g.range = t from ha, sq]
        exact Nat.mul_le_mul_right _ (hL.trans hs)
      · rw [card_comap_mul_of_surjective q (QuotientGroup.mk'_surjective _),
          show q.ker = g.range from QuotientGroup.ker_mk' _, show Nat.card g.range = t from ha, sq]
        exact Nat.mul_le_mul_right _ (hD.trans hs)
      · intro y hy
        refine ⟨⟨y, MonoidHom.mem_ker.mpr (hy a)⟩, hrad _ ?_, rfl⟩
        intro x
        change q (B x y) = 1
        rw [hy, map_one]
      · rintro x _ ⟨y, hy, rfl⟩
        exact hB x y hy
    · have h' (x : X) : Nat.card (B x).range ≤ t - 1 :=
        Nat.le_sub_one_of_lt (lt_of_le_of_ne (ht x) (fun h => attained ⟨x, h⟩))
      obtain ⟨L, D, hL, hD, hrad, hB⟩ := ih _ (Nat.sub_lt ht₀ Nat.one_pos) B h'
      have hs := Nat.pow_le_pow_left (Nat.sub_le t 1) 2
      exact ⟨L, D, hL.trans hs, hD.trans hs, hrad, hB⟩

end BGT.Poly
