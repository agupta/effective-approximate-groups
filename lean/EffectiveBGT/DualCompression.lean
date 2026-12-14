module

public import EffectiveBGT.Rotating
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Compressing an outer pairing on a varying family

Use finite abelian duality on the output. Each character gives an entire
row of homomorphisms on the input. Their products are again in the family,
including when the objects used to generate the inner layer are not closed
under multiplication.
-/

@[expose] public noncomputable section

namespace BGT.Poly

variable {X Y Z : Type*} [Group X] [CommGroup Y] [CommGroup Z]

abbrev Dual (G : Type*) [Group G] := G →* Circleˣ

theorem dual_card (Y : Type*) [CommGroup Y] [Finite Y] :
    Nat.card (Dual Y) = Nat.card Y :=
  CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity Y Circle

theorem dual_finite (Y : Type*) [CommGroup Y] [Finite Y] : Finite (Dual Y) :=
  (Nat.card_pos_iff.mp ((dual_card Y).symm ▸ (Nat.card_pos : 0 < Nat.card Y))).2

theorem dual_separate [Finite Z] {z : Z} (h : ∀ χ : Dual Z, χ z = 1) : z = 1 := by
  by_contra hn
  obtain ⟨χ, hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Z Circle hn
  exact hχ (h χ)

/-- A family of homomorphisms into the character group. -/
def dualRows (B : Y →* X →* Z) : Dual Z →* X →* Dual Y :=
  MonoidHom.compHom.compl₂ B.flip

theorem dualRows_apply (B : Y →* X →* Z) (χ : Dual Z) (x : X) (y : Y) :
    dualRows B χ x y = χ (B y x) := rfl

def annihilator (S : Set Y) : Subgroup (Dual Y) where
  carrier := {χ | ∀ y ∈ S, χ y = 1}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro χ ψ hχ hψ y hy
    rw [MonoidHom.mul_apply, hχ y hy, hψ y hy, one_mul]
  inv_mem' := by
    intro χ hχ y hy
    rw [MonoidHom.inv_apply, hχ y hy, inv_one]

theorem annihilator_card [Finite Y] (M : Subgroup Y) :
    Nat.card (annihilator (M : Set Y)) ≤ M.index := by
  let f : Dual (Y ⧸ M) → annihilator (M : Set Y) := fun χ =>
    ⟨χ.comp (QuotientGroup.mk' M), fun y hy => by
      rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff y).mpr hy,
        map_one]⟩
  have hf : Function.Surjective f := by
    intro χ
    exact ⟨QuotientGroup.lift M χ.val (fun y hy => MonoidHom.mem_ker.mpr (χ.property y hy)),
      Subtype.ext (MonoidHom.ext fun _ => rfl)⟩
  have := dual_finite (Y ⧸ M)
  exact (Nat.card_le_card_of_surjective f hf).trans_eq (dual_card (Y ⧸ M))

/-- The rotation law can be checked at the level of ordinary subgroups,
without characters. -/
def Rotates (B : Y →* X →* Z) (R : Subgroup X → Set Y) : Prop :=
  ∀ K L : Subgroup X, L ≤ K → ∀ D : Subgroup Z,
    (∀ y ∈ R K, ∀ x ∈ L, B y x ∈ D) → ∀ y ∈ R L, ∀ x ∈ K, B y x ∈ D

theorem Rotates.dual {B : Y →* X →* Z} {R : Subgroup X → Set Y} (h : Rotates B R) :
    Reciprocal (dualRows B) (fun K => annihilator (R K)) := by
  intro K L hL χ hh x hx y hy
  exact MonoidHom.mem_ker.mp (h K L hL χ.ker
    (fun z hz w hw => MonoidHom.mem_ker.mpr (hh w hw z hz)) y hy x hx)

/-- Kill the entire varying layer with index bounded by the square of the
largest character-row image. -/
theorem Rotates.compress_rank [Finite Y] [Finite Z] {B : Y →* X →* Z}
    {R : Subgroup X → Set Y} (h : Rotates B R) {t : ℕ}
    (ht : ∀ χ, Nat.card (dualRows B χ).range ≤ t) :
    ∃ L : Subgroup X, L.index ≤ t ^ 2 ∧
      (∀ x, (∀ y, B y x = 1) → x ∈ L) ∧ ∀ y ∈ R L, ∀ x ∈ L, B y x = 1 := by
  have := dual_finite Y
  obtain ⟨L, hL, hr, hB⟩ := h.dual.compress t ht
  refine ⟨L, hL, ?_, ?_⟩
  · intro x hx
    apply hr x
    intro χ
    apply MonoidHom.ext
    intro y
    rw [dualRows_apply, hx, map_one, MonoidHom.one_apply]
  · intro y hy x hx
    exact dual_separate (fun χ => hB χ x hx y hy)

/-- If a subgroup of the first factor annihilates the second, its index
bounds every character-row size. -/
theorem Rotates.compress [Finite Y] [Finite Z] {B : Y →* X →* Z}
    {R : Subgroup X → Set Y} (h : Rotates B R) (M : Subgroup Y)
    (hM : ∀ y ∈ M, ∀ x, B y x = 1) :
    ∃ L : Subgroup X, L.index ≤ M.index ^ 2 ∧
      (∀ x, (∀ y, B y x = 1) → x ∈ L) ∧ ∀ y ∈ R L, ∀ x ∈ L, B y x = 1 := by
  have := dual_finite Y
  apply h.compress_rank
  intro χ
  apply le_trans _ (annihilator_card M)
  apply Subgroup.card_le_of_le
  rintro _ ⟨x, rfl⟩ y hy
  rw [dualRows_apply, hM y hy x, map_one]

end BGT.Poly
