module

public import EffectiveBGT.DualCompression
public import EffectiveBGT.LayerRotation
public import EffectiveBGT.LiftPair

/-!
# Removing a top commutator layer at polynomial index

The intermediate layer varies with the input subgroup. The three-subgroups
lemma gives precisely the rotation law needed for the dual compression step.
There is no bound on the number of simple commutators used to generate
an element of a lower central layer.
-/

@[expose] public noncomputable section

namespace BGT.Poly
open Subgroup (center)
open scoped commutatorElement IsMulCommutative

variable {G X P Z : Type*} [Group G] [Group X] [Group P] [CommGroup Z]

def projectedLayer (p : X →* P) (r : ℕ) (K : Subgroup X) : Set (center P) :=
  {y | y.val ∈ (layer K r).map p}

theorem projected_central (p : X →* P) {r : ℕ} (hc : (⊤ : Subgroup P).lowerCentralSeries r ≤ center P)
    (K : Subgroup X) {a : X} (ha : a ∈ layer K r) : p a ∈ center P := by
  apply hc
  rw [← layer_top]
  apply layer_mono (show K.map p ≤ ⊤ from le_top) r
  rw [layer_map]
  exact Subgroup.mem_map_of_mem p ha

variable (i : P →* G ⧸ center G) (p : X →* P) (u : X →* G)
  (eqn : ∀ a, modCenter G (u a) = i (p a))

include eqn in
theorem topPair_mem_iff (f : center G →* Z) (D : Subgroup Z)
    {a : X} {y : center P} (hy : p a = y.val) (x : X) :
    f (topPair i y (p x)) ∈ D ↔
      ⁅a, x⁆ ∈ ((D.comap f).map (center G).subtype).comap u := by
  change _ ↔ u ⁅a, x⁆ ∈ (D.comap f).map (center G).subtype
  rw [map_commutatorElement, ← topPair_apply i y (p x)
    ((eqn a).trans (congrArg i hy)) (eqn x)]
  exact (Subgroup.mem_map_iff_mem (K := D.comap f) (x := topPair i y (p x))
    (center G).subtype_injective).symm

include eqn in
theorem rotate_topPair (f : center G →* Z) {r : ℕ}
    (hc : (⊤ : Subgroup P).lowerCentralSeries r ≤ center P) :
    Rotates (((topPair i).compl₂ p).compr₂ f) (projectedLayer p r) := by
  intro K L hL D hb
  let E := (D.comap f).map (center G).subtype
  have : E.Normal := central_normal (Subgroup.map_subtype_le _)
  have he : ⁅layer K r, L⁆ ≤ E.comap u := by
    apply Subgroup.commutator_le.mpr
    intro a ha x hx
    let y : center P := ⟨p a, projected_central p hc K ha⟩
    exact (topPair_mem_iff i p u eqn f D (a := a) (y := y) rfl x).mp
      (hb y ⟨a, ha, rfl⟩ x hx)
  rintro y ⟨a, ha, hy⟩ x hx
  exact (topPair_mem_iff i p u eqn f D hy x).mpr
    (Subgroup.commutator_le.mp (layer_rotate hL he) a ha x hx)

include eqn in
/-- A small quotient of the central layer of `P` controls the index of a
subgroup on which the next layer is killed by `f`. The kernel of `p` survives. -/
theorem compress_topPair [Finite P] [Finite Z] (f : center G →* Z)
    {r : ℕ} (hc : (⊤ : Subgroup P).lowerCentralSeries r ≤ center P) (M : Subgroup (center P))
    (hM : ∀ y ∈ M, ∀ x, f (topPair i y (p x)) = 1) :
    ∃ L : Subgroup X, L.index ≤ M.index ^ 2 ∧ p.ker ≤ L ∧
      (layer L (r+1)).map u ≤ f.ker.map (center G).subtype := by
  obtain ⟨L, hL, hr, hB⟩ := (rotate_topPair i p u eqn f hc).compress M hM
  refine ⟨L, hL, ?_, ?_⟩
  · intro x hx
    apply hr x
    intro y
    change f (topPair i y (p x)) = 1
    rw [MonoidHom.mem_ker.mp hx, map_one, map_one]
  · apply Subgroup.map_le_iff_le_comap.mpr
    rw [layer_succ]
    apply Subgroup.commutator_le.mpr
    intro a ha x hx
    let y : center P := ⟨p a, projected_central p hc L ha⟩
    have hh := hB y ⟨a, ha, rfl⟩ x hx
    change u ⁅a, x⁆ ∈ f.ker.map (center G).subtype
    exact ⟨topPair i y (p x), MonoidHom.mem_ker.mpr hh,
      (topPair_apply i y (p x) (eqn a) (eqn x)).trans (map_commutatorElement u a x).symm⟩

end BGT.Poly
