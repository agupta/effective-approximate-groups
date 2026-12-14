module

public import EffectiveBGT.PolyPowers
public import EffectiveBGT.Bilinear

/-!
# Central commutator pairings

Only commutators known to lie in the center are treated as bilinear here.
-/

@[expose] public noncomputable section
namespace BGT.Poly
open scoped Pointwise
open scoped commutatorElement IsMulCommutative
open Subgroup (center)

variable {G X Y : Type*} [Group G] [Group X] [Group Y]

theorem lowerCentral_le_center {s : ℕ} (h : (⊤ : Subgroup G).lowerCentralSeries (s + 1) = ⊥) :
    (⊤ : Subgroup G).lowerCentralSeries s ≤ center G := by
  change ⁅(⊤ : Subgroup G).lowerCentralSeries s, (⊤ : Subgroup G)⁆ = ⊥ at h
  simpa only [Subgroup.coe_top, Subgroup.centralizer_univ] using
    Subgroup.commutator_eq_bot_iff_le_centralizer.mp h

theorem central_of_class_two [Group.IsNilpotent G] (h : Group.nilpotencyClass G ≤ 2) :
    commutator G ≤ center G :=
  lowerCentral_le_center (s := 1) (Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr h)

theorem central_normal {N : Subgroup G} (h : N ≤ center G) : N.Normal := by
  constructor
  intro x hx g
  rwa [Subgroup.mem_center_iff.mp (h hx) g, mul_inv_cancel_right]

theorem comm_mul_left {x y z : G} (h : ⁅y, z⁆ ∈ center G) :
    ⁅x * y, z⁆ = ⁅x, z⁆ * ⁅y, z⁆ := by
  calc
    _ = x * ⁅y, z⁆ * x⁻¹ * ⁅x, z⁆ := by simp only [commutatorElement_def]; group
    _ = _ := by
      rw [Subgroup.mem_center_iff.mp h x, mul_inv_cancel_right, Subgroup.mem_center_iff.mp h]

theorem comm_mul_right {x y z : G} (h : ⁅x, z⁆ ∈ center G) :
    ⁅x, y * z⁆ = ⁅x, y⁆ * ⁅x, z⁆ := by
  calc
    _ = ⁅x, y⁆ * (y * ⁅x, z⁆ * y⁻¹) := by simp only [commutatorElement_def]; group
    _ = _ := by rw [Subgroup.mem_center_iff.mp h y, mul_inv_cancel_right]

/-- Pull the commutator back along two homomorphisms with central cross-commutators. -/
def centralPair (f : X →* G) (g : Y →* G) (h : ∀ x y, ⁅f x, g y⁆ ∈ center G) :
    X →* Y →* center G :=
  MonoidHom.mk' (fun x => MonoidHom.mk' (fun y => ⟨⁅f x, g y⁆, h x y⟩) (by
    intro y z
    apply Subtype.ext
    change ⁅f x, g (y * z)⁆ = ⁅f x, g y⁆ * ⁅f x, g z⁆
    rw [map_mul, comm_mul_right (h x z)])) (by
    intro x w
    apply MonoidHom.ext
    intro y
    apply Subtype.ext
    change ⁅f (x * w), g y⁆ = ⁅f x, g y⁆ * ⁅f w, g y⁆
    rw [map_mul, comm_mul_left (h w y)])

theorem centralPair_apply (f : X →* G) (g : Y →* G) (h : ∀ x y, ⁅f x, g y⁆ ∈ center G)
    (x : X) (y : Y) : ((centralPair f g h x y : center G) : G) = ⁅f x, g y⁆ := rfl

/-- Descend a bihomomorphism through a quotient in each variable. -/
def descendPair {Z : Type*} [CommGroup Z] (B : X →* Y →* Z)
    (L : Subgroup X) (M : Subgroup Y) [L.Normal] [M.Normal]
    (hl : ∀ x ∈ L, ∀ y, B x y = 1) (hm : ∀ y ∈ M, ∀ x, B x y = 1) :
    X ⧸ L →* Y ⧸ M →* Z :=
  let B₁ := QuotientGroup.lift L B (fun x hx =>
    MonoidHom.mem_ker.mpr (MonoidHom.ext (hl x hx)))
  (QuotientGroup.lift M B₁.flip (by
    intro y hy
    apply MonoidHom.mem_ker.mpr
    apply MonoidHom.ext
    intro x
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective L x
    exact hm y hy x)).flip

/-- In a class-two group, the commutator factors through the quotient by the center. -/
def quotientPair (hc : commutator G ≤ center G) : G ⧸ center G →* G ⧸ center G →* center G :=
  let B := centralPair (MonoidHom.id G) (MonoidHom.id G) (fun x y =>
    hc (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)))
  descendPair B (center G) (center G)
    (fun _ hx y => Subtype.ext (commutatorElement_eq_one_iff_mul_comm.mpr
      (Subgroup.mem_center_iff.mp hx y).symm))
    (fun _ hy x => Subtype.ext (commutatorElement_eq_one_iff_mul_comm.mpr
      (Subgroup.mem_center_iff.mp hy x)))

theorem quotientPair_apply (hc : commutator G ≤ center G) (x y : G) :
    ((quotientPair hc (QuotientGroup.mk' _ x) (QuotientGroup.mk' _ y) : center G) : G) =
      ⁅x, y⁆ := rfl

/-- When both inputs range over the same dense set, intersect the two
restrictions in the polynomial compression theorem. -/
theorem compress_square [Finite X] {Z : Type*} [CommGroup Z] [Finite Z]
    (B : X →* X →* Z) (S : Set X) (W : Set Z) {d e : ℕ}
    (hne : S.Nonempty) (hd : Nat.card X ≤ d * Nat.card S) (he : Nat.card W ≤ e)
    (hw : ∀ x ∈ S, ∀ y ∈ S, B x y ∈ W) :
    ∃ (L : Subgroup X) (D : Subgroup Z),
      L.index ≤ (d ^ 2 * e) ^ 8 ∧ Nat.card D ≤ (d ^ 2 * e) ^ 8 ∧
      ∀ x ∈ L, ∀ y ∈ L, B x y ∈ D := by
  have hq : Nat.card X * Nat.card X * Nat.card W ≤ d ^ 2 * e * (Nat.card S * Nat.card S) :=
    (Nat.mul_le_mul (Nat.mul_le_mul hd hd) he).trans_eq (by ring)
  obtain ⟨L, M, D, h, _, _, hB⟩ := compress_rectangle B S S W _ hne hne hw hq
  have hp : 0 < L.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have hl : L.index ≤ L.index ^ 4 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hp (show 1 ≤ 4 by decide)
  refine ⟨L ⊓ M, D, ?_, ?_, fun x hx y hy => hB x hx.1 y hy.2⟩
  · exact (Subgroup.index_inf_le.trans (Nat.mul_le_mul hl (le_max_left _ _))).trans h
  · exact (le_max_right _ _).trans ((Nat.le_mul_of_pos_left _ (Nat.pow_pos hp)).trans h)

variable {A : Set G} {k n : ℕ}

theorem Small.commutator_mem (h : Small A k n) {x y : G} {r : ℕ}
    (hx : x ∈ A ^ r) (hy : y ∈ A ^ r) : ⁅x, y⁆ ∈ A ^ (r + r + r + r) := by
  have inv {g : G} (hg : g ∈ A ^ r) : g⁻¹ ∈ A ^ r :=
    Set.mem_inv.mp ((h.inv_power r).symm ▸ hg : g ∈ (A ^ r)⁻¹)
  rw [commutatorElement_def, pow_add, pow_add, pow_add]
  exact Set.mul_mem_mul (Set.mul_mem_mul (Set.mul_mem_mul hx hy) (inv hx)) (inv hy)

/-- If a subgroup of the center is dense in a power, so is any controlled
enlargement, relative to every ambient subgroup that contains it. -/
theorem enlarge_central_model [Finite G] (Z H : Subgroup G) (hz : Z ≤ H)
    (N : Subgroup Z) [N.Normal] (D : Subgroup (Z ⧸ N))
    {d t : ℕ} (hN : Nat.card N ≤ d * Nat.card (part (part A Z) N))
    (hD : Nat.card D ≤ t) :
    let E := (D.comap (QuotientGroup.mk' N)).map Z.subtype
    Nat.card (E.subgroupOf H) ≤ t * d * Nat.card (part (part A H) (E.subgroupOf H)) := by
  intro E
  have he : E ≤ H := (Subgroup.map_subtype_le _).trans hz
  have hn : N.map Z.subtype ≤ E := by
    apply Subgroup.map_mono
    simpa only [QuotientGroup.ker_mk'] using
      (Subgroup.ker_le_comap (QuotientGroup.mk' N) D)
  rw [← card_part_map, Subgroup.map_subgroupOf_eq_of_le he,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe he).toEquiv]
  have hcard : Nat.card E = Nat.card D * Nat.card N := by
    unfold E
    rw [Subgroup.card_map_of_injective Z.subtype_injective,
      card_comap_mul_of_surjective _ (QuotientGroup.mk'_surjective _), QuotientGroup.ker_mk']
  have hc : Nat.card (part (part A Z) N) ≤ Nat.card (part A E) := by
    rw [← card_part_map, card_part, card_part]
    exact Nat.card_mono (Set.toFinite _) (Set.inter_subset_inter_right _ hn)
  rw [hcard, mul_assoc]
  exact Nat.mul_le_mul hD (hN.trans (Nat.mul_le_mul_left _ hc))

end BGT.Poly
