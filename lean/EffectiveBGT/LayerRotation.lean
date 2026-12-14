module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.Tactic.TypeStar

/-!
# Rotating lower central layers

All series here start with the whole input subgroup in degree zero, as
in Mathlib. In particular `layer H r` means the usual γ_{r+1}(H), viewed
in the original ambient group. The two nested subgroups can be nonnormal.
-/

@[expose] public noncomputable section

namespace BGT.Poly

variable {G Q : Type*} [Group G] [Group Q]

/-- Three subgroups modulo an arbitrary normal subgroup. -/
theorem rotate_mod {A B C D : Subgroup G} [D.Normal]
    (h₁ : ⁅⁅B,C⁆,A⁆ ≤ D) (h₂ : ⁅⁅C,A⁆,B⁆ ≤ D) : ⁅⁅A,B⁆,C⁆ ≤ D := by
  let f := QuotientGroup.mk' D
  have he (S : Subgroup G) : S ≤ D ↔ S.map f = ⊥ := by
    rw [Subgroup.map_eq_bot_iff, show f.ker = D from QuotientGroup.ker_mk' _]
  rw [he, Subgroup.map_commutator, Subgroup.map_commutator] at h₁ h₂ ⊢
  exact Subgroup.commutator_commutator_eq_bot_of_rotate h₁ h₂

theorem lower_comm_le (G : Type*) [Group G] (i j : ℕ) :
    ⁅(⊤ : Subgroup G).lowerCentralSeries i, (⊤ : Subgroup G).lowerCentralSeries j⁆ ≤ (⊤ : Subgroup G).lowerCentralSeries (i + j + 1) := by
  induction j generalizing i with
  | zero => exact le_rfl
  | succ j ih =>
    rw [Subgroup.commutator_comm]
    change ⁅⁅(⊤ : Subgroup G).lowerCentralSeries j, (⊤ : Subgroup G)⁆, (⊤ : Subgroup G).lowerCentralSeries i⁆ ≤ _
    apply rotate_mod
    · rw [Subgroup.commutator_comm (⊤ : Subgroup G),
        show i + j.succ + 1 = i + 1 + j + 1 by omega]
      exact ih (i + 1)
    · exact Subgroup.commutator_mono (ih i) (le_refl ⊤)

/-- The lower central series of `H` as subgroups of the ambient group. -/
def layer (H : Subgroup G) : ℕ → Subgroup G
  | 0 => H
  | n + 1 => ⁅layer H n, H⁆

@[simp] theorem layer_zero (H : Subgroup G) : layer H 0 = H := rfl
theorem layer_succ (H : Subgroup G) (i : ℕ) : layer H (i+1) = ⁅layer H i, H⁆ := rfl

theorem layer_mono {H K : Subgroup G} (h : H ≤ K) (i : ℕ) : layer H i ≤ layer K i := by
  induction i with
  | zero => exact h
  | succ _ ih => exact Subgroup.commutator_mono ih h

theorem layer_map (H : Subgroup G) (f : G →* Q) (i : ℕ) :
    layer (H.map f) i = (layer H i).map f := by
  induction i with
  | zero => rfl
  | succ _ ih => rw [layer_succ, ih, layer_succ, Subgroup.map_commutator]

theorem layer_top (G : Type*) [Group G] (i : ℕ) :
    layer (⊤ : Subgroup G) i = (⊤ : Subgroup G).lowerCentralSeries i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [layer_succ, ih]; rfl

theorem layer_eq_map (H : Subgroup G) (i : ℕ) :
    layer H i = ((⊤ : Subgroup H).lowerCentralSeries i).map H.subtype := by
  rw [← layer_top, ← layer_map, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

theorem layer_le (H : Subgroup G) (i : ℕ) : layer H i ≤ H := by
  rw [layer_eq_map]
  exact Subgroup.map_subtype_le _

theorem layer_comm_le (H : Subgroup G) (i j : ℕ) :
    ⁅layer H i, layer H j⁆ ≤ layer H (i + j + 1) := by
  rw [layer_eq_map, layer_eq_map H j, layer_eq_map H (i + j + 1), ← Subgroup.map_commutator]
  exact Subgroup.map_mono (lower_comm_le H i j)

/-- Move the commutator one input at a time from the large group to the
small group. Normality is needed only for the target. -/
theorem layer_rotate_aux {H L D : Subgroup G} [D.Normal] (h : L ≤ H) (i j : ℕ)
    (hd : ⁅layer H (i + j), L⁆ ≤ D) : ⁅layer L j, layer H i⁆ ≤ D := by
  induction j generalizing i with
  | zero => rw [Subgroup.commutator_comm]; exact hd
  | succ j ih =>
    rw [layer_succ]
    apply rotate_mod
    · rw [Subgroup.commutator_comm, Subgroup.commutator_comm L]
      apply le_trans (Subgroup.commutator_mono (le_refl _) (Subgroup.commutator_mono le_rfl h))
      exact ih (i + 1) (by rwa [show i + 1 + j = i + j.succ by omega])
    · apply le_trans (Subgroup.commutator_mono _ (le_refl L)) hd
      exact (Subgroup.commutator_mono le_rfl (layer_mono h j)).trans (layer_comm_le H i j)

theorem layer_rotate {H L D : Subgroup G} [D.Normal] (h : L ≤ H) {j : ℕ}
    (hd : ⁅layer H j, L⁆ ≤ D) : ⁅layer L j, H⁆ ≤ D :=
  layer_rotate_aux h 0 j (by rwa [zero_add])

theorem class_quotient_of_layer [Group.IsNilpotent G] (H D : Subgroup G) [D.Normal]
    {j : ℕ} (h : layer H j ≤ D) : Group.nilpotencyClass (H ⧸ D.subgroupOf H) ≤ j := by
  apply Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp
  let f := QuotientGroup.mk' (D.subgroupOf H)
  have he := Subgroup.map_top_of_surjective f (QuotientGroup.mk'_surjective _)
  rw [← layer_top, ← he, layer_map, Subgroup.map_eq_bot_iff,
    show f.ker = D.subgroupOf H from QuotientGroup.ker_mk' _, layer_top]
  rw [layer_eq_map] at h
  exact Subgroup.map_le_iff_le_comap.mp h

end BGT.Poly
