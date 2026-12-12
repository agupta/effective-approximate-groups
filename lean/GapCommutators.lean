module
public import GapCyclic

/-! Commutator series in the ambient group. -/

@[expose] public section
noncomputable section
namespace BGT.Gap
open Subgroup

variable {G : Type} [Group G] {E H J K N : Subgroup G} {g : G}

/-- The product formula used here only needs invariance of the second input. -/
theorem comm_from_closure {S : Set G} (norm : closure S ≤ H.normalizer)
    (test : ∀ s ∈ S, ∀ h ∈ H, ⁅s,h⁆ ∈ J) : ⁅closure S,H⁆ ≤ J := by
  apply commutator_le.mpr
  intro x hx
  refine closure_induction (p := fun g _ => ∀ h ∈ H, ⁅g,h⁆ ∈ J) test ?_ ?_ ?_ hx
  · simp
  · intro a b _ hb ha' hb' y hy
    have e : ⁅a*b,y⁆ = ⁅a,b*y*b⁻¹⁆*⁅b,y⁆ := by simp only [commutatorElement_def]; group
    rw [e]
    exact J.mul_mem (ha' _ (conjugate_mem (norm hb) hy)) (hb' _ hy)
  intro a ha h y hy
  have t := h _ (conjugate_mem (H.normalizer.inv_mem (norm ha)) hy)
  rw [show ⁅a⁻¹,y⁆ = ⁅a,a⁻¹*y*(a⁻¹)⁻¹⁆⁻¹ by simp only [commutatorElement_def]; group]
  exact J.inv_mem t

theorem comm_extended (norm : extendBy N g ≤ H.normalizer)
    (base : ⁅N,H⁆ ≤ J) (test : ∀ x ∈ H, ⁅g,x⁆ ∈ J) :
    ⁅extendBy N g,H⁆ ≤ J := by
  have eq : extendBy N g = closure (insert g (N : Set G)) := by
    apply le_antisymm (extend_le (fun _ hx => subset_closure (Set.mem_insert_of_mem _ hx))
      (subset_closure (Set.mem_insert _ _)))
    rw [closure_le]
    exact Set.insert_subset (extension_mem _ _) (base_le _ _)
  rw [eq] at norm ⊢
  apply comm_from_closure norm
  intro x hx
  rcases hx with rfl|e
  · exact test
  exact commutator_le.mp base _ e

theorem comm_closed (norm : E ≤ H.normalizer) : ⁅E,H⁆ ≤ H :=
  commutator_le.mpr fun _ hg _ hh => by
    rw [commutatorElement_def]
    exact H.mul_mem (conjugate_mem (norm hg) hh) (H.inv_mem hh)

theorem normalizes_bracket (a : E ≤ H.normalizer) (b : E ≤ K.normalizer) :
    E ≤ (⁅H,K⁆).normalizer := by
  have step {s : G} (hs : s ∈ E) {x : G} (hx : x ∈ ⁅H,K⁆) : s*x*s⁻¹ ∈ ⁅H,K⁆ := by
    have le : ⁅H,K⁆ ≤ (⁅H,K⁆).comap (MulAut.conj s).toMonoidHom := by
      apply commutator_le.mpr
      intro y hy z hz
      change s*⁅y,z⁆*s⁻¹ ∈ ⁅H,K⁆
      rw [conjugate_commutatorElement]
      exact commutator_mem_commutator (conjugate_mem (a hs) hy) (conjugate_mem (b hs) hz)
    exact le hx
  intro s hs
  apply mem_normalizer_iff.mpr
  intro x
  exact ⟨step hs,fun e => by simpa [mul_assoc] using step (E.inv_mem hs) e⟩

theorem extend_normalizes (norm : g ∈ N.normalizer) : extendBy N g ≤ N.normalizer :=
  extend_le N.le_normalizer norm

theorem extend_derived (norm : g ∈ N.normalizer) :
    ⁅extendBy N g,extendBy N g⁆ ≤ N := by
  apply comm_extended (extendBy N g).le_normalizer
  · rw [commutator_comm]
    exact comm_closed (extend_normalizes norm)
  intro x hx
  obtain ⟨z,y,hy,rfl⟩ := extend_form norm hx
  have old := commutator_le.mp (comm_closed (extend_normalizes norm)) _ (extension_mem _ _) _ hy
  have e : ⁅g,g^z*y⁆ = g^z*⁅g,y⁆*(g^z)⁻¹ := by simp only [commutatorElement_def]; group
  rw [e]
  exact conjugate_mem (N.normalizer.zpow_mem norm z) old

def down (E H : Subgroup G) : ℕ → Subgroup G
  | 0 => H
  | n+1 => ⁅down E H n,E⁆

theorem down_add (E H : Subgroup G) (m n : ℕ) :
    down E H (m+n) = down E (down E H m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc,down,ih]; rfl

theorem down_first (E H : Subgroup G) (n : ℕ) :
    down E H (n+1) = down E ⁅H,E⁆ n := by rw [Nat.add_comm,down_add]; rfl

theorem down_mono (e : E ≤ J) (h : H ≤ K) (n : ℕ) :
    down E H n ≤ down J K n := by
  induction n with
  | zero => exact h
  | succ n ih => exact commutator_mono ih e

theorem normalizes_down (norm : E ≤ N.normalizer) (n : ℕ) : E ≤ (down E N n).normalizer := by
  induction n with
  | zero => exact norm
  | succ n ih => exact normalizes_bracket ih E.le_normalizer

theorem down_le (norm : E ≤ N.normalizer) (n : ℕ) : down E N n ≤ N := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [down,commutator_comm]
    exact (comm_closed (normalizes_down norm n)).trans ih

theorem down_map {G' : Type} [Group G'] (E H : Subgroup G) (f : G →* G') (n : ℕ) :
    (down E H n).map f = down (E.map f) (H.map f) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [down,map_commutator,ih]; rfl

theorem down_top (G : Type) [Group G] (n : ℕ) :
    down (⊤ : Subgroup G) ⊤ n = lowerCentralSeries G n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [down,ih]; rfl

theorem nil_iff (H : Subgroup G) : Group.IsNilpotent H ↔ ∃ n, down H H n = ⊥ := by
  have eq (n : ℕ) : down H H n = (lowerCentralSeries H n).map H.subtype := by
    rw [← down_top,down_map,← MonoidHom.range_eq_map,Subgroup.range_subtype]
  rw [nilpotent_iff_lowerCentralSeries]
  simp only [eq,Subgroup.map_eq_bot_iff,Subgroup.ker_subtype,le_bot_iff]

end BGT.Gap
