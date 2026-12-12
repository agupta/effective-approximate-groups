module
public import Cells
public import Exit

@[expose] public section
noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral Classical
variable {ι : Type} [Fintype ι]

theorem triangle {x y z : ι → ℝ} {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (p : normSq (x-y) ≤ a^2*c) (q : normSq (y-z) ≤ b^2*c) :
    normSq (x-z) ≤ (a+b)^2*c := by
  simpa only [sub_add_sub_cancel] using normSq_add ha hb hc p q

theorem normSq_comm (x y : ι → ℝ) : normSq (x-y) = normSq (y-x) := by
  unfold normSq
  exact sum_congr rfl fun i _ => sub_sq_comm _ _

variable [DecidableEq ι]

theorem shift_norm (σ : Equiv.Perm ι) (x : ι → ℝ) :
    normSq (shift σ *ᵥ x) = normSq x := by
  simp only [normSq,shift_apply]
  exact Equiv.sum_comp σ.symm (fun i => x i ^ 2)

theorem shift_mass (σ : Equiv.Perm ι) (J : Matrix ι ι ℝ) :
    mass (shift σ * J) = mass J := by
  have e (i j : ι) : (shift σ * J) i j = J (σ.symm i) j :=
    shift_apply σ (fun k => J k j) i
  simp only [mass,e]
  exact Equiv.sum_comp σ.symm (fun i => ∑ j, J i j ^ 2)

theorem projection_contract {J : Matrix ι ι ℝ} (h : J.IsHermitian) (t : ℝ) :
    OpSq (projection h t) (1^2) := by
  apply op_back
  intro i
  split <;> simp

theorem projection_commutes {J : Matrix ι ι ℝ} (h : J.IsHermitian) (t : ℝ) :
    J * (1-projection h t) = (1-projection h t) * J := by
  apply (Function.LeftInverse.injective (back_change h.eigenvectorUnitary))
  simp only [projection,change_mul,change_sub,change_back,diag_change h,
    cut,mul_sub,sub_mul,mul_one,one_mul,diagonal_mul_diagonal,mul_comm]

/-- On each input where the translation commutes with J, truncating
the shifted operator on both sides costs at most twice the threshold. -/
theorem truncate_shift {J : Matrix ι ι ℝ} (h : J.IsHermitian) {t : ℝ} (ht : 0 ≤ t)
    (σ : Equiv.Perm ι) (x : ι → ℝ) (comm : shift σ *ᵥ J *ᵥ x = J *ᵥ shift σ *ᵥ x) :
    let P := projection h t
    let M := shift σ * J
    normSq (M *ᵥ x - (P*M*P) *ᵥ x) ≤ (t+t)^2 * normSq x := by
  let P := projection h t
  let M := shift σ * J
  have res := projection_residual h ht
  apply triangle (y := P *ᵥ M *ᵥ x) ht ht (normSq_nonneg x)
  · have e := res (shift σ *ᵥ x)
    rw [shift_norm,← mulVec_mulVec,← comm,sub_mulVec,one_mulVec,mulVec_mulVec x] at e
    exact e
  · have e : P *ᵥ M *ᵥ x - (P*M*P) *ᵥ x =
        P *ᵥ shift σ *ᵥ ((1-P)*J) *ᵥ x := by
      rw [← projection_commutes h t]
      simp only [M,P,← mulVec_mulVec,sub_mulVec,one_mulVec,mulVec_sub]
    rw [e]
    have b := projection_contract h t (shift σ *ᵥ ((1-P)*J) *ᵥ x)
    rw [one_pow,one_mul,shift_norm] at b
    exact b.trans (res x)

theorem close_shifts {J : Matrix ι ι ℝ} (h : J.IsHermitian) {t : ℝ} (ht : 0 ≤ t)
    (σ τ : Equiv.Perm ι) (x : ι → ℝ)
    (cs : shift σ *ᵥ J *ᵥ x = J *ᵥ shift σ *ᵥ x)
    (ct : shift τ *ᵥ J *ᵥ x = J *ᵥ shift τ *ᵥ x)
    (bd : let P := projection h t
          OpSq (P*(shift σ*J)*P - P*(shift τ*J)*P) (t^2)) :
    normSq (shift σ *ᵥ J *ᵥ x - shift τ *ᵥ J *ᵥ x) ≤ (5*t)^2 * normSq x := by
  have a := truncate_shift h ht σ x cs
  have b := truncate_shift h ht τ x ct
  have m := bd x
  rw [sub_mulVec] at m
  have p := triangle (add_nonneg ht ht) ht (normSq_nonneg x) a m
  dsimp only at b
  rw [normSq_comm] at b
  rw [mulVec_mulVec,mulVec_mulVec,show 5*t = t+t+t+(t+t) by ring]
  exact triangle (by positivity) (by positivity) (normSq_nonneg x) p b

variable {G : Type} {L : Local G} {A : Finset G} {K : ℝ}
variable [Fintype (Window L A)] {g : G} {σ : Equiv.Perm (Window L A)}
variable (h : L.Approximate K A)
include h

theorem kernel_commute_wide (ext : Extends g σ)
    (x : Window L A → ℝ) (supp : Supported 40 x) :
    shift σ *ᵥ L.kernel A *ᵥ x = L.kernel A *ᵥ shift σ *ᵥ x := by
  funext i
  rw [shift_apply]
  change ∑ j, L.kernel A (σ.symm i) j * x j = ∑ j, L.kernel A i j * (shift σ *ᵥ x) j
  rw [← Equiv.sum_comp σ (fun j => L.kernel A i j * (shift σ *ᵥ x) j)]
  apply sum_congr rfl
  intro j _
  rw [shift_apply,Equiv.symm_apply_apply]
  by_cases z : x j = 0
  · simp [z]
  have hj := supp j z
  have sj := ext j (pad h hj (by decide) (by decide))
  have same : L.Edge A (σ.symm i) j ↔ L.Edge A i (σ j) := by
    constructor
    · intro e
      obtain ⟨a,ha,q⟩ := reverse_edge h (x := σ.symm i) (y := j) e
      have u := ext _ (pad h (joined h hj (letter ha h) (by decide) q) (by decide) (by decide))
      rw [Equiv.apply_symm_apply] at u
      obtain ⟨v,_,r⟩ := join h (σ j).property (letter ha h) (by decide)
      exact reverse_edge h (x := σ j) (y := i) ⟨a,ha,L.assoc sj q r u ▸ r⟩
    · intro e
      obtain ⟨a,ha,q⟩ := reverse_edge h (x := i) (y := σ j) e
      obtain ⟨v,hv,r⟩ := join h hj (letter ha h) (by decide)
      let y : Window L A := ⟨v,pad h hv (by decide) (by decide)⟩
      have u := ext y (pad h hv (by decide) (by decide))
      have eq : σ.symm i = y := (Equiv.symm_apply_eq _).mpr (Subtype.ext (L.assoc sj r q u))
      rw [eq]
      exact reverse_edge h (x := j) (y := y) ⟨a,ha,r⟩
  simp only [kernel,of_apply,same]

theorem kernel_supported {n : ℕ} (hn : n+1 ≤ 200)
    {b : Window L A → ℝ} (sb : Supported n b) : Supported (n+1) (L.kernel A *ᵥ b) := by
  intro i nz
  by_contra bad
  apply nz
  unfold mulVec dotProduct
  apply sum_eq_zero
  intro j _
  by_cases z : b j = 0
  · simp [z]
  have no : ¬ L.Edge A i j := by
    intro e
    obtain ⟨a,ha,q⟩ := reverse_edge h (x := i) (y := j) e
    exact bad (joined h (sb j z) (letter ha h) hn q)
  simp [kernel,no]


theorem translated_cell {s t : G} {τ π : Equiv.Perm (Window L A)}
    (et : Extends t τ) (es : Extends s σ) (ht : t ∈ A)
    (m : L.mul s (L.inv t) g) (eg : Extends g π)
    {c : ℝ} (close : ∀ y, Supported 40 y →
      normSq (shift σ *ᵥ L.kernel A *ᵥ y - shift τ *ᵥ L.kernel A *ᵥ y) ≤ c * normSq y)
    (x : Window L A → ℝ) (sx : Supported 36 x) :
    normSq (delta π (L.kernel A *ᵥ x)) ≤ c * normSq x := by
  let y := shift τ.symm *ᵥ x
  have ty : shift τ *ᵥ y = x := by funext i; simp [y,shift_apply]
  have sy : Supported 40 y := by
    intro i nz
    have b := sx (τ i) (by simpa [y,shift_apply] using nz)
    have t12 := pad h (letter ht h) (n := 12) (by decide) (by decide)
    have q := cancel_shift h t12 (τ i).property (et i (back_active h t12 et b))
    exact pad h (joined h (letter (h.1.2 t ht) h) b (by decide) q) (by decide) (by decide)
  have kt : shift τ *ᵥ L.kernel A *ᵥ y = L.kernel A *ᵥ x := by
    rw [kernel_commute_wide h et y sy,ty]
  have ks : shift σ *ᵥ L.kernel A *ᵥ y = shift π *ᵥ L.kernel A *ᵥ x := by
    have e : delta σ (L.kernel A *ᵥ y) = delta (π*τ) (L.kernel A *ᵥ y) := by
      apply delta_congr
      intro i nz
      have hi := kernel_supported h (by decide) sy i nz
      have t1 := letter ht h
      have ti := et i (pad h hi (by decide) (by decide))
      have pti := joined h t1 hi (by decide) ti
      have sgi := es i (pad h hi (by decide) (by decide))
      have undo := cancel_shift h (pad h t1 (by decide) (by decide)) (τ i).property ti
      exact Subtype.ext (L.assoc m undo (eg (τ i) (pad h pti (by decide) (by decide))) sgi).symm
    rw [← delta_apply,← delta_apply,sub_mulVec,sub_mulVec] at e
    rw [sub_right_inj.mp e,← kt]
    funext i
    simp only [shift_apply]
    rfl
  have b := close y sy
  rw [ks,kt,normSq_comm] at b
  rw [← delta_apply,sub_mulVec,one_mulVec]
  simpa only [y,shift_norm] using b

/-- All the ratios in a single large cell have small displacement on
J applied to inputs supported on A³⁶, including both cutoff weights. -/
theorem kernel_cell (hK : 1 ≤ K) {D : ℕ} (hd : 0 < D) :
    ∃ F ⊆ A, A.card ≤ cellCount (H K) D * F.card ∧
      ∀ s ∈ F, ∀ t ∈ F, ∀ g, L.mul s (L.inv t) g →
        ∀ π : Equiv.Perm (Window L A), Extends g π →
        ∀ x, Supported 36 x →
          normSq (delta π (L.kernel A *ᵥ x)) ≤ (5*(D:ℝ)⁻¹)^2 * normSq x := by
  have ex (s : G) (hs : s ∈ A) := extend_shift h
    (pad h (letter hs h) (n := 12) (by decide) (by decide))
  choose! σ ext using ex
  have hj : (L.kernel A).IsHermitian := by simpa [weighted] using hermitian h (fun _ => 1)
  have bound : mass (L.kernel A) ≤ (H K:ℝ) := by
    simpa [weighted,mass] using ((energy h (fun _ => 1) (by intro; simp)).trans (bound_H hK))
  obtain ⟨F,sub,size,close⟩ := spectral_cell hj (H_pos K) hd bound A ⟨_,h.1.1⟩
    (fun s => shift (σ s) * L.kernel A) (fun s => (shift_mass _ _).le.trans bound)
  refine ⟨F,sub,size,?_⟩
  intro s hs t ht v m π ep
  apply translated_cell h (ext t (sub ht)) (ext s (sub hs)) (sub ht) m ep
  intro y sy
  exact close_shifts hj (by positivity) _ _ y (kernel_commute_wide h (ext s (sub hs)) y sy)
    (kernel_commute_wide h (ext t (sub ht)) y sy) (close s hs t ht)

end BGT.Local.Paths
