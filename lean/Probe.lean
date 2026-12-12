module
public import KernelCell

@[expose] public section
noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral Classical
variable {G : Type} {L : Local G} {A : Finset G} {K : ℝ}
variable [Fintype (Window L A)] {g : G} {σ : Equiv.Perm (Window L A)}

def Probe (σ : Equiv.Perm (Window L A)) (c : ℝ) :=
  ∀ x, Supported 24 x → normSq (delta σ (L.kernel A *ᵥ x)) ≤ c^2 * normSq x

def restrict24 (x : Window L A → ℝ) (i : Window L A) : ℝ :=
  if i.val ∈ L.power A 24 then x i else 0

theorem restrict_norm (x : Window L A → ℝ) : normSq (restrict24 x) ≤ normSq x := by
  apply sum_le_sum
  intro i _
  simp only [restrict24]
  split <;> simp [sq_nonneg]

omit [Fintype (Window L A)] in
theorem restrict_support (x : Window L A → ℝ) : Supported 24 (restrict24 x) := by
  intro i hi
  by_contra b
  simp [restrict24,b] at hi

variable (h : L.Approximate K A)
include h

theorem plateau_apply (hg : g ∈ L.power A 4) (ext : Extends g σ)
    (u : Window L A → ℝ) (flat : ∀ i : Window L A, i.val ∈ L.power A 28 → u i = 1)
    (x : Window L A → ℝ) :
    difference L A g *ᵥ x = -restrict24 (delta σ (weighted u *ᵥ restrict24 x)) := by
  funext i
  simp only [Pi.neg_apply,delta,restrict24]
  by_cases hi : i.val ∈ L.power A 24
  · have inv := back_active h (pad h hg (by decide) (by decide)) ext (x := σ.symm i)
      (by rw [Equiv.apply_symm_apply]; exact pad h hi (by decide) (by decide))
    have q := ext (σ.symm i) inv
    rw [Equiv.apply_symm_apply] at q
    have r := cancel_shift h (pad h hg (by decide) (by decide)) i.property q
    have hi' := joined h (inverse_power h hg (by decide)) hi (by decide) r
    rw [if_pos hi,neg_sub]
    simp only [mulVec,dotProduct,← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    by_cases hj : j.val ∈ L.power A 24
    · have e := edge_shift h (pad h hg (by decide) (by decide)) ext (σ.symm i) j
        (by rw [Equiv.apply_symm_apply]; exact pad h hi (by decide) (by decide))
        (pad h hj (by decide) (by decide))
      rw [Equiv.apply_symm_apply] at e
      simp only [weighted,of_apply,flat _ hi',flat i (pad h hi (by decide) (by decide)),
        flat j (pad h hj (by decide) (by decide)),one_mul,mul_one,difference,
        if_pos (And.intro hi hj),shifted_entry h ext i j hj,restrict24,if_pos hj,kernel,e,sub_mul]
    simp [difference,restrict24,hj]
  simp [mulVec,dotProduct,difference,hi]

theorem plateau (hg : g ∈ L.power A 4) (ext : Extends g σ)
    (u : Window L A → ℝ) (flat : ∀ i : Window L A, i.val ∈ L.power A 28 → u i = 1)
    (op : ∀ x, Supported 24 x →
      normSq (delta σ (weighted u *ᵥ x)) ≤ (((H K:ℝ)^20)⁻¹)^2 * normSq x) :
    g ∈ shifts L A K := by
  refine ⟨hg,?_⟩
  intro x
  rw [plateau_apply h hg ext u flat]
  simp only [normSq,Pi.neg_apply,neg_sq]
  exact (restrict_norm _).trans ((op _ (restrict_support x)).trans
    (mul_le_mul_of_nonneg_left (restrict_norm x) (sq_nonneg _)))

theorem probe_mul {v w : G} (hg : g ∈ L.power A 12)
    {τ π : Equiv.Perm (Window L A)} (ev : Extends v σ) (eg : Extends g τ)
    (ew : Extends w π) (m : L.mul v g w) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (p : Probe σ a) (q : Probe τ b) : Probe π (a+b) := by
  intro x sx
  have eq : delta π (L.kernel A *ᵥ x) = delta (σ*τ) (L.kernel A *ᵥ x) := by
    apply delta_congr
    intro i nz
    have hi := pad h (kernel_supported h (by decide) sx i nz) (n := 36) (by decide) (by decide)
    have hi' := pad h hi (n := 48) (by decide) (by decide)
    have t := eg i hi'
    exact Subtype.ext (L.assoc m t (ew i hi') (ev (τ i) (joined h hg hi (by decide) t)))
  rw [eq]
  exact delta_mul _ _ _ ha hb (normSq_nonneg _) (p _ sx) (q _ sx)

omit [Fintype (Window L A)] h in
theorem kernel_unweighted : weighted (L := L) (A := A) (fun _ => 1) = L.kernel A := by
  ext
  simp [weighted]

theorem probe_detect (hK : 1 ≤ K) (ext : Extends g σ) {c : ℝ}
    (small : (H K:ℝ)*c^2 < 1) (probe : Probe σ c) : g ∈ L.power A 4 := by
  let u := fun _ : Window L A => (1:ℝ)
  let a := L.indicator A
  let f := weighted u *ᵥ a
  by_contra bad
  have disjoint : ∀ x, f x ≠ 0 → f (σ x) = 0 := by
    intro x hx
    by_contra hy
    have hx' := test_support h u hx
    exact bad (overlap h hx' (test_support h u hy) (ext x (pad h hx' (by decide) (by decide))))
  have lb : normSq f ≤ normSq (delta σ f) := by
    unfold normSq
    rw [← Equiv.sum_comp σ (fun i => (delta σ f) i ^ 2)]
    apply sum_le_sum
    intro i _
    by_cases hi : f i = 0
    · rw [hi]; simp [sq_nonneg]
    simp [delta,disjoint i hi]
  have norm : normSq a = (A.card:ℝ) := by
    rw [← test_mass h]
    exact sum_congr rfl (fun i _ => by simp [a,indicator])
  have sa : Supported 24 a := by
    intro i hi
    have hi' : i.val ∈ A := by simpa [a,indicator] using hi
    exact pad h (letter hi' h) (by decide) (by decide)
  have bd : normSq (delta σ f) ≤ c^2 * A.card := by
    unfold f u
    rw [kernel_unweighted,← norm]
    exact probe a sa
  have lo := (test_lower h u (fun _ _ => rfl) hK).trans
    (mul_le_mul_of_nonneg_left (lb.trans bd) (Nat.cast_nonneg _))
  rw [← mul_assoc] at lo
  exact (not_lt_of_ge lo) (mul_lt_of_lt_one_left (card_pos h) small)

theorem probe_shift (hK : 1 ≤ K) (ext : Extends g σ) {c : ℝ}
    (hc : 0 ≤ c) (small : c ≤ ((H K:ℝ)^20)⁻¹) (probe : Probe σ c) : g ∈ shifts L A K := by
  have big := H_large K
  have hp : 1 < (H K:ℝ) := by linarith
  have tiny : (H K:ℝ) * c^2 < 1 := by
    calc
      _ ≤ (H K:ℝ) * ((H K:ℝ)⁻¹)^2 := by
        have le := small.trans (inv_anti₀ (by linarith : 0 < (H K:ℝ))
          (le_self_pow₀ hp.le (by decide)))
        gcongr
      _ < 1 := by field_simp; exact hp
  apply plateau h (probe_detect h hK ext tiny probe) ext (fun _ => 1) (by intros; rfl)
  intro x sx
  rw [kernel_unweighted]
  exact (probe x sx).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hc small _) (normSq_nonneg x))
end BGT.Local.Paths
