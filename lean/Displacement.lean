module
public import Bounds
public import Detection

@[expose] public section
noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral Classical
variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
theorem delta_congr (σ τ : Equiv.Perm ι) (x : ι → ℝ)
    (eq : ∀ i, x i ≠ 0 → σ i = τ i) : delta σ x = delta τ x := by
  funext i
  unfold delta
  by_cases a : x (σ.symm i) = 0
  · by_cases c : x (τ.symm i) = 0
    · rw [a,c]
    have w := eq _ c
    rw [Equiv.apply_symm_apply] at w
    rw [(Equiv.symm_apply_eq _).mpr w.symm]
  have w := eq _ a
  rw [Equiv.apply_symm_apply] at w
  rw [(Equiv.eq_symm_apply _).mpr w.symm]

theorem delta_mul (σ τ : Equiv.Perm ι) (x : ι → ℝ) {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (p : normSq (delta σ x) ≤ a^2*c) (q : normSq (delta τ x) ≤ b^2*c) :
    normSq (delta (σ * τ) x) ≤ (a+b)^2*c := by
  have e : delta (σ * τ) x = delta σ x + fun i => delta τ x (σ.symm i) := by
    funext i
    change x i - x (τ.symm (σ.symm i)) = x i - x (σ.symm i) + (x (σ.symm i) - _)
    ring
  rw [e]
  apply normSq_add ha hb hc p
  exact (Equiv.sum_comp σ.symm (fun i => (delta τ x i)^2)).le.trans q

variable {G : Type} {L : Local G} {A : Finset G} {K : ℝ}
variable [Fintype (Window L A)] {g : G} {σ : Equiv.Perm (Window L A)}
variable {u : Window L A → ℝ}

theorem weighted_apply (x : Window L A → ℝ) (i : Window L A) :
    (weighted u *ᵥ x) i = u i * (L.kernel A *ᵥ (fun j => u j * x j)) i := by
  simp [mulVec,dotProduct,weighted,mul_sum,mul_assoc]

theorem projection_support (h : L.Approximate K A) {n : ℕ} (supp : Supported n u)
    {t : ℝ} (ht : 0 < t) (x : Window L A → ℝ) :
    Supported n (projection (hermitian h u) t *ᵥ x) := by
  obtain ⟨B,e,_⟩ := projection_factor (hermitian h u) ht le_rfl
  rw [e,← mulVec_mulVec]
  intro i hi
  apply supp
  intro z
  exact hi (by rw [weighted_apply,z,zero_mul])

/-- Differentiate the two outer weights and the averaging operator.
The change of the output weight uses the squared row bound of J. -/
theorem weighted_delta (h : L.Approximate K A) {n : ℕ} (supp : Supported n u)
    (hu : ∀ i, u i ∈ Set.Icc (0:ℝ) 1) {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s)
    (du : normSq (delta σ u) ≤ s * A.card)
    (dj : ∀ b : Window L A → ℝ, Supported n b →
      normSq (delta σ (L.kernel A *ᵥ b)) ≤ c * normSq b) :
    OpSq ((1-shift σ)*weighted u) (2*c + 2*s) := by
  rw [op_delta]
  intro x
  let b := fun i => u i * x i
  let y := L.kernel A *ᵥ b
  have ub : ∀ i, |u i| ≤ 1 := fun i => (abs_of_nonneg (hu i).1).le.trans (hu i).2
  have nb : normSq b ≤ normSq x := by simpa using normSq_diag ub x
  have sb : Supported n b := fun i nz => supp i (left_ne_zero_of_mul nz)
  have bd : normSq (fun i => u i * delta σ y i) ≤ c * normSq b :=
    (show normSq (fun i => u i * delta σ y i) ≤ normSq (delta σ y) by
      simpa using normSq_diag ub (delta σ y)).trans (dj b sb)
  have row (i : Window L A) : y i ^ 2 ≤ (A.card:ℝ)⁻¹ * normSq b := by
    refine (sum_mul_sq_le_sq_mul_sq univ (L.kernel A i) b).trans ?_
    apply mul_le_mul_of_nonneg_right _ (normSq_nonneg _)
    simpa [weighted] using row_energy h (fun _ => 1) (by intro; simp) i
  have err : normSq (fun i => -(delta σ u i) * y (σ.symm i)) ≤ s * normSq b := by
    calc
      _ ≤ normSq (delta σ u) * ((A.card:ℝ)⁻¹ * normSq b) := by
        unfold normSq
        rw [sum_mul]
        apply sum_le_sum
        intro i _
        rw [mul_pow,neg_sq]
        exact mul_le_mul_of_nonneg_left (row _) (sq_nonneg _)
      _ ≤ (s * A.card) * ((A.card:ℝ)⁻¹ * normSq b) :=
        mul_le_mul_of_nonneg_right du (mul_nonneg (by positivity) (normSq_nonneg _))
      _ = _ := by have := card_pos h; field_simp
  have e : delta σ (weighted u *ᵥ x) =
      (fun i => u i * delta σ y i) - (fun i => -(delta σ u i) * y (σ.symm i)) := by
    funext i
    simp only [delta,weighted_apply,Pi.sub_apply,y,b]
    ring
  rw [e]
  refine (norm_sub _ _).trans ?_
  linarith only [bd,err,mul_le_mul_of_nonneg_left nb hc,mul_le_mul_of_nonneg_left nb hs]

variable {P : Matrix (Window L A) (Window L A) ℝ}

theorem displacement_mul (h : L.Approximate K A)
    (supp : ∀ x, Supported 36 (P *ᵥ x)) {v w : G} (hg : g ∈ L.power A 12)
    {τ π : Equiv.Perm (Window L A)} (ev : Extends v σ) (eg : Extends g τ)
    (ew : Extends w π) (m : L.mul v g w) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (p : OpSq ((1-shift σ)*P) (a^2)) (q : OpSq ((1-shift τ)*P) (b^2)) :
    OpSq ((1-shift π)*P) ((a+b)^2) := by
  rw [op_delta]
  intro x
  have eq : delta π (P *ᵥ x) = delta (σ*τ) (P *ᵥ x) := by
    apply delta_congr
    intro i nz
    have hi := supp x i nz
    have hi' := pad h hi (n := 48) (by decide) (by decide)
    have t := eg i hi'
    exact Subtype.ext (L.assoc m t (ew i hi') (ev (τ i) (joined h hg hi (by decide) t)))
  rw [eq]
  exact delta_mul _ _ _ ha hb (normSq_nonneg _) (op_delta.mp p _) (op_delta.mp q _)

/-- The path can have arbitrarily many steps. Only the proper prefixes
need to lie inside A⁸, and the final displacement is independent of
the permutation extension at the endpoint. -/
theorem walk_displacement (h : L.Approximate K A)
    (supp : ∀ x, Supported 36 (P *ᵥ x)) {V : Set G} {w : G → ℕ} {cap : ℕ}
    (pos : ∀ v ∈ V, 0 < w v) {a : ℝ} (ha : 0 ≤ a)
    (step : ∀ v ∈ V, ∃ τ : Equiv.Perm (Window L A), Extends v τ ∧
      OpSq ((1-shift τ)*P) ((a * w v)^2))
    {n : ℕ} (path : L.Walk A V w L.e g n) (le : n ≤ radius L A V w cap)
    (ext : Extends g σ) : OpSq ((1-shift σ)*P) ((a*n)^2) := by
  induction path generalizing σ with
  | nil =>
    rw [op_delta]
    intro x
    have e : delta σ (P *ᵥ x) = delta 1 (P *ᵥ x) :=
      delta_congr _ _ _ fun i nz => Subtype.ext
        (L.unique (ext i (pad h (supp x i nz) (by decide) (by decide))) (L.left _))
    rw [e]
    simp [normSq,delta]
  | @step x y v n prev hv m _ ih =>
    have pv := pos v hv
    have hx := pad h (safe (cap := cap) prev (by omega)) (n := 12) (by decide) (by decide)
    obtain ⟨τ,et⟩ := extend_shift h hx
    obtain ⟨π,ep,p⟩ := step v hv
    rw [Nat.cast_add,mul_add,add_comm]
    exact displacement_mul h supp hx ep et ext m (by positivity) (by positivity)
      p (ih (by omega) et)

end BGT.Local.Paths
