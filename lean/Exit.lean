module
public import Displacement

@[expose] public section
noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral Classical

theorem H_large (K : ℝ) : 4096 ≤ (H K:ℝ) := by
  have b : 4096 ≤ H K := by
    exact (show 4096 ≤ (2:ℕ)^60 by decide).trans (Nat.pow_le_pow_left (le_max_left _ _) _)
  exact_mod_cast b

private theorem coarse_cost {h : ℝ} (big : 4096 ≤ h) :
    (2*((h^20)⁻¹)^2 + 2*(((h^20)⁻¹)^2*h))*(((h^2)⁻¹)⁻¹)^2 ≤ (h^8)⁻¹ := by
  have hp : 0 < h := by linarith
  have hh : 1 ≤ h := by linarith
  have e := pow_le_pow_right₀ hh (show 2 ≤ 28 by decide)
  rw [inv_inv]
  field_simp
  nlinarith

private theorem fine_cost {h j a : ℝ} (big : 4096 ≤ h) (p : 1 ≤ j*a) :
    4*(h^8)⁻¹ + 32*j^2*(64*(h^25)⁻¹*a^2) ≤ j^2*((h^3)⁻¹*a)^2 := by
  have hp : 0 < h := by linarith
  have hh : 1 ≤ h := by linarith
  have one := pow_le_pow_left₀ zero_le_one p 2
  rw [one_pow,mul_pow] at one
  have d := inv_anti₀ (pow_pos hp _) (pow_le_pow_right₀ hh (show 8 ≤ 25 by decide))
  calc
    _ ≤ 2052*(h^8)⁻¹*(j^2*a^2) := by
      linarith only [mul_le_mul_of_nonneg_left one (show 0 ≤ (h^8)⁻¹ by positivity),
        mul_le_mul_of_nonneg_right d (show 0 ≤ j^2*a^2 by positivity)]
    _ ≤ h^2*(h^8)⁻¹*(j^2*a^2) := by gcongr; nlinarith
    _ = _ := by field_simp

private theorem detect_cost {h t : ℝ} (big : 4096 ≤ h) (ht : 0 ≤ t) (hi : t ≤ 2*(h^2)⁻¹) :
    h * (2*((h^3)⁻¹)^2*h + 8*t^2) < 1 := by
  have hp : 0 < h := by linarith
  calc
    _ ≤ h * (2*((h^3)⁻¹)^2*h + 8*(2*(h^2)⁻¹)^2) := by gcongr
    _ < 1 := by
      field_simp
      nlinarith [pow_le_pow_right₀ (show 1 ≤ h by linarith) (show 2 ≤ 4 by decide)]

variable {G : Type} {L : Local G} {A : Finset G} {K : ℝ}
variable [Fintype (Window L A)] {g : G} {σ : Equiv.Perm (Window L A)}
variable (hK : 1 ≤ K) (h : L.Approximate K A)

include hK h in
theorem uniform_displacement {N : ℕ} (pos : 0 < N) (hg : g ∈ shifts L A K)
    (ext : Extends g σ) {t : ℝ} (lo : ((H K:ℝ)^2)⁻¹ ≤ t) :
    let V := shifts L A K
    let u := smooth L A V (price L V N) N.factorial
    OpSq ((1-shift σ)*projection (hermitian h u) t) (((H K:ℝ)^8)⁻¹) := by
  let V := shifts L A K
  let w := price L V N
  let f := cutoffWeight L A K N
  let u := smooth L A V w N.factorial
  let ε := ((H K:ℝ)^20)⁻¹
  have hw : ∀ a ∈ V, 0 < w a := fun a ha => (price_spec L pos a ha).2.2
  have hu : ∀ i, u i ∈ Set.Icc (0:ℝ) 1 := smooth_mem h (Nat.factorial_pos N) hw
  have su : Supported 17 u := fun x nz => pad h
    (smooth_support h (Nat.factorial_pos N) hw (fun _ hv => hv.1) x nz) (by decide) (by decide)
  have nf : normSq f ≤ (H K:ℝ) * A.card := by
    rw [← mul_one ((H K:ℝ) * A.card),← show (1:ℝ)^2 = 1 by norm_num]
    apply norm_control h hK
    intro x
    have a := weight_mem h (Nat.factorial_pos N) hw x.val
    exact (abs_of_nonneg a.1).le.trans a.2
  have du : normSq (delta σ u) ≤ (ε^2 * H K) * A.card := by
    have hs : Supported 17 f := fun x p => pad h (weight_supp h pos x p) (by decide) (by decide)
    rw [mul_assoc]
    exact (smooth_bound h hg ext hs).trans (mul_le_mul_of_nonneg_left nf (sq_nonneg _))
  have op := weighted_delta h su hu (sq_nonneg ε) (by positivity) du
    (fun _ sb => smooth_bound h hg ext sb)
  have hp : 0 < (H K:ℝ) := Nat.cast_pos.mpr (H_pos K)
  exact (lift_displacement (hermitian h u) (by positivity) lo (by positivity) op).mono
    (coarse_cost (H_large K))

include h in
theorem run_displacement {P : Matrix (Window L A) (Window L A) ℝ}
    (supp : ∀ x, Supported 36 (P *ᵥ x)) {j : ℕ} (hg : g ∈ shifts L A K)
    (ext : Extends g σ) (r : Run L (shifts L A K) g j)
    {c : ℝ} (hc : 0 ≤ c)
    (bd : ∀ z ∈ shifts L A K, ∀ τ : Equiv.Perm (Window L A), Extends z τ →
      OpSq ((1-shift τ)*P) c) :
    ∀ i ≤ j, OpSq ((1-shift (σ^i))*P) c := by
  intro i hi
  rw [op_delta]
  intro x
  by_cases e : i = 0
  · subst i
    simp [normSq,delta]
    positivity
  obtain ⟨z,hz,τ,et,eq⟩ := delta_power h hg ext r (show 0 < i by omega) hi
  rw [eq _ (supp x)]
  exact op_delta.mp (bd z hz τ et) x

omit [Fintype (Window L A)] in
/-- Each shift costs at most H⁻³ times its price divided by R.
This is simultaneous for the same spectral projection. -/
theorem priced_displacement (hK : 1 ≤ K) (h : L.Approximate K A) (N : ℕ) (pos : 0 < N) :
    letI : Fintype (Window L A) := (finite_window h).fintype
    let V := shifts L A K
    let w := price L V N
    let R := radius L A V w N.factorial
    let u := smooth L A V w N.factorial
    ∃ t : ℝ, ((H K:ℝ)^2)⁻¹ ≤ t ∧ t ≤ 2*((H K:ℝ)^2)⁻¹ ∧
      let P := projection (hermitian h u) t
      (∀ x, Supported 36 (P *ᵥ x)) ∧
      ∀ v ∈ V, ∃ σ : Equiv.Perm (Window L A), Extends v σ ∧
        OpSq ((1-shift σ)*P) ((((H K:ℝ)^3)⁻¹ / R * w v)^2) := by
  letI : Fintype (Window L A) := (finite_window h).fintype
  let V := shifts L A K
  let w := price L V N
  let R := radius L A V w N.factorial
  let u := smooth L A V w N.factorial
  have hw : ∀ v ∈ V, 0 < w v := fun v hv => (price_spec L pos v hv).2.2
  have hr : 0 < (R:ℝ) := Nat.cast_pos.mpr (radius_pos h (Nat.factorial_pos N) hw)
  have big := H_large K
  have hp : 0 < (H K:ℝ) := by linarith
  obtain ⟨t,lo,hi,idem,_,leak⟩ := priced_leakage hK h N pos
  push_cast at lo hi
  let P := projection (hermitian h u) t
  have su : Supported 36 u := fun x nz => pad h
    (smooth_support h (Nat.factorial_pos N) hw (fun _ hv => hv.1) x nz) (by decide) (by decide)
  have supp : ∀ x, Supported 36 (P *ᵥ x) :=
    projection_support h su (lt_of_lt_of_le (by positivity) lo)
  refine ⟨t,lo,hi,supp,?_⟩
  intro v hv
  obtain ⟨σ,ext,bd⟩ := leak v hv
  refine ⟨σ,ext,op_delta.mpr ?_⟩
  intro x
  let j := longest L V N v
  have hj : 0 < j := (price_spec L pos v hv).1
  have pc : 1 ≤ (j:ℝ) * ((w v:ℝ)/R) := by
    rw [← mul_div_assoc,one_le_div hr,mul_comm]
    have rc : R ≤ N.factorial := least_le (.inl rfl)
    exact_mod_cast rc.trans_eq (price_spec L pos v hv).2.1.symm
  have run := run_displacement h supp hv ext (longest_spec L V N v).2.1
    (by positivity : 0 ≤ ((H K:ℝ)^8)⁻¹) (fun _ hz _ ez => uniform_displacement hK h pos hz ez lo)
  have small : ((H K:ℝ)^8)⁻¹ ≤ 1/8 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) ((by linarith : (8:ℝ) ≤ H K).trans
      (le_self_pow₀ (by linarith) (by decide)))
  have av := compression_average P idem σ j small run bd x
  apply le_of_mul_le_mul_left _ (show 0 < (j:ℝ)^2 by positivity)
  refine av.trans ?_
  rw [← mul_assoc ((j:ℝ)^2),div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (fine_cost big pc) (normSq_nonneg x)

omit [Fintype (Window L A)] in
/-- The normalized exit radius is one, for every positive finite cap. -/
theorem radius_eq (hK : 1 ≤ K) (h : L.Approximate K A) (N : ℕ) (pos : 0 < N) :
    letI : Fintype (Window L A) := (finite_window h).fintype
    let V := shifts L A K
    radius L A V (price L V N) N.factorial = N.factorial := by
  letI : Fintype (Window L A) := (finite_window h).fintype
  let V := shifts L A K
  let w := price L V N
  let R := radius L A V w N.factorial
  let u := smooth L A V w N.factorial
  rcases exit_obstruction hK h N pos with full | ⟨g,_,path,_,⟨σ,ext⟩,ob⟩
  · exact full
  obtain ⟨t,lo,hi,supp,step⟩ := priced_displacement hK h N pos
  have hw : ∀ v ∈ V, 0 < w v := fun v hv => (price_spec L pos v hv).2.2
  have hr : 0 < (R:ℝ) := Nat.cast_pos.mpr (radius_pos h (Nat.factorial_pos N) hw)
  have disp := walk_displacement h supp hw (by positivity) step path
    (cap := N.factorial) le_rfl ext
  rw [div_mul_cancel₀ _ hr.ne'] at disp
  have hu : ∀ i, u i ∈ Set.Icc (0:ℝ) 1 := smooth_mem h (Nat.factorial_pos N) hw
  have bound := op_of_mass ((energy h u hu).trans (bound_H hK))
  have ht := le_trans (by positivity : 0 ≤ ((H K:ℝ)^2)⁻¹) lo
  have d := lower_displacement (hermitian h u) ht (sq_nonneg _) bound disp
  exact False.elim ((not_lt_of_ge (ob σ ext _ d)) (detect_cost (H_large K) ht hi))

end BGT.Local.Paths
