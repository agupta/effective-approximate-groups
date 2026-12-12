module
public import Kernel
public import Sylvester
public import Commutator

@[expose] public section
noncomputable section
namespace BGT.Local
open Spectral Matrix Classical
variable {G : Type} {L : Local G} {K : ℝ} {A : Finset G}

def H (K : ℝ) : ℕ := (max 2 ⌈K⌉₊)^60

theorem H_pos (K : ℝ) : 0 < H K := by
  unfold H
  exact pow_pos (by omega) _

theorem bound_H (hK : 1 ≤ K) : K^59 ≤ (H K : ℝ) := by
  unfold H
  rw [Nat.cast_pow]
  have le : K ≤ ((max 2 ⌈K⌉₊ : ℕ) : ℝ) :=
    (Nat.le_ceil K).trans (Nat.cast_le.mpr (le_max_right _ _))
  exact (pow_le_pow_left₀ (zero_le_one.trans hK) le 59).trans
    (pow_le_pow_right₀ (hK.trans le) (by decide))

/-- From the original local hypothesis, for each diagonal weight and
each reciprocal cutoff, construct the actual spectral projection.
The final inequality is the squared Frobenius form, before the
commutator is estimated by the translation of the weight. -/
theorem cutoff (hK : 1 ≤ K) (h : L.Approximate K A)
    (u : Window L A → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1)
    (D : ℕ) (hD : 0 < D) :
    letI : Fintype (Window L A) := (finite_window h).fintype
    let T := weighted u
    let v := (hermitian h u).eigenvalues
    let d := (2*(H K:ℝ)*(D:ℝ)^3)⁻¹
    ∃ t : ℝ, (D:ℝ)⁻¹ ≤ t ∧ t + d ≤ 2*(D:ℝ)⁻¹ ∧
      (∀ i, |v i| ≤ t ∨ t+d ≤ |v i|) ∧
      let P := projection (hermitian h u) t
      P * P = P ∧ star P = P ∧
      ∀ U : Matrix (Window L A) (Window L A) ℝ,
        d^2 * mass ((1-P)*U*P) ≤ mass (U*T - T*U) := by
  letI : Fintype (Window L A) := (finite_window h).fintype
  have ht := hermitian h u
  have bound := (spectral_mass ht).le.trans ((energy h u hu).trans (bound_H hK))
  obtain ⟨t,lo,hi,sep⟩ := gap ht.eigenvalues (H K) D (H_pos K) hD bound
  have hp := projection_laws ht t
  exact ⟨t,lo,hi,sep,hp.1,hp.2,fun U => sylvester ht t _ (by positivity) sep U⟩

end BGT.Local

namespace BGT.Local
open Spectral Matrix Classical
variable {G : Type} {L : Local G} {K : ℝ} {A : Finset G}

/-- Every allowed local shift has a permutation extension. For any one
of them the squared commutator bound uses only the weight displacement. -/
theorem comm_bound [Fintype (Window L A)] (h : L.Approximate K A)
    (u : Window L A → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1)
    (supp : ∀ x, u x ≠ 0 → x.val ∈ L.power A 36)
    {g : G} (hg : g ∈ L.power A 12) {σ : Equiv.Perm (Window L A)}
    (ext : Extends g σ) :
    mass (shift σ * weighted u - weighted u * shift σ) ≤
      4 * ((∑ i, (u i - u (σ i))^2) * (A.card : ℝ)⁻¹) := by
  apply Spectral.commutator (L.kernel A) σ u hu
  · intro i j
    have e : L.Edge A i j ↔ L.Edge A j i :=
      ⟨fun p => reverse_edge h (x := i) (y := j) p,fun p => reverse_edge h (x := j) (y := i) p⟩
    simp only [kernel,of_apply,e]
  · intro i j a b
    simp only [kernel,of_apply,edge_shift h hg ext i j (supp _ a) (supp _ b)]
  · intro i
    simpa [weighted] using row_energy h (fun _ => 1) (by intro; simp) i

/-- The same projection works for all g in A¹². No abstract spectral,
commutator, gap or local extension assumptions. -/
theorem leakage (hK : 1 ≤ K) (h : L.Approximate K A)
    (u : Window L A → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1)
    (supp : ∀ x, u x ≠ 0 → x.val ∈ L.power A 36)
    (D : ℕ) (hD : 0 < D) :
    letI : Fintype (Window L A) := (finite_window h).fintype
    ∃ t : ℝ, (D:ℝ)⁻¹ ≤ t ∧ t ≤ 2*(D:ℝ)⁻¹ ∧
      let P := projection (hermitian h u) t
      P * P = P ∧ star P = P ∧
      ∀ g ∈ L.power A 12, ∃ σ : Equiv.Perm (Window L A), Extends g σ ∧
        mass ((1-P)*shift σ*P) ≤ (4*(H K:ℝ)*(D:ℝ)^3)^2 *
          ((∑ i, (u i - u (σ i))^2) * (A.card : ℝ)⁻¹) := by
  letI : Fintype (Window L A) := (finite_window h).fintype
  obtain ⟨t,lo,hi,_,p,s,b⟩ := cutoff hK h u hu D hD
  have hp : 0 < (H K:ℝ) := Nat.cast_pos.mpr (H_pos K)
  refine ⟨t,lo,(le_add_of_nonneg_right (by positivity)).trans hi,p,s,?_⟩
  intro g hg
  obtain ⟨σ,ex⟩ := extend_shift h hg
  refine ⟨σ,ex,?_⟩
  have r := (b (shift σ)).trans (comm_bound h u hu supp hg ex)
  apply le_of_mul_le_mul_left _ (show 0 < ((2*(H K:ℝ)*(D:ℝ)^3)⁻¹)^2 by positivity)
  apply r.trans_eq
  field_simp
  ring
end BGT.Local
