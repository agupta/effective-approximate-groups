module
public import Costs

@[expose] public section
noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral Classical
variable {G : Type} {L : Local G} {A : Finset G} {K : ℝ} [Fintype (Window L A)]
variable {g : G} {σ : Equiv.Perm (Window L A)}
variable (h : L.Approximate K A)

def second (t : ℝ) := projection (hermitian h (broad L A K)) t

variable (hK : 1 ≤ K) {t : ℝ} (lo : ((H K:ℝ)^30)⁻¹ ≤ t) (hi : t ≤ 2*((H K:ℝ)^30)⁻¹)
include h hK

theorem broad_change (hg : g ∈ shifts L A K) (ext : Extends g σ)
    {j : ℕ} (pos : 0 < j) (run : Run L (shifts L A K) g j) :
    normSq (delta σ (broad L A K)) ≤ ((H K:ℝ)*((j:ℝ)⁻¹)^2) * A.card :=
  (norm_control h hK (broad_lipschitz h hK hg ext pos run)).trans_eq (by ring)

include lo

theorem second_support (x : Window L A → ℝ) : Supported 36 (second h t *ᵥ x) :=
  projection_support h (broad_support h hK) (lt_of_lt_of_le
    (inv_pos.mpr (pow_pos (Nat.cast_pos.mpr (H_pos K)) _)) lo) x

include hi in
theorem second_detect (hg : g ∈ L.power A 12)
    (b : gauge (second h t) g ≤ 200 * scale K) : g ∈ shifts L A K := by
  let u := broad L A K
  have hu : ∀ i, u i ∈ Set.Icc (0:ℝ) 1 := fun i => plateau_mem i.val
  have ht := le_trans (by positivity : 0 ≤ ((H K:ℝ)^30)⁻¹) lo
  obtain ⟨τ,ext⟩ := extend_shift h hg
  have op := (lower_displacement (hermitian h u) ht (sq_nonneg _)
    (op_of_mass ((energy h u hu).trans (bound_H hK))) (gauge_op ext b)).mono
    (test_cost (H_large K) ht hi)
  have flat : ∀ i : Window L A, i.val ∈ L.power A 28 → u i = 1 := broad_one h
  have sm := detect hK h u (fun i a => flat i (pad h a (by decide) (by decide))) ext
    (test_small (H_large K)) op
  exact plateau h sm ext u flat (fun x _ => op_delta.mp op x)

theorem second_dense {n : ℕ} (hn : 0 < n) :
    ∃ F ⊆ A, A.card ≤ coverCount K n * F.card ∧
      ∀ s ∈ F, ∀ b ∈ F, ∀ g, L.mul s (L.inv b) g →
        gauge (second h t) g ≤ (n:ℝ)⁻¹ * scale K := by
  let j := testLength K * n
  let d := resolution K n
  have hp : 0 < (H K:ℝ) := Nat.cast_pos.mpr (H_pos K)
  have hj : 0 < j := Nat.mul_pos (testLength_pos K) hn
  have hd : 0 < d := Nat.mul_pos (Nat.mul_pos (by decide) hj) (pow_pos (H_pos K) _)
  have ej : (j:ℝ) = (H K:ℝ)^120*n := by simp [j,testLength]
  have ed : (d:ℝ) = 5*(j:ℝ)*(H K:ℝ)^20 := by simp [j,d,resolution]
  obtain ⟨cost,bd⟩ := dense_cost (H_large K) (Nat.cast_pos.mpr hn) ej ed
  obtain ⟨F,sub,size,r⟩ := cell_runs h hK hd cost
  refine ⟨F,sub,size,?_⟩
  intro s hs b hb v m
  obtain ⟨run,e⟩ := r s hs b hb v m
  obtain ⟨z,hz,p⟩ := run 1 le_rfl hj
  have hv : v ∈ shifts L A K := p.single L ▸ hz
  obtain ⟨τ,ext⟩ := extend_shift h (pad h hv.1 (n := 12) (by decide) (by decide))
  have du := broad_change h hK hv ext hj run
  have op := weighted_delta h (broad_support h hK) (fun i => plateau_mem i.val)
    (sq_nonneg _) (by positivity) du (e τ ext)
  have q := lift_displacement (hermitian h (broad L A K)) (by positivity) lo (by positivity) op
  exact gauge_of_op h (second_support h hK lo) ext
    (mul_nonneg (by positivity) (scale_pos K).le) (q.mono bd)

theorem second_sharp_aux {j : ℕ} (hj : 0 < j)
    (hg : g ∈ shifts L A K) (run : Run L (shifts L A K) g j)
    (bd : ∀ z, ∀ i, 1 ≤ i → i ≤ j → L.Product (List.replicate i g) z →
      gauge (second h t) z ≤ 100 * scale K) (ext : Extends g σ)
    (leak : OpSq ((1-second h t)*shift σ*second h t)
      ((4*(H K:ℝ)*((H K:ℝ)^30)^3)^2 *((H K:ℝ)*((j:ℝ)⁻¹)^2))) :
    gauge (second h t) g ≤ ((testLength K:ℝ)/j)*scale K := by
  let P := second h t
  have supp := second_support h hK lo
  have steps : ∀ i ≤ j, OpSq ((1-shift (σ^i))*P) ((100 * scale K)^2) := by
    intro i le
    rw [op_delta]
    intro x
    by_cases e : i = 0
    · subst i; simp [normSq,delta]; positivity
    have pos : 1 ≤ i := by omega
    obtain ⟨z,hz,prod⟩ := run i pos le
    obtain ⟨τ,et⟩ := extend_shift h (pad h hz.1 (n := 12) (by decide) (by decide))
    have rs : Run L (L.power A 4) g i := by
      intro k hk lk
      obtain ⟨a,ha,pa⟩ := run k hk (lk.trans le)
      exact ⟨a,ha.1,pa⟩
    have eq : delta (σ^i) (P *ᵥ x) = delta τ (P *ᵥ x) := by
      apply delta_congr
      intro y nz
      have hy := supp x y nz
      exact Subtype.ext (L.unique (power_action h hg.1 ext prod rs y hy)
        (et y (pad h hy (by decide) (by decide))))
    rw [eq]
    exact op_delta.mp (gauge_op et (bd z i pos le prod)) x
  have hp := scale_pos K
  apply gauge_of_op h supp ext (by positivity)
  rw [op_delta]
  intro x
  have av := compression_average P (projection_laws _ _).1 σ j (run_small (H_large K)) steps leak x
  apply le_of_mul_le_mul_left _ (show 0 < (j:ℝ)^2 by positivity)
  rw [← mul_assoc ((j:ℝ)^2)]
  refine av.trans (mul_le_mul_of_nonneg_right ?_ (normSq_nonneg x))
  unfold testLength scale
  rw [Nat.cast_pow]
  exact sharp_cost (H_large K) (Nat.cast_pos.mpr hj)

end BGT.Local.Paths

namespace BGT.Local.Paths
open Matrix Finset Spectral Classical
variable {G : Type} {L : Local G} {A : Finset G} {K : ℝ}

structure Model (L : Local G) (A : Finset G) [Fintype (Window L A)] (K : ℝ)
    extends Tests L A K where
  P : Matrix (Window L A) (Window L A) ℝ
  support : ∀ x, Supported 36 (P *ᵥ x)
  contract : OpSq P (1^2)
  formula : ∀ g, gauge P g = q g * scale K

/-- The second projection gives one normalized length at all scales.
Neither an abstract trace nor a power-increment hypothesis is required. -/
theorem model_exists (hK : 1 ≤ K) (h : L.Approximate K A) :
    letI : Fintype (Window L A) := (finite_window h).fintype
    Nonempty (Model L A K) := by
  letI : Fintype (Window L A) := (finite_window h).fintype
  let u := broad L A K
  obtain ⟨t,lo,hi,_,_,leak⟩ := operator_leakage hK h u
    (fun i => plateau_mem i.val) (broad_support h hK) (H K ^ 30) (pow_pos (H_pos K) _)
  push_cast at lo hi
  let P := second h t
  let q := fun g => gauge P g / scale K
  have hp := scale_pos K
  have supp := second_support h hK lo
  have enter (x : G) (hx : x ∈ L.power A 12) (b : q x ≤ 200) : x ∈ shifts L A K :=
    second_detect h hK lo hi hx ((div_le_iff₀ hp).mp b)
  refine ⟨⟨⟨q,fun g => div_nonneg (gauge_nonneg P g) hp.le,?_,?_,?_,?_,?_,?_⟩,
    P,supp,projection_contract _ _,fun _ => (div_mul_cancel₀ _ hp.ne').symm⟩⟩
  · unfold q
    rw [gauge_zero h supp,zero_div]
  · intro g hg
    unfold q
    rw [gauge_inv h supp hg]
  · intro x y z hx hy m
    unfold q
    rw [← add_div]
    exact div_le_div_of_nonneg_right (gauge_add h supp hx hy m) hp.le
  · exact fun hg b => (enter _ hg b).1
  · intro g j hj r
    have run : Run L (shifts L A K) g j := by
      intro i pi li
      obtain ⟨z,⟨hz,b⟩,p⟩ := r i pi li
      exact ⟨z,enter z (pad h hz (by decide) (by decide)) (b.trans (by norm_num)),p⟩
    obtain ⟨z,hz,p⟩ := run 1 le_rfl hj
    have hg : g ∈ shifts L A K := p.single L ▸ hz
    obtain ⟨σ,ext,bd⟩ := leak g (pad h hg.1 (by decide) (by decide))
    apply (div_le_iff₀ hp).mpr
    apply second_sharp_aux h hK lo hj hg run _ ext
    · have e : (∑ i, (u i - u (σ i))^2) = normSq (delta σ u) := by
        unfold normSq
        rw [← Equiv.sum_comp σ (fun i => delta σ u i ^ 2)]
        exact sum_congr rfl fun i _ => by simp [delta,sub_sq_comm]
      rw [e,Nat.cast_pow] at bd
      have hn := card_pos h
      refine bd.mono (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      have c := broad_change h hK hg ext hj run
      exact (mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ (A.card:ℝ)⁻¹)).trans_eq
        (by field_simp)
    · intro v i pi li prod
      obtain ⟨a,⟨_,b⟩,pa⟩ := r i pi li
      rw [prod.unique L pa]
      exact (div_le_iff₀ hp).mp b
  · intro n hn
    obtain ⟨F,sub,size,b⟩ := second_dense h hK lo hn
    exact ⟨F,sub,size,fun s hs a ha g m => (div_le_iff₀ hp).mpr (b s hs a ha g m)⟩

theorem tests_exist (hK : 1 ≤ K) (h : L.Approximate K A) :
    Nonempty (Tests L A K) := by
  letI : Fintype (Window L A) := (finite_window h).fintype
  obtain ⟨M⟩ := model_exists hK h
  exact ⟨M.toTests⟩

end BGT.Local.Paths
