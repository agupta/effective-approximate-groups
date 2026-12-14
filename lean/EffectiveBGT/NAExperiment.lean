module
public import EffectiveBGT.NAParseval
public import EffectiveBGT.NARaw
public import EffectiveBGT.NASample

@[expose] public noncomputable section
namespace BGT.NA.Net
open Classical Finset
open scoped BigOperators Pointwise
set_option maxRecDepth 8192

variable {G : Type} [Group G] [DecidableEq G] {D E U : Finset G}
  {T k : ℕ} (N : Net D E T) [NeZero T]
  (C : Cutoff D E (layers k T))

def phase (χ : CP.Dual N.Box) (g : G) := CP.ev χ (N.e g)

theorem mean_cost (one : (1:G) ∈ D) (sym : ∀ a ∈ D, a⁻¹ ∈ D)
    (p : 0 < k) (t : 1 < T) (growth : (D^4).card ≤ k*D.card)
    (le : (D^40).card ≤ k*D.card) :
    ∑ χ, N.weight C χ * cost D (N.phase χ) ≤ 45/T*(k:ℝ)^2*(D.card:ℝ)^2 := by
  have ep := C.positive one sym k
  have h (g : G) (hg : g ∈ D^40) (v : G) (hv : v ∈ D^40) :
      ∑ χ, N.weight C χ * defect (N.phase χ) g v ≤ 45/(T:ℝ) := by
    simp only [defect,phase,← CP.ev_mul,N.pair C one sym]
    rw [div_le_iff₀ ep]
    exact (N.product C one sym p t growth _ hg hv).trans_eq (by ring)
  have e : ∑ χ, N.weight C χ * cost D (N.phase χ) =
      ∑ g ∈ D^40, ∑ v ∈ D^40, ∑ χ, N.weight C χ * defect (N.phase χ) g v := by
    simp only [cost,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl (fun _ _ => sum_comm)
  rw [e]
  apply (sum_le_sum (s := D^40) (fun g hg => sum_le_sum (s := D^40) (h g hg))).trans
  simp only [sum_const,nsmul_eq_mul]
  have z : ((D^40).card:ℝ) ≤ k*(D.card:ℝ) := by exact_mod_cast le
  apply (mul_le_mul z (mul_le_mul_of_nonneg_right z (by positivity : 0 ≤ 45/(T:ℝ)))
    (by positivity) (by positivity)).trans_eq
  ring

theorem mean_near (one : (1:G) ∈ D) (sym : ∀ a ∈ D, a⁻¹ ∈ D)
    (p : 0 < k) (t : 10000000 ≤ T) (growth : (D^4).card ≤ k*D.card)
    (sub : U ⊆ D) (ne : U.Nonempty)
    (near : ∀ s ∈ U, ∀ u ∈ U, ∀ X, C.sep k X s u ≤ C.energy k/1000000) :
    ∑ χ, N.weight C χ * spread D U (N.phase χ) ≤ 1/100000 := by
  have ep := C.positive one sym k
  simp only [spread,test,phase,mul_expect,← expect_sum_comm,N.pair C one sym]
  apply expect_le ne
  intro s hs
  apply expect_le ne
  intro u hu
  apply expect_le ⟨_,one⟩
  intro x hx
  rw [div_le_iff₀ ep]
  exact (N.frequent C one sym p t growth (sub hs) (sub hu) (near s hs u hu) hx).trans_eq (by ring)

theorem mean_far (one : (1:G) ∈ D) (sym : ∀ a ∈ D, a⁻¹ ∈ D)
    (p : 0 < k) (t : 10000000 ≤ T) (growth : (D^4).card ≤ k*D.card)
    {g : G} (hg : g ∈ D^16) (miss : g ∉ D^8) :
    1/2 ≤ ∑ χ, N.weight C χ * test D (N.phase χ) g 1 := by
  have ep := C.positive one sym k
  simp only [test,phase,mul_expect,← expect_sum_comm,N.pair C one sym]
  apply le_expect ⟨_,one⟩
  intro x hx
  rw [le_div_iff₀ ep]
  exact (le_of_eq (by ring : 1/2 * C.energy k = C.energy k/2)).trans
    (N.gap C one sym p t growth hg miss hx)

include C in
theorem experiment (one : (1:G) ∈ D) (sym : ∀ a ∈ D, a⁻¹ ∈ D)
    (p : 0 < k) (t : 10000000 ≤ T) (growth : (D^80).card ≤ k*D.card)
    {δ : ℝ} (accuracy : 45/T*(k:ℝ)^2 ≤ δ^2/1000) :
    ∃ U ⊆ D, U.Nonempty ∧ D.card ≤ CP.shrink k * U.card ∧
      ∃ R : Raw D U δ, Fintype.card R.I = T^Fintype.card N.I := by
  have gr := (card_le_card (pow_subset_pow_right one (by decide : 4 ≤ 80))).trans growth
  have le := (card_le_card (pow_subset_pow_right one (by decide : 40 ≤ 80))).trans growth
  obtain ⟨U,sub,ne,size,near⟩ := C.sample one sym gr
  refine ⟨U,sub,ne,size,⟨CP.Dual N.Box,inferInstance,N.phase,fun _ _ => CP.norm_ev ..,
    N.weight C,N.weight_nn C,N.mass C one sym,?_,N.mean_near C one sym p t gr sub ne near,
    fun _ hg miss => N.mean_far C one sym p t gr hg miss⟩,?_⟩
  · exact (N.mean_cost C one sym p (by omega) gr le).trans
      ((mul_le_mul_of_nonneg_right accuracy (sq_nonneg _)).trans_eq (by ring))
  change Fintype.card (AddChar (Additive N.Box) ℂ) = _
  rw [AddChar.card_eq,Fintype.card_additive,Fintype.card_multiplicative,Fintype.card_fun,ZMod.card]

end BGT.NA.Net
