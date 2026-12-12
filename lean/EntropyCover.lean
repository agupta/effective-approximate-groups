module

public import EntropySet
public import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transferring a subgroup cover to an entropic bound

This part of the transfer can be used in any finite group admitting the
specified right-difference cover. An absolute additive loss remains and
will be removed by direct products.
-/

@[expose] public section
noncomputable section

namespace BGT.Law
open scoped Pointwise

variable {G : Type*} [Group G] [Fintype G]

/-- The uniform law of a finite subgroup, viewed on the ambient group. -/
def haar (H : Subgroup G) : Law G := uniform (H : Set G) ⟨1, H.one_mem⟩

theorem haar_entropy (H : Subgroup G) : (haar H).entropy = Real.log (Nat.card H) :=
  uniform_entropy _ _

theorem haar_pos (H : Subgroup G) {x : G} : 0 < haar H x ↔ x ∈ H :=
  uniform_pos _ _

theorem dist_of_cover (S : Set G) (hS : S.Nonempty) (H : Subgroup G) (X : Set G)
    (hh : Nat.card H ≤ Nat.card S) (hc : S ⊆ X * (H : Set G)) :
    (uniform S hS).dist (haar H) ≤ Real.log (Nat.card X) := by
  have hn := hS.mono hc
  obtain ⟨_, x, hx, _⟩ := hS.mono hc
  haveI : Nonempty X := ⟨⟨x, hx⟩⟩
  haveI : Nonempty ↥(X * (H : Set G)) := hn.to_subtype
  have hs : ((uniform S hS).rdiv (haar H)).entropy ≤
      Real.log (Nat.card ↥(X * (H : Set G))) := by
    apply entropy_le _ _ hn
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := rdiv_support hz
    obtain ⟨u, hu, v, hv, e⟩ := hc ((uniform_pos _ _).mp ha)
    refine ⟨u, hu, v * b⁻¹, H.mul_mem hv (H.inv_mem ((haar_pos _).mp hb)), ?_⟩
    change u * (v * b⁻¹) = a / b
    change u * v = a at e
    rw [← mul_assoc, e, div_eq_mul_inv]
  have hcard : (Nat.card ↥(X * (H : Set G)) : ℝ) ≤ (Nat.card X : ℝ) * Nat.card H := by
    exact_mod_cast (Set.natCard_mul_le (s := X) (t := (H : Set G)))
  have ht := hs.trans (Real.log_le_log (by exact_mod_cast (Nat.card_pos
    (α := ↥(X * (H : Set G))))) hcard)
  have he : Real.log (Nat.card H) ≤ Real.log (Nat.card S) :=
    Real.log_le_log (by exact_mod_cast (Nat.card_pos (α := H))) (by exact_mod_cast hh)
  rw [Real.log_mul (by exact_mod_cast (Nat.card_pos (α := X)).ne')
    (by exact_mod_cast (Nat.card_pos (α := H)).ne')] at ht
  rw [dist, uniform_entropy, haar_entropy]
  linarith only [ht, he]

theorem good_integer (P Q : Law G) :
    let S := P.good Q
    ∃ k : ℕ, 1 ≤ k ∧ Nat.card (S * S⁻¹) ≤ k * Nat.card S ∧
      Real.log (2 * (k : ℝ)) ≤ 12 * P.dist Q + 4 := by
  intro S
  let a := 12 * P.dist Q + 2
  let k := ⌈Real.exp a⌉₊
  have ha : 1 ≤ Real.exp a := Real.one_le_exp_iff.mpr (by unfold a; linarith [P.dist_nonneg Q])
  have hk : Real.exp a ≤ k := Nat.le_ceil _
  have hk' : 1 ≤ k := by exact_mod_cast (ha.trans hk)
  refine ⟨k, hk', ?_, ?_⟩
  · have hs : 0 < (Nat.card S : ℝ) := by
      exact_mod_cast (Nat.card_pos_iff.mpr ⟨(P.good_nonempty Q).to_subtype, inferInstance⟩ :
        0 < Nat.card S)
    have hd : 0 < (Nat.card ↥(S * S⁻¹) : ℝ) := by
      have hn : S.Nonempty := P.good_nonempty Q
      exact_mod_cast (Nat.card_pos_iff.mpr ⟨(hn.mul hn.inv).to_subtype, inferInstance⟩ :
        0 < Nat.card ↥(S * S⁻¹))
    have hu : Real.log (Nat.card ↥(S * S⁻¹)) ≤ a + Real.log (Nat.card S) := by
      unfold a S
      linarith only [P.good_difference Q]
    have hi := (Real.log_le_iff_le_exp hd).mp hu
    rw [Real.exp_add, Real.exp_log hs] at hi
    exact_mod_cast hi.trans (mul_le_mul_of_nonneg_right hk hs.le)
  · have hu : (k : ℝ) ≤ 2 * Real.exp a := by
      have := Nat.ceil_lt_add_one (Real.exp_pos a).le
      unfold k
      linarith
    have hl := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have he := Real.log_le_log (by linarith only [ha, hk] : 0 < (k : ℝ)) hu
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at he
    rw [Real.log_mul (by norm_num) (by linarith only [ha, hk] : (k : ℝ) ≠ 0)]
    unfold a at he
    linarith only [hl, he]

/-- Only the covering and order assertions are needed to obtain the entropy bound. -/
def SetBound (G : Type*) [Group G] (C : ℕ) : Prop :=
  ∀ (S : Set G), S.Nonempty → ∀ k : ℕ, 1 ≤ k → Nat.card (S * S⁻¹) ≤ k * Nat.card S →
    ∃ (H : Subgroup G) (X : Set G), Nat.card H ≤ Nat.card S ∧
      Nat.card X ≤ (2 * k) ^ C ∧ S ⊆ X * (H : Set G)

/-- Cost of transferring a set estimate to a pair of probability laws. -/
theorem entropy_transfer {C : ℕ} (h : SetBound G C) (P Q : Law G) :
    ∃ H : Subgroup G, P.dist (haar H) + Q.dist (haar H) ≤
      (13 + 24 * (C : ℝ)) * P.dist Q + (2 + 8 * C) := by
  let S := P.good Q
  have hs := P.good_nonempty Q
  let U := uniform S hs
  obtain ⟨k, hk, hd, he⟩ := P.good_integer Q
  obtain ⟨H, X, hh, hx, hcov⟩ := h S hs k hk hd
  refine ⟨H, ?_⟩
  have h₁ : U.dist (haar H) ≤ Real.log (Nat.card X) := dist_of_cover S hs H X hh hcov
  have h₂ : U.dist Q ≤ 6 * P.dist Q + 1 := P.good_distance Q
  have h₃ : U.dist (haar H) ≤ C * (12 * P.dist Q + 4) := by
    obtain ⟨_, x, hxx, _⟩ := hs.mono hcov
    haveI : Nonempty X := ⟨⟨x, hxx⟩⟩
    have hp : 0 < (Nat.card X : ℝ) := by exact_mod_cast (Nat.card_pos (α := X))
    have hl := h₁.trans (Real.log_le_log hp (by exact_mod_cast hx :
      (Nat.card X : ℝ) ≤ (2 * (k : ℝ)) ^ C))
    rw [Real.log_pow] at hl
    exact hl.trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
  have h₄ := dist_triangle Q U (haar H)
  have h₅ := dist_triangle P Q (haar H)
  rw [dist_comm Q U, dist_comm (haar H) U] at h₄
  rw [dist_comm (haar H) Q] at h₅
  linarith only [h₂, h₃, h₄, h₅]

end BGT.Law
