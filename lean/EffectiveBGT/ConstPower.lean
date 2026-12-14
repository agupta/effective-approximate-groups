module

public import EffectiveBGT.CPCluster
public import EffectiveBGT.ConstPowerStatement
public import EffectiveBGT.SubgroupGlobal
public import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
public import EffectiveBGT.CPVolume

@[expose] public noncomputable section

namespace BGT.CP
open Classical Finset
open scoped BigOperators Pointwise NNRat

variable {G : Type} [Group G] [DecidableEq G] {A U : Finset G} {k : ℕ}

theorem depth_pos (k : ℕ) : 0 < depth k := by unfold depth; omega

theorem depth_bound (k : ℕ) : k^5 * shrink k ≤ 2^depth k := by
  have b := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) k) (5+samples k)
  rw [← pow_mul,mul_comm (Nat.clog 2 k),pow_add k] at b
  rw [depth,pow_add,pow_one,shrink,mul_left_comm]
  exact Nat.mul_le_mul_left _ b

theorem radius_pos (k : ℕ) : 0 < radiusInv k := by unfold radiusInv; positivity

theorem radius_bound (k : ℕ) : 1/(radiusInv k:ℝ)+1/radiusInv k ≤ 1/10 ∧
    ((16*depth k:ℕ):ℝ)*(1/(radiusInv k:ℝ)) ≤ 1/10 := by
  unfold radiusInv coords
  push_cast
  constructor <;> field_simp <;> linarith [Nat.cast_nonneg (α := ℝ) (depth k)]

/-- This implication separates the Fourier input from all the geometric
and volume arguments. -/
theorem of_spectrum (hk : 1 ≤ k) (one : (1:G) ∈ A) (inv : ∀ a ∈ A, a⁻¹ ∈ A)
    (growth : ∀ n : ℕ, (A^(n+1)).card ≤ k^n * A.card)
    (sub : U ⊆ A) (ne : U.Nonempty) (sz : A.card ≤ shrink k * U.card)
    (S : Spectrum A U) : Conclusion k A := by
  have dbl : (A^2).card ≤ k * A.card := by simpa using growth 1
  have large : (A^6).card ≤ 2^depth k * U.card := by
    apply (growth 5).trans ((Nat.mul_le_mul_left _ sz).trans _)
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (depth_bound k)
  have size := (card_le_card (pow_subset_pow_right one (by decide : 1 ≤ 6))).trans large
  rw [pow_one] at size
  have pd := depth_pos k
  have pm := radius_pos k
  obtain ⟨sm,l⟩ := radius_bound k
  obtain ⟨r,h,row,c⟩ := S.control one inv sub ne pd (by positivity) l large
  obtain ⟨P,X,s,hP,hX,e,w,rk,norm⟩ := S.cluster one inv pm sm row
    (show r ≤ coords k from h.le) c
  have b := S.core_size one inv sub ne hk pd (show 0 < 2*radiusInv k by positivity)
    size dbl (growth _)
  have cost : A.card ≤ loss k * X.card := by
    rw [loss,mul_assoc]
    exact b.trans (Nat.mul_le_mul_left _ w)
  obtain ⟨p,v,t⟩ := cover_of_cluster one hX cost e (growth 4)
  exact ⟨P,s,p,hP,v,rk,norm,t⟩

theorem abelianGrowth : AbelianGrowth := by
  intro k hk G _ _ A one inv growth
  obtain ⟨U,sub,ne,sz,⟨S⟩⟩ := spectrum_exists one inv
    (k := k) (by simpa using growth 1)
  exact of_spectrum hk one inv growth sub ne sz S

theorem abelianProgression : AbelianProgression := by
  intro K _ k G _ _ A one inv cover
  obtain ⟨X,hX,h⟩ := cover
  have sz : X.card ≤ k := (show X.card ≤ ⌈K⌉₊ by exact_mod_cast hX.trans (Nat.le_ceil K)).trans (le_max_right ..)
  apply abelianGrowth k (le_trans (by decide : 1 ≤ 2) (le_max_left ..)) G A one inv
  intro n
  exact (Global.growth_bound h n).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left sz _))

theorem growth_doubling {M : Type} [CommGroup M] [DecidableEq M] {A : Finset M}
    (hk : 1 ≤ k) (one : (1:M) ∈ A) (dbl : (A^2).card ≤ k*A.card) :
    ∀ n : ℕ, (A^(n+1)).card ≤ (k^2)^n * A.card := by
  have pos := card_pos.mpr (show A.Nonempty from ⟨_,one⟩)
  have small : ((A*A).card:ℚ≥0) / A.card ≤ k := by
    rw [div_le_iff₀ (by positivity),← sq]
    exact_mod_cast dbl
  intro n
  cases n with
  | zero => simp
  | succ n =>
    have e := pluennecke_ruzsa_inequality_pow_mul (show A.Nonempty from ⟨_,one⟩) A (n+1+1)
    have z := e.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) small _) (by positivity))
    have l : (A^(n+1+1)).card ≤ k^(n+1+1)*A.card := by exact_mod_cast z
    rw [← pow_mul]
    exact l.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hk (by omega)))

theorem abelianDoubling : AbelianDoubling := by
  intro k hk G _ _ A one inv dbl
  exact abelianGrowth (k^2) (one_le_pow₀ hk) G A one inv (growth_doubling hk one dbl)

end BGT.CP
