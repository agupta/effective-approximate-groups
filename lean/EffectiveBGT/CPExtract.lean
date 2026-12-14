module
public import EffectiveBGT.CPExact
public import EffectiveBGT.CPPadding
public import EffectiveBGT.CPParams

@[expose] public noncomputable section
/-! Extract a proper progression in an exact additive window using a
short list of coordinates for packing. -/
namespace BGT.CP
open Classical Finset Local Local.Chart
open scoped BigOperators Pointwise

variable {G I : Type} [Group G] {r n : ℕ}

namespace Flat
variable (F : Flat G I)

def projected (row : Fin r → I) (c : ℝ) (x : F.Q) : Vec r :=
  fun i => c*x.val (row i)

def initial (row : Fin r → I) (c : ℝ)
    (inj : ∀ x, F.projected row c x = 0 → x = F.quot.e)
    (combine : ∀ x y, ‖F.projected row c x‖+‖F.projected row c y‖ ≤ 5 →
      ∃ z : F.Q, x.val+y.val=z.val) : Initial F.quot where
  finite := inferInstance
  cancel := F.cancel
  I := Fin r
  v := F.projected row c
  d x := ‖F.projected row c x‖
  nn := fun _ => norm_nonneg _
  zero := by
    intro x
    rw [norm_eq_zero]
    refine ⟨inj x,?_⟩
    rintro rfl
    ext i
    simp [projected,F.e_val]
  inv := by
    intro x
    have e : F.projected row c (F.quot.inv x) = -F.projected row c x := by
      ext i
      simp [projected,quot,flip]
    rw [e,norm_neg]
  coord := fun x i => by simpa using norm_le_pi_norm (F.projected row c x) i
  sup := fun _ _ h b => (pi_norm_le_iff_of_nonneg h).mpr (fun i => by simpa using b i)
  binary := by
    intro x y le
    obtain ⟨z,hz⟩ := combine x y le
    rw [F.quot.total_eq (show F.quot.mul x y z from hz)]
    exact hz
  error := by
    intro x y z h i
    change x.val+y.val = z.val at h
    simp only [projected,← h,Pi.add_apply,mul_add,add_sub_cancel_left,sub_self,abs_zero]
    positivity

theorem packed (row : Fin r → I) (c : ℝ) (inj combine) (le : r ≤ n) :
    (F.initial row c inj combine).chart.HalfPacking (2^(5*n)) := by
  let C := (F.initial row c inj combine).chart
  intro a ha sm α inst f packed
  have bound (x : α) (j : Fin r) : |C.v (f x) j / a| ≤ (↑(1:ℕ) : ℝ) := by
    rw [abs_div,abs_of_pos ha,Nat.cast_one,div_le_iff₀ ha,one_mul]
    exact (C.coord _ _).trans (packed.1 x)
  let code (x : α) (j : Fin r) := Spectral.bin 1 4 _ (bound x j)
  have unique : Function.Injective code := by
    intro x y e
    apply packed.2
    apply C.dist_small ha sm (packed.1 x) (packed.1 y)
    intro j
    have b := Spectral.bin_dist (by decide : 0 < 4) (hx := bound x j) (hy := bound y j)
      (congrFun e j)
    rw [← sub_div,abs_div,abs_of_pos ha,div_le_iff₀ ha] at b
    norm_num at b
    linarith
  apply (Fintype.card_le_of_injective code unique).trans
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,pow_mul]
  exact (Nat.pow_le_pow_left (by decide : 2*1*4+1 ≤ 2^5) r).trans
    (Nat.pow_le_pow_right (by decide) le)


theorem denom_pos (n : ℕ) : 0 < scaleDenom n := by unfold scaleDenom; positivity

theorem denom_cast (n : ℕ) :
    1/(scaleDenom n : ℝ) = linearRadius (2*(5*n)) / growth (2*(5*n)) := by
  unfold scaleDenom linearRadius Local.Chart.growth
  push_cast
  rw [div_div]

theorem extract (row : Fin r → I) (c : ℝ)
    (inj : ∀ x, F.projected row c x = 0 → x = F.quot.e)
    (combine : ∀ x y, ‖F.projected row c x‖+‖F.projected row c y‖ ≤ 5 →
      ∃ z : F.Q, x.val+y.val=z.val) (le : r ≤ n) :
    ∃ (P : Finset G) (s : ℕ), P ⊆ F.W ∧ s ≤ 10*n ∧
      CosetNormal (Global.total G) P s 1 1 ∧
      ∀ x ∈ F.W, ‖F.projected row c (F.π x)‖ ≤ 1/(scaleDenom n : ℝ) → x ∈ P := by
  let C := (F.initial row c inj combine).chart
  have pack := C.dyadic_of_le_pow (F.packed row c inj combine le) le_rfl
  obtain ⟨s,h,g,m,S,T⟩ := Tower.construct_linear le_rfl pack
  let B := C.progression g (sides (linearRadius (2*(5*n))) m)
  let P := F.W.filter fun x => F.π x ∈ B
  have b := radius_budget h (linearRadius_pos _) le_rfl
  refine ⟨P,s,filter_subset ..,by omega,⟨F.Q,F.data,B,exact_normal T b,fun _ => mem_filter⟩,?_⟩
  intro x hx l
  rw [denom_cast] at l
  exact mem_filter.mpr ⟨hx,T.contains_ball b l⟩

end Flat
end BGT.CP
