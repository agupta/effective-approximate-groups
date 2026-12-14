module
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public noncomputable section
/-! An ordered word on a cyclic box. A single coordinate shift
inserts a letter in a known position, except on one face. -/
namespace BGT.NA
open Classical Finset
open scoped BigOperators Pointwise

abbrev Cyc (I : Type) (T : ℕ) := Multiplicative (I → ZMod T)

namespace Cyc
variable {I G : Type} [Group G] {T : ℕ} [NeZero T]
  {D : Finset G}

def bump (T : ℕ) (i : I) : Cyc I T :=
  Multiplicative.ofAdd (fun j => if i = j then 1 else 0)

def face (i : I) (z : Cyc I T) : ℝ := if z.toAdd i = -1 then 1 else 0

omit [NeZero T] in
theorem shift (i j : I) (z : Cyc I T) :
    (z*bump T i).toAdd j = z.toAdd j + (if i = j then 1 else 0) := rfl

theorem exp_face [Fintype I] (T : ℕ) [NeZero T] (i : I) :
    (𝔼 z : Cyc I T, face i z) = 1/(T:ℝ) := by
  let f (z : Cyc I T) (y : ZMod T) : ℝ := if z.toAdd i = y then 1 else 0
  have eq (y : ZMod T) : (𝔼 z, f z y) = 𝔼 z, face i (z : Cyc I T) := by
    let r : Cyc I T := Multiplicative.ofAdd (fun _ => -1-y)
    apply Fintype.expect_equiv (Equiv.mulRight r)
    intro z
    have e : (z*r).toAdd i = z.toAdd i+(-1-y) := rfl
    change (if z.toAdd i = y then (1:ℝ) else 0) =
      if (z*r).toAdd i = -1 then 1 else 0
    simp only [e,show z.toAdd i+(-1-y) = -1 ↔ z.toAdd i = y by constructor <;> intro h <;> linear_combination h]
  have s (z : Cyc I T) : ∑ y, f z y = 1 := by simp [f]
  have t := expect_sum_comm univ univ f
  simp only [s,eq,expect_const univ_nonempty,sum_const,card_univ,ZMod.card,nsmul_eq_mul] at t
  exact (eq_div_iff (Nat.cast_ne_zero.mpr (NeZero.ne T))).mpr (by rw [mul_comm]; exact t.symm)

def run (r : I → G) (z : Cyc I T) (L : List I) :=
  (L.map (fun i => (r i)^(z.toAdd i).val)).prod

def word [Fintype I] (r : I → G) (z : Cyc I T) := run r z univ.toList

omit [NeZero T] in
theorem unchanged (r : I → G) (i : I) (z : Cyc I T) {L : List I} (h : i ∉ L) :
    run r (z*bump T i) L = run r z L := by
  unfold run
  congr 1
  apply List.map_congr_left
  intro j hj
  rw [shift,ite_eq_right (by rintro rfl; contradiction),add_zero]

set_option maxRecDepth 8192 in
theorem within [DecidableEq G] (one : (1:G) ∈ D)
    {r : I → G} (hr : ∀ i, r i ∈ D^80) (z : Cyc I T) (L : List I) :
    run r z L ∈ D^(80*T*L.length) := by
  induction L with
  | nil => simp [run]
  | cons i L ih =>
    have u : (r i)^(z.toAdd i).val ∈ D^(80*T) := by
      rw [pow_mul]
      exact pow_subset_pow_right (one_mem_pow one) (ZMod.val_lt _).le (pow_mem_pow (hr i))
    rw [List.length_cons,Nat.mul_succ,add_comm,pow_add]
    simpa only [run,List.map_cons,List.prod_cons] using mul_mem_mul u ih

set_option maxRecDepth 8192 in
theorem insert_letter [DecidableEq G] [Fintype I] (one : (1:G) ∈ D) (p : 1 < T)
    {r : I → G} (hr : ∀ i, r i ∈ D^80) (i : I) (z : Cyc I T) (ok : z.toAdd i ≠ -1) :
    ∃ v ∈ D^(80*T*Fintype.card I), word r (z*bump T i) = word r z * (v⁻¹*r i*v) := by
  obtain ⟨L,R,h⟩ := List.append_of_mem (show i ∈ univ.toList by simp)
  have no := nodup_toList (univ : Finset I)
  have len : (univ : Finset I).toList.length = Fintype.card I := by simp
  rw [h] at no len
  have l : R.length ≤ Fintype.card I := by simp only [List.length_append,List.length_cons] at len; omega
  have val : (z.toAdd i).val + 1 < T := by
    have v := ZMod.val_lt (z.toAdd i)
    by_contra! hi
    have e : (z.toAdd i).val + 1 = T := by omega
    have w := congrArg (fun n : ℕ => (n:ZMod T)) e
    simp only [Nat.cast_add,ZMod.natCast_zmod_val,Nat.cast_one,ZMod.natCast_self] at w
    exact ok (eq_neg_of_add_eq_zero_left w)
  have step : ((z*bump T i).toAdd i).val = (z.toAdd i).val + 1 := by
    rw [shift,ite_eq_left rfl,ZMod.val_add_of_lt,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt p]
    rwa [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt p]
  have nl : i ∉ L := fun hi => (List.nodup_append.mp no).2.2 i hi i (by simp) rfl
  have nr : i ∉ R := (List.nodup_append.mp no).2.1.notMem
  refine ⟨_,pow_subset_pow_right one (Nat.mul_le_mul_left _ l) (within one hr z R),?_⟩
  have app (y : Cyc I T) : word r y = run r y L * (r i^(y.toAdd i).val * run r y R) := by
    simp [word,h,run]
  rw [app,app,unchanged r i z nl,unchanged r i z nr,step,pow_succ]
  group

end Cyc
end BGT.NA
