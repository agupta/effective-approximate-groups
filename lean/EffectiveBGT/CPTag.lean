module
public import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.OfScientific

@[expose] public noncomputable section
/-! Tag arbitrary sets in one extra prime coordinate. The zero slice of
the fourth power consists exclusively of balanced sums. -/
namespace BGT.CP.Tag
open Classical Finset
open scoped BigOperators Pointwise

variable {V : Type} [AddCommGroup V] [DecidableEq V] {E : Finset V} {p k : ℕ}

def atTag (p : ℕ) (E : Finset V) (m : ℤ) := E.image (fun v => (v,(m:ZMod p)))

def lift (p : ℕ) (E : Finset V) := insert 0 (atTag p E 1 ∪ atTag p (-E) (-1))

theorem cases_lift {z : V × ZMod p} : z ∈ lift p E ↔ z = 0 ∨
    (∃ x ∈ E, (x,(1:ZMod p)) = z) ∨ ∃ x ∈ E, (-x,(-1:ZMod p)) = z := by
  simp only [lift,mem_insert,mem_union,atTag,mem_image,Finset.mem_neg,Int.cast_neg,Int.cast_one]
  simp

theorem symm {z : V × ZMod p} (h : z ∈ lift p E) : -z ∈ lift p E := by
  rw [cases_lift] at h ⊢
  rcases h with rfl|⟨x,hx,rfl⟩|⟨x,hx,rfl⟩
  · simp
  · exact .inr (.inr ⟨x,hx,rfl⟩)
  exact .inr (.inl ⟨x,hx,by simp⟩)

theorem large (p : ℕ) (E : Finset V) : E.card ≤ (lift p E).card :=
  card_le_card_of_injOn (fun x => (x,1)) (fun _ hx => cases_lift.mpr (.inr (.inl ⟨_,hx,rfl⟩)))
    (fun _ _ _ _ e => congrArg Prod.fst e)

inductive Row (E : Finset V) : ℤ → V → Prop
  | mid {x} (hx : x ∈ E-E) : Row E 0 x
  | plus {x} (hx : x ∈ E) : Row E 1 x
  | minus {x} (hx : x ∈ -E) : Row E (-1) x
  | high {x} (hx : x ∈ E+E) : Row E 2 x
  | low {x} (hx : x ∈ -(E+E)) : Row E (-2) x

theorem pair (ne : E.Nonempty) {z : V × ZMod p} (h : z ∈ lift p E + lift p E) :
    ∃ i : ℤ, z.2 = i ∧ Row E i z.1 := by
  obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp h
  rcases cases_lift.mp hx with rfl|⟨a,ma,rfl⟩|⟨a,ma,rfl⟩ <;>
    rcases cases_lift.mp hy with rfl|⟨b,mb,rfl⟩|⟨b,mb,rfl⟩ <;>
    simp only [zero_add,add_zero,Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero]
  · exact ⟨0,by simp,.mid ne.zero_mem_sub⟩
  · exact ⟨1,by simp,.plus mb⟩
  · exact ⟨-1,by simp,.minus (neg_mem_neg mb)⟩
  · exact ⟨1,by simp,.plus ma⟩
  · exact ⟨2,by norm_num,.high (add_mem_add ma mb)⟩
  · exact ⟨0,by simp,.mid (by rw [← sub_eq_add_neg]; exact sub_mem_sub ma mb)⟩
  · exact ⟨-1,by simp,.minus (neg_mem_neg ma)⟩
  · exact ⟨0,by simp,.mid (by rw [add_comm,← sub_eq_add_neg]; exact sub_mem_sub mb ma)⟩
  exact ⟨-2,by norm_num,.low (by rw [← neg_add]; exact neg_mem_neg (add_mem_add ma mb))⟩

theorem row_small {i : ℤ} {x : V} (h : Row E i x) : -2 ≤ i ∧ i ≤ 2 := by cases h <;> decide

theorem row_diff (ne : E.Nonempty) {i : ℤ} {x y : V} (a : Row E i x) (b : Row E i y) :
    x-y ∈ (E+E)-(E+E) := by
  have one {u v : V} (p : u ∈ E) (q : v ∈ E) : u-v ∈ (E+E)-(E+E) := by
    obtain ⟨z,mz⟩ := ne
    simpa using sub_mem_sub (add_mem_add p mz) (add_mem_add q mz)
  cases a <;> cases b
  · rename_i p q
    obtain ⟨a,ma,b,mb,rfl⟩ := Finset.mem_sub.mp p
    obtain ⟨c,mc,d,md,rfl⟩ := Finset.mem_sub.mp q
    rw [show a-b-(c-d) = a+d-(b+c) by abel]
    exact sub_mem_sub (add_mem_add ma md) (add_mem_add mb mc)
  · exact one (by assumption) (by assumption)
  · rename_i p q
    obtain ⟨a,ma,rfl⟩ := Finset.mem_neg.mp p
    obtain ⟨b,mb,rfl⟩ := Finset.mem_neg.mp q
    rw [neg_sub_neg]; exact one mb ma
  · exact sub_mem_sub (by assumption) (by assumption)
  rename_i p q
  obtain ⟨a,ma,rfl⟩ := Finset.mem_neg.mp p
  obtain ⟨b,mb,rfl⟩ := Finset.mem_neg.mp q
  rw [neg_sub_neg]
  exact sub_mem_sub mb ma

theorem balanced (ne : E.Nonempty) (hp : 4 < p) {x : V}
    (m : (x,(0:ZMod p)) ∈ (lift p E + lift p E) + (lift p E + lift p E)) :
    x ∈ (E+E)-(E+E) := by
  obtain ⟨u,hu,v,hv,e⟩ := Finset.mem_add.mp m
  have flip : -v ∈ lift p E + lift p E := by
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hv
    rw [neg_add]
    exact add_mem_add (symm ha) (symm hb)
  obtain ⟨i,p1,h1⟩ := pair ne hu
  obtain ⟨j,p2,h2⟩ := pair ne flip
  have eq : ((i-j:ℤ):ZMod p) = 0 := by
    rw [Int.cast_sub,← p1,← p2,Prod.snd_neg,sub_neg_eq_add,← Prod.snd_add,e]
  have a := row_small h1
  have b := row_small h2
  have ij : i = j := by
    by_contra h
    have d := Int.natAbs_le_of_dvd_ne_zero ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp eq)
      (sub_ne_zero.mpr h)
    omega
  subst j
  have t := row_diff ne h1 h2
  rwa [Prod.fst_neg,sub_neg_eq_add,← Prod.fst_add,e] at t

theorem double (p : ℕ) (ne : E.Nonempty) (hk : 1 ≤ k) (sz : (E+E).card ≤ k*E.card) :
    (lift p E + lift p E).card ≤ (8*k^2)*(lift p E).card := by
  let T := atTag p (E-E) 0 ∪ atTag p E 1 ∪ atTag p (-E) (-1) ∪
    atTag p (E+E) 2 ∪ atTag p (-(E+E)) (-2)
  have incl : lift p E + lift p E ⊆ T := by
    rintro ⟨x,b⟩ h
    obtain ⟨i,e,r⟩ := pair ne h
    change b = ↑i at e
    subst b
    change Row E i x at r
    simp only [T,mem_union,atTag,mem_image]
    cases r with
    | mid m => exact .inl (.inl (.inl (.inl ⟨_,m,rfl⟩)))
    | plus m => exact .inl (.inl (.inl (.inr ⟨_,m,rfl⟩)))
    | minus m => exact .inl (.inl (.inr ⟨_,m,rfl⟩))
    | high m => exact .inl (.inr ⟨_,m,rfl⟩)
    | low m => exact .inr ⟨_,m,rfl⟩
  have diff : (E-E).card ≤ k^2*E.card := by
    apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr ne)
    exact (ruzsa_triangle_inequality_sub_add_add E E E).trans ((Nat.mul_le_mul sz sz).trans_eq
      (by ring))
  have small : (E+E).card ≤ k^2*E.card := sz.trans
    (Nat.mul_le_mul_right _ (le_self_pow₀ hk (by decide)))
  have tiny : E.card ≤ k^2*E.card := Nat.le_mul_of_pos_left _ (one_le_pow₀ hk)
  have count : T.card ≤ (E-E).card+E.card+(-E).card+(E+E).card+(-(E+E)).card := by
    unfold T atTag
    iterate 4
      apply (card_union_le ..).trans
      apply Nat.add_le_add _ card_image_le
    exact card_image_le
  rw [card_neg,card_neg] at count
  apply (card_le_card incl).trans (count.trans _)
  rw [mul_assoc]
  apply le_trans _ (Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left (k^2) (large p E)))
  omega

end BGT.CP.Tag
