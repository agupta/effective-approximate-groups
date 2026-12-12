module
public import CPPadding
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Real.Archimedean

@[expose] public section
/-! A stable version of padded counting. The input fibre is thickened
by integral offsets. Recentring the padding according to the offset of
the fixed right input avoids losing a factor two in each coordinate. -/
noncomputable section
namespace BGT.NA
open Classical Finset CP
open scoped BigOperators

variable {n : ℕ}

def grid (n : ℕ) (b : ℤ) := Fintype.piFinset (fun _ : Fin n => Icc (-b) b)

def rounded {X : Type} (f : X → Vec n) (p : X × (Fin n → ℤ)) (i : Fin n) : ℤ :=
  ⌊f p.1 i⌋ + p.2 i

theorem transport {x y z : ℝ} {a b e : ℤ} (ha : a ∈ Icc (-32) 32)
    (le : |z-(x-y+(↑(34+e-b:ℤ):ℝ))| ≤ 1) :
    (⌊x⌋+a)-(⌊y⌋+b)+e+34-⌊z⌋ ∈ Icc (-36) 36 := by
  have t : (-32:ℝ) ≤ a ∧ (a:ℝ) ≤ 32 := by exact_mod_cast mem_Icc.mp ha
  push_cast at le
  have q : (-36:ℝ) ≤ ((⌊x⌋:ℝ)+a)-((⌊y⌋:ℝ)+b)+e+34-(⌊z⌋:ℝ) ∧
      ((⌊x⌋:ℝ)+a)-((⌊y⌋:ℝ)+b)+e+34-(⌊z⌋:ℝ) ≤ 36 := by
    constructor <;> linarith [abs_le.mp le,Int.floor_le x,Int.floor_le y,Int.floor_le z,
      Int.lt_floor_add_one x,Int.lt_floor_add_one y,Int.lt_floor_add_one z]
  exact mem_Icc.mpr (by exact_mod_cast q)

theorem robust {G : Type} {X Y : Finset G} (B P : G → Vec n)
    (out : ∀ y ∈ X, ∀ e : Fin n → ℕ, (∀ i, e i ≤ 70) →
      ∃ f : G → G, Set.InjOn f X ∧ ∀ x ∈ X, f x ∈ Y ∧
        ∀ i, |P (f x) i - (B x i - B y i + e i)| ≤ 1) :
    130^n * X.card ≤ 73^n * Y.card := by
  have a : (grid n 32).card = 65^n := by simp [grid,Fintype.card_piFinset,Int.card_Icc]
  have b : (grid n 36).card = 73^n := by simp [grid,Fintype.card_piFinset,Int.card_Icc]
  suffices 2^n*(X ×ˢ grid n 32).card ≤ (Y ×ˢ grid n 36).card by
    rw [card_product,card_product,a,b,mul_comm X.card,mul_comm Y.card,← mul_assoc,
      ← _root_.mul_pow] at this
    exact this
  apply padded_fibres (fun p i => (rounded B p i:ℝ)) (fun p i => (rounded P p i:ℝ)-34)
  rintro ⟨y,v⟩ my w hw
  obtain ⟨hy,hv⟩ := mem_product.mp my
  let c (i) : ℤ := if w i = 0 then 0 else 1
  have eq (i) : (c i:ℝ) = w i := by
    rcases hw i with t|t <;> simp [c,t]
  let e (i) := (34+c i-v i).toNat
  have size (i) : (e i:ℤ) = 34+c i-v i ∧ e i ≤ 70 := by
    have d : v i ∈ Icc (-32) 32 := Fintype.mem_piFinset.mp hv i
    rw [mem_Icc] at d
    unfold e c
    split <;> omega
  obtain ⟨f,inj,hf⟩ := out y hy e (fun i => (size i).2)
  let r (p : G × (Fin n → ℤ)) (i : Fin n) :=
    rounded B p i - rounded B (y,v) i + c i + 34 - ⌊P (f p.1) i⌋
  refine ⟨fun p => (f p.1,r p),?_,?_⟩
  · rintro ⟨x,u⟩ mx ⟨z,t⟩ mz h
    have d : x = z := inj (mem_product.mp mx).1 (mem_product.mp mz).1 (congrArg Prod.fst h)
    subst z
    refine Prod.ext rfl ?_
    funext i
    have g : r (x,u) i = r (x,t) i := congrFun (congrArg Prod.snd h) i
    simpa [r,rounded] using g
  rintro ⟨x,u⟩ m
  obtain ⟨mx,mu⟩ := mem_product.mp m
  obtain ⟨h,p⟩ := hf x mx
  refine ⟨mem_product.mpr ⟨h,Fintype.mem_piFinset.mpr ?_⟩,?_⟩
  · intro i
    have q := p i
    rw [← Int.cast_natCast (R := ℝ) (e i),(size i).1] at q
    exact transport (a := u i) (Fintype.mem_piFinset.mp mu i) q
  funext i
  simp only [Pi.add_apply,Pi.sub_apply,rounded,r]
  push_cast
  rw [eq]
  ring

end BGT.NA
