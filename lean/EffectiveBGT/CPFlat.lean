module
public import EffectiveBGT.TotalGroup
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Tactic.Positivity.Finset

@[expose] public noncomputable section
/-! Quotient data for a finite window with exact additive coordinates.
The ambient group need not be commutative. The part visible in these
coordinates is locally commutative modulo the zero fibre. -/
namespace BGT.CP
open Classical Finset
open scoped BigOperators Pointwise

variable {G I : Type} [Group G]

structure Flat (G I : Type) [Group G] where
  W : Finset G
  v : G → I → ℝ
  one : (1:G) ∈ W
  unit : v 1 = 0
  inv : ∀ x ∈ W, x⁻¹ ∈ W ∧ v x⁻¹ = -v x
  add : ∀ x ∈ W, ∀ y ∈ W, v (x*y) = v x + v y
  lift : ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W, v x + v y = v z → x*y ∈ W

namespace Flat
variable (F : Flat G I)

def ker := F.W.filter fun x => F.v x = 0

theorem mem_ker {x : G} : x ∈ F.ker ↔ x ∈ F.W ∧ F.v x = 0 := mem_filter

theorem ker_one : (1:G) ∈ F.ker := F.mem_ker.mpr ⟨F.one,F.unit⟩

theorem ker_inv {x : G} (h : x ∈ F.ker) : x⁻¹ ∈ F.ker := by
  obtain ⟨m,e⟩ := F.mem_ker.mp h
  obtain ⟨u,v⟩ := F.inv _ m
  exact F.mem_ker.mpr ⟨u,by rw [v,e,neg_zero]⟩

theorem right {x h : G} (m : x ∈ F.W) (p : h ∈ F.ker) :
    x*h ∈ F.W ∧ F.v (x*h) = F.v x := by
  obtain ⟨a,b⟩ := F.mem_ker.mp p
  exact ⟨F.lift x m h a x m (by rw [b,add_zero]),by rw [F.add _ m _ a,b,add_zero]⟩

theorem left {x h : G} (m : x ∈ F.W) (p : h ∈ F.ker) : h*x ∈ F.W := by
  obtain ⟨a,b⟩ := F.mem_ker.mp p
  exact F.lift h a x m x m (by rw [b,zero_add])

theorem ker_mul {x y : G} (h : x ∈ F.ker) (p : y ∈ F.ker) : x*y ∈ F.ker := by
  obtain ⟨m,e⟩ := F.mem_ker.mp h
  exact F.mem_ker.mpr ⟨(F.right m p).1,(F.right m p).2.trans e⟩

def kernel : Subgroup G where
  carrier := F.ker
  one_mem' := F.ker_one
  inv_mem' := F.ker_inv
  mul_mem' := F.ker_mul

theorem fibre {x y : G} (hx : x ∈ F.W) (hy : y ∈ F.W) :
    F.v x = F.v y ↔ x*y⁻¹ ∈ F.ker := by
  obtain ⟨m,e⟩ := F.inv _ hy
  rw [F.mem_ker,F.add _ hx _ m,e,← sub_eq_add_neg,sub_eq_zero]
  exact ⟨fun h => ⟨F.lift x hx _ m _ F.one (by rw [e,h,add_neg_cancel,F.unit]),h⟩,And.right⟩

theorem conjugate {x y : G} (hx : x ∈ F.W) (hy : y ∈ F.kernel) :
    x*y*x⁻¹ ∈ F.kernel :=
  (F.fibre (F.right hx hy).1 hx).mp (F.right hx hy).2

theorem normalizes {x : G} (hx : x ∈ F.W) : x ∈ Subgroup.normalizer F.kernel := by
  rw [Subgroup.mem_normalizer_iff]
  intro y
  refine ⟨F.conjugate hx,fun h => ?_⟩
  have b := F.conjugate (F.inv _ hx).1 h
  simpa [mul_assoc] using b

abbrev Q := ↥(F.W.image F.v)

def π (x : G) : F.Q :=
  if h : x ∈ F.W then ⟨_,mem_image_of_mem F.v h⟩ else ⟨_,mem_image_of_mem F.v F.one⟩

theorem val {x : G} (m : x ∈ F.W) : (F.π x).val = F.v x := by rw [π,dite_eq_left m]

theorem onto (a : F.Q) : ∃ x ∈ F.W, F.π x = a := by
  obtain ⟨x,m,e⟩ := mem_image.mp a.property
  exact ⟨x,m,Subtype.ext ((F.val m).trans e)⟩

def flip (x : F.Q) : F.Q := ⟨-x.val,by
  obtain ⟨a,m,e⟩ := mem_image.mp x.property
  exact mem_image.mpr ⟨_,(F.inv _ m).1,(F.inv _ m).2.trans (congrArg Neg.neg e)⟩⟩

def quot : Local F.Q where
  e := F.π 1
  inv := F.flip
  mul a b c := a.val + b.val = c.val
  unique := fun m n => Subtype.ext (m.symm.trans n)
  assoc := by
    intro a b c ab bc x y p q r s
    apply Subtype.ext
    rw [← r,← s,← p,← q,add_assoc]
  left := fun a => by rw [F.val F.one,F.unit,zero_add]
  right := fun a => by rw [F.val F.one,F.unit,add_zero]
  leftInv := fun a => by rw [F.val F.one,F.unit]; exact neg_add_cancel _
  rightInv := fun a => by rw [F.val F.one,F.unit]; exact add_neg_cancel _

theorem cancel : F.quot.Cancellative Set.univ := by
  refine ⟨fun _ _ _ _ _ _ _ _ p q => Subtype.ext (add_left_cancel (p.trans q.symm)),
    fun _ _ _ _ _ _ _ _ p q => Subtype.ext (add_right_cancel (p.trans q.symm)),?_⟩
  intro a _ b _ x _ y _ m n
  apply Subtype.ext
  change a.val+b.val = x.val at m
  change -b.val + -a.val = y.val at n
  change -x.val = y.val
  rw [← n,← m,neg_add_rev]

def data : (Global.total G).QuotientData F.Q where
  H := F.ker
  V := (Subgroup.normalizer (F.kernel : Set G) : Set G)
  W := F.W
  groupH := ⟨⟨F.ker_one,fun _ => F.ker_inv⟩,fun _ hx _ hy => ⟨_,F.ker_mul hx hy,rfl⟩⟩
  inW := fun _ h => (F.mem_ker.mp h).1
  inV := fun _ h => F.normalizes h
  symV := ⟨(Subgroup.normalizer (F.kernel : Set G)).one_mem,fun _ h => (Subgroup.normalizer (F.kernel : Set G)).inv_mem h⟩
  symW := ⟨F.one,fun _ h => (F.inv _ h).1⟩
  cancel := by
    refine ⟨fun _ _ _ _ _ _ _ _ p q => mul_left_cancel (p.trans q.symm),
      fun _ _ _ _ _ _ _ _ p q => mul_right_cancel (p.trans q.symm),?_⟩
    rintro a _ b _ x _ y _ (rfl : a*b = x) (rfl : b⁻¹*a⁻¹ = y)
    exact mul_inv_rev a b
  normal := by
    intro a ha h hh z _ p
    have e : z = a*h*a⁻¹ := (p.unique _ (Global.product [a,h,a⁻¹])).trans (by simp [mul_assoc])
    rw [e]
    exact (Subgroup.mem_normalizer_iff.mp ha h).mp hh
  six := by
    refine ⟨fun w _ => ⟨_,Global.product w⟩,?_⟩
    rintro z ⟨w,hw,p⟩
    rw [p.unique _ (Global.product w)]
    exact (Subgroup.normalizer (F.kernel : Set G)).list_prod_mem (fun _ m => F.normalizes (hw.2 _ m))
  saturated := by
    constructor
    · ext z
      refine ⟨?_,fun h => ⟨z,h,1,F.ker_one,mul_one _⟩⟩
      rintro ⟨x,hx,y,hy,(rfl : x*y=z)⟩
      exact (F.right hx hy).1
    ext z
    refine ⟨?_,fun h => ⟨1,F.ker_one,z,h,one_mul _⟩⟩
    rintro ⟨x,hx,y,hy,(rfl : x*y=z)⟩
    exact F.left hy hx
  quotient := F.quot
  qcancel := F.cancel
  π := F.π
  onto := F.onto
  identity := rfl
  inverse := by
    intro x h
    apply Subtype.ext
    change (F.π x⁻¹).val = -(F.π x).val
    rw [F.val (F.inv _ h).1,(F.inv _ h).2,F.val h]
  fibers := by
    intro x hx y hy
    rw [← Subtype.val_inj,F.val hx,F.val hy,F.fibre hx hy]
    exact ⟨fun h => ⟨_,h,rfl⟩,by rintro ⟨z,h,(rfl : x*y⁻¹ = z)⟩; exact h⟩
  graph := by
    intro a b c
    constructor
    · intro p
      obtain ⟨x,hx,rfl⟩ := F.onto a
      obtain ⟨y,hy,rfl⟩ := F.onto b
      obtain ⟨z,hz,rfl⟩ := F.onto c
      change (F.π x).val+(F.π y).val = (F.π z).val at p
      rw [F.val hx,F.val hy,F.val hz] at p
      have m := F.lift x hx y hy z hz p
      exact ⟨x,hx,y,hy,_,m,rfl,rfl,Subtype.ext (by
        rw [F.val m,F.add _ hx _ hy,p,F.val hz]),rfl⟩
    rintro ⟨x,hx,y,hy,z,hz,rfl,rfl,rfl,(rfl : x*y=z)⟩
    change (F.π x).val+(F.π y).val = (F.π (x*y)).val
    rw [F.val hx,F.val hy,F.val hz,F.add _ hx _ hy]

end Flat
end BGT.CP
