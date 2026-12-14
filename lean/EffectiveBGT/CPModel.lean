module
public import EffectiveBGT.CPPhases
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import EffectiveBGT.CPSupport

@[expose] public noncomputable section
/-! Reduction to an arbitrary finite quotient preserving short relations.
No lower bound on the density in the quotient will be needed. -/
namespace BGT.CP
open Classical Finset
open scoped BigOperators Pointwise

variable {G : Type} [CommGroup G]

theorem finite_test [Group.FG G] (S : Finset G) :
    ∃ (F : Type) (_ : CommGroup F) (_ : Fintype F) (π : G →* F),
      ∀ x ∈ S, π x = 1 → x = 1 := by
  obtain ⟨ι,j,_,_,p,hp,e,⟨E⟩⟩ := CommGroup.equiv_free_prod_prod_multiplicative_zmod G
  let T := (i : ι) → Multiplicative (ZMod (p i ^ e i))
  have : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  let z (x : G) (a : j) := ((E x).1 a).toAdd
  let n := (∑ x ∈ S, ∑ a, (z x a).natAbs) + 1
  have : NeZero n := ⟨Nat.succ_ne_zero _⟩
  let F := (j → Multiplicative (ZMod n)) × T
  let red := AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod n))
  let π : G →* F := {
    toFun x := (fun a => red ((E x).1 a), (E x).2)
    map_one' := by simp; rfl
    map_mul' := by intro x y; simp only [map_mul,Prod.fst_mul,Prod.snd_mul,Pi.mul_apply]; rfl
  }
  refine ⟨F,inferInstance,inferInstance,π,?_⟩
  intro x hx h
  apply E.injective
  rw [map_one]
  refine Prod.ext ?_ (congrArg (fun w : F => w.2) h)
  funext a
  have zero : ((z x a : ℤ) : ZMod n) = 0 :=
    congrArg (fun w : F => (w.1 a).toAdd) h
  have b : (z x a).natAbs < n := Nat.lt_succ_of_le
    ((single_le_sum (f := fun b => (z x b).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ a)).trans
      (single_le_sum (f := fun y => ∑ b, (z y b).natAbs) (fun _ _ => Nat.zero_le _) hx))
  apply Multiplicative.toAdd.injective
  change z x a = 0
  by_contra ne
  have t := Int.natAbs_le_of_dvd_ne_zero ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp zero) ne
  rw [Int.natAbs_natCast] at t
  exact b.not_ge t

variable [DecidableEq G] {A : Finset G} {k : ℕ}

theorem mem_power_subgroup {H : Subgroup G} (sub : ∀ a ∈ A, a ∈ H)
    {n : ℕ} {x : G} (hx : x ∈ A^n) : x ∈ H := by
  induction n generalizing x with
  | zero =>
    simp only [pow_zero,Finset.mem_one] at hx
    exact hx.symm ▸ H.one_mem
  | succ n ih =>
    rw [pow_succ] at hx
    obtain ⟨a,ma,b,mb,rfl⟩ := Finset.mem_mul.mp hx
    exact H.mul_mem (ih ma) (sub b mb)

theorem power_sym {G : Type} [Group G] [DecidableEq G] {A : Finset G} (inv : ∀ a ∈ A, a⁻¹ ∈ A)
    {n : ℕ} {x : G} (hx : x ∈ A^n) : x⁻¹ ∈ A^n := by
  induction n generalizing x with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ] at hx
    obtain ⟨a,ma,b,mb,rfl⟩ := Finset.mem_mul.mp hx
    rw [mul_inv_rev,pow_succ']
    exact mul_mem_mul (inv _ mb) (ih ma)

theorem single_to_power (one : (1:G) ∈ A) {n : ℕ} (p : 0 < n) :
    A ⊆ A^n := by simpa using (pow_subset_pow_right one p : A^1 ⊆ A^n)

theorem local_model (inv : ∀ a ∈ A, a⁻¹ ∈ A) :
    ∃ (F : Type) (_ : CommGroup F) (_ : Fintype F) (H : Subgroup G) (f : G → F),
      (∀ a ∈ A, a ∈ H) ∧ f 1 = 1 ∧ (∀ x ∈ H, ∀ y ∈ H, f (x*y) = f x*f y) ∧
      (∀ x ∈ H, f x⁻¹ = (f x)⁻¹) ∧ Set.InjOn f (↑(A^8) : Set G) := by
  let H := Subgroup.closure (A : Set G)
  have incl (a : G) (ha : a ∈ A) : a ∈ H := Subgroup.subset_closure ha
  let r (a : G) : H := if h : a ∈ H then ⟨a,h⟩ else 1
  have val (a : G) (h : a ∈ H) : (r a).val = a := by simp [r,h]
  have mult (x : G) (hx : x ∈ H) (y : G) (hy : y ∈ H) : r (x*y) = r x * r y :=
    Subtype.ext (by rw [val _ (H.mul_mem hx hy),Subgroup.coe_mul,val _ hx,val _ hy])
  have neg (x : G) (hx : x ∈ H) : r x⁻¹ = (r x)⁻¹ :=
    Subtype.ext (by rw [val _ (H.inv_mem hx),Subgroup.coe_inv,val _ hx])
  obtain ⟨F,_,_,π,kill⟩ := finite_test ((A^16).image r)
  refine ⟨F,inferInstance,inferInstance,H,fun x => π (r x),incl,?_,?_,?_,?_⟩
  · dsimp only; rw [show r 1 = 1 from Subtype.ext (val _ H.one_mem),map_one]
  · intro x hx y hy; dsimp only; rw [mult x hx y hy,map_mul]
  · intro x hx; dsimp only; rw [neg x hx,map_inv]
  intro x hx y hy he
  have h : x*y⁻¹ ∈ A^16 := by
    rw [show (16:ℕ) = 8+8 by decide,pow_add]
    exact mul_mem_mul hx (power_sym inv hy)
  have hx' := mem_power_subgroup incl hx
  have hy' := mem_power_subgroup incl hy
  have q : r (x*y⁻¹) = 1 := kill _ (mem_image_of_mem r h) (by
    rw [mult x hx' _ (H.inv_mem hy'),neg y hy',map_mul,map_inv,mul_inv_eq_one]
    exact he)
  exact mul_inv_eq_one.mp ((val _ (mem_power_subgroup incl h)).symm.trans (congrArg Subtype.val q))

theorem image_power {F : Type} [CommGroup F] [DecidableEq F] {H : Subgroup G}
    {f : G → F} (incl : ∀ a ∈ A, a ∈ H) (e : f 1 = 1)
    (m : ∀ x ∈ H, ∀ y ∈ H, f (x*y) = f x*f y) (n : ℕ) :
    (A^n).image f = (A.image f)^n := by
  induction n with
  | zero => simp [e]; rfl
  | succ n ih =>
    rw [pow_succ,pow_succ,← ih]
    ext x
    constructor
    · intro hx
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
      obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_mul.mp hw
      rw [m _ (mem_power_subgroup incl ha) _ (incl _ hb)]
      exact mul_mem_mul (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)
    intro hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_mul.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨_,mul_mem_mul hv hw,m _ (mem_power_subgroup incl hv) _ (incl _ hw)⟩

theorem spectrum_exists (one : (1:G) ∈ A) (inv : ∀ a ∈ A, a⁻¹ ∈ A)
    (dbl : (A^2).card ≤ k*A.card) :
    ∃ U ⊆ A, U.Nonempty ∧ A.card ≤ shrink k * U.card ∧ Nonempty (Spectrum A U) := by
  obtain ⟨F,_,_,H,f,inc,e,m,i,inj⟩ := local_model inv
  let B := A.image f
  have sub : A ⊆ A^8 := single_to_power one (by decide)
  have ia : Set.InjOn f A := inj.mono sub
  have eq : B.card = A.card := card_image_of_injOn ia
  have b : (1:F) ∈ B := e ▸ mem_image_of_mem f one
  have sym (x : F) (hx : x ∈ B) : x⁻¹ ∈ B := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    rw [← i _ (inc a ha)]
    exact mem_image_of_mem _ (inv _ ha)
  have small : (B^2).card ≤ k*B.card := by
    rw [eq,← image_power inc e m]
    exact card_image_le.trans dbl
  obtain ⟨V,hV,ne,size,test⟩ := fourfold b sym small
  let U := A.filter fun a => f a ∈ V
  have u : U ⊆ A := filter_subset ..
  have uv : U.image f = V := by
    ext x
    refine ⟨fun h => ?_,fun h => ?_⟩
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp ha).2
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (hV h)
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,h⟩,rfl⟩
  have ix : Set.InjOn f U := ia.mono u
  have count : U.card = V.card := (card_image_of_injOn ix).symm.trans (congrArg card uv)
  let I := {χ : Dual F // scatter V χ ≤ 1/1000}
  refine ⟨U,u,card_pos.mp (count.symm ▸ card_pos.mpr ne),by rwa [count,← eq],
    ⟨I,inferInstance,H,inc,fun χ x => ev χ.val (f x),fun _ _ => norm_ev _ _,?_,?_,?_⟩⟩
  · intro χ x hx y hy; rw [m _ hx _ hy,ev_mul]
  · intro χ
    have d := χ.property
    unfold scatter at d
    have aux (w : Dual F) : (𝔼 s ∈ V, 𝔼 t ∈ V, ‖ev w s - ev w t‖^2) =
        (𝔼 s ∈ U, 𝔼 t ∈ U, ‖ev w (f s) - ev w (f t)‖^2) := by
      rw [← uv]
      simp only [expect_image ix]
    rw [aux] at d
    exact d
  intro x hx near
  have mem := test (f x) (fun χ h => near ⟨χ,h⟩)
  rw [← image_power inc e m] at mem
  obtain ⟨y,hy,p⟩ := mem_image.mp mem
  exact inj (pow_subset_pow_right one (by decide : 4 ≤ 8) hy) hx p ▸ hy

end BGT.CP
