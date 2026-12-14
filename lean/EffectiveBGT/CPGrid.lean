module

public import EffectiveBGT.CPSlices
public import EffectiveBGT.CPTag
public import Mathlib.Algebra.Field.ZMod

@[expose] public noncomputable section

namespace BGT.CP
open Classical Finset Multiplicative
open scoped BigOperators Pointwise

variable {V : Type} [AddCommGroup V] [DecidableEq V] {p k : ℕ}

theorem image_add (E F : Finset V) :
    (E+F).image ofAdd = E.image ofAdd * F.image ofAdd := by
  ext x
  constructor
  · intro hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨a,ma,b,mb,rfl⟩ := Finset.mem_add.mp hz
    exact mul_mem_mul (mem_image_of_mem ofAdd ma) (mem_image_of_mem ofAdd mb)
  intro hx
  obtain ⟨a,ma,b,mb,rfl⟩ := Finset.mem_mul.mp hx
  obtain ⟨a,ta,rfl⟩ := mem_image.mp ma
  obtain ⟨b,tb,rfl⟩ := mem_image.mp mb
  exact mem_image_of_mem ofAdd (add_mem_add ta tb)

variable [Fact p.Prime] [Module (ZMod p) V] [Fintype V]

theorem grid_subgroup (p : ℕ) [Fact p.Prime] [Module (ZMod p) V]
    {E : Finset V} (hk : 1 ≤ k) (zero : 0 ∈ E) (neg : ∀ x ∈ E, -x ∈ E)
    (dbl : (E+E).card ≤ k*E.card) :
    ∃ H : Submodule (ZMod p) V, (H : Set V) ⊆ (↑(E+E+(E+E)) : Set V) ∧
      E.card ≤ sliceLoss (k^2)*p^coords (k^2)*Fintype.card H := by
  let A := E.image ofAdd
  have one : (1:Multiplicative V) ∈ A := mem_image_of_mem ofAdd zero
  have inv (x : Multiplicative V) (m : x ∈ A) : x⁻¹ ∈ A := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp m
    exact mem_image_of_mem ofAdd (neg x hx)
  have size : A.card = E.card := card_image_of_injective _ ofAdd.injective
  have sm : (A^2).card ≤ k*A.card := by
    rw [sq,size,show A = E.image ofAdd from rfl,← image_add]
    exact card_image_le.trans dbl
  obtain ⟨S,P,eq,_,sub,_,tors⟩ := abelianSlices _ (one_le_pow₀ hk (n := 2)) _
    A one inv (growth_doubling hk one sm)
  let H₀ : AddSubgroup V := {
    carrier := {x | ofAdd x ∈ S}
    zero_mem' := S.one_mem
    add_mem' := fun a b => S.mul_mem a b
    neg_mem' := fun a => S.inv_mem a
  }
  let H := AddSubgroup.toZModSubmodule p H₀
  have mem (x : V) : x ∈ H ↔ ofAdd x ∈ P := by
    change ofAdd x ∈ S ↔ _
    rw [← SetLike.mem_coe,← eq]
    rfl
  refine ⟨H,?_,?_⟩
  · intro x hx
    have e := sub ((mem x).mp hx)
    rw [show (4:ℕ) = 2+2 by decide,pow_add,sq,show A = E.image ofAdd from rfl,
      ← image_add,← image_add] at e
    obtain ⟨v,hv,he⟩ := mem_image.mp e
    exact ofAdd.injective he ▸ hv
  have l : P.card ≤ Fintype.card H := by
    let f : ↥P → H := fun x => ⟨x.val.toAdd,(mem _).mpr x.property⟩
    have inj : Function.Injective f := fun _ _ h => Subtype.ext (toAdd.injective (congrArg (fun w : H => w.val) h))
    simpa using Fintype.card_le_of_injective f inj
  have period (x : Multiplicative V) : x^p = 1 := by
    simpa only [ofAdd_nsmul,ofAdd_toAdd,ofAdd_zero] using
      congrArg (ofAdd (α := V)) (ZModModule.char_nsmul_eq_zero p x.toAdd)
  have t := (tors {p} A (Finset.Subset.refl _)
    (fun x _ y _ => ⟨p,mem_singleton_self _,(Fact.out : p.Prime).pos,period _⟩)).1
  simp only [sum_singleton,size] at t
  exact t.trans (Nat.mul_le_mul_left _ l)

omit [DecidableEq V] in
theorem slice_card (H : Submodule (ZMod p) (V × ZMod p)) :
    let T := H.comap (LinearMap.inl (ZMod p) V (ZMod p))
    Fintype.card H ≤ Fintype.card T * p := by
  intro T
  let f (z : H) := z.val.2
  rw [← card_univ]
  apply le_trans _ (show Fintype.card T * (univ : Finset (ZMod p)).card ≤ Fintype.card T * p
    by rw [card_univ,ZMod.card])
  apply card_le_mul_card_image_of_maps_to (f := f) (fun _ _ => mem_univ _) _
  intro b _
  let Y := univ.filter (fun z : H => f z = b)
  by_cases ne : Y.Nonempty
  swap
  · rw [show (univ.filter fun z : H => f z = b) = ∅ from not_nonempty_iff_eq_empty.mp ne]
    simp
  obtain ⟨z,hz⟩ := ne
  let g (x : ↥Y) : T := ⟨x.val.val.1-z.val.1,by
    change (x.val.val.1-z.val.1,(0:ZMod p)) ∈ H
    have h := H.sub_mem x.val.property z.property
    have q : x.val.val.2=z.val.2 := (mem_filter.mp x.property).2.trans (mem_filter.mp hz).2.symm
    rw [show x.val.val-z.val = (x.val.val.1-z.val.1,(0:ZMod p)) from
      Prod.ext rfl (by rw [Prod.snd_sub,q,sub_self])] at h
    exact h⟩
  have inj : Function.Injective g := by
    intro x y e
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (sub_left_inj.mp (congrArg Subtype.val e))
      ((mem_filter.mp x.property).2.trans (mem_filter.mp y.property).2.symm)
  exact (Fintype.card_coe Y).symm.le.trans (Fintype.card_le_of_injective g inj)

theorem primeGrid : PrimeGrid := by
  intro k N p inst hk hp big V _ _ _ _ E size dbl
  have pos := (Fintype.card_pos (α := V)).trans_le size
  have ne := card_pos.mp (Nat.pos_of_mul_pos_left pos)
  have pd : 1 ≤ 8*k^2 := by change 0 < 8*k^2; have : 0 < k := hk; positivity
  obtain ⟨H,sub,h⟩ := grid_subgroup p pd (show 0 ∈ Tag.lift p E from mem_insert_self ..)
    (fun _ => Tag.symm) (Tag.double p ne hk dbl)
  let T := H.comap (LinearMap.inl (ZMod p) V (ZMod p))
  refine ⟨T,fun x hx => Tag.balanced ne hp (sub hx),?_⟩
  let d := coords (gridParam k)
  have l : Fintype.card V ≤ (N*sliceLoss (gridParam k))*(Fintype.card T*p^d*p) := by
    apply size.trans
    apply (Nat.mul_le_mul_left N ((Tag.large p E).trans h)).trans
    apply (Nat.mul_le_mul_left N (Nat.mul_le_mul_left _ (slice_card H))).trans
    unfold T d gridParam
    exact le_of_eq (by ring)
  have strict : Fintype.card V < p*(Fintype.card T*p^d*p) :=
    l.trans_lt (Nat.mul_lt_mul_of_pos_right big (by positivity))
  rw [Module.card_eq_pow_finrank (K := ZMod p) (V := V),
    Module.card_eq_pow_finrank (K := ZMod p) (V := T),ZMod.card,← pow_add,← pow_succ,
    ← pow_succ'] at strict
  have z : Module.finrank (ZMod p) V < Module.finrank (ZMod p) T + d + 1 + 1 := by
    by_contra! h
    exact strict.not_ge (Nat.pow_le_pow_right (by omega) h)
  exact Nat.le_of_lt_succ z

end BGT.CP
