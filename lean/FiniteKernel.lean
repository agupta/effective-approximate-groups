module
public import ExplicitCorollariesStatement
public import Mathlib.GroupTheory.IndexNormal
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.Tactic.Group

@[expose] public section
noncomputable section
namespace BGT.LogRank
open Classical Subgroup
open scoped Pointwise
variable {G H : Type} [Group G] [Group H] {M D n : ℕ}

theorem lower_map (f : G →* H) (onto : Function.Surjective f) (n : ℕ) :
    (lowerCentralSeries G n).map f = lowerCentralSeries H n := by
  induction n with
  | zero => exact map_top_of_surjective f onto
  | succ n ih =>
    change map f ⁅lowerCentralSeries G n, ⊤⁆ = ⁅lowerCentralSeries H n, ⊤⁆
    rw [map_commutator,ih,map_top_of_surjective _ onto]

theorem lower_le (I : Subgroup G) [I.Normal] [Group.IsNilpotent (G ⧸ I)]
    (le : Group.nilpotencyClass (G ⧸ I) ≤ n) : lowerCentralSeries G n ≤ I := by
  have e := lower_map (QuotientGroup.mk' I) QuotientGroup.mk_surjective n
  rw [lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr le,
    Subgroup.map_eq_bot_iff,QuotientGroup.ker_mk'] at e
  exact e

theorem lower_quotient (n : ℕ) :
    ∃ _ : Group.IsNilpotent (G ⧸ lowerCentralSeries G n),
      Group.nilpotencyClass (G ⧸ lowerCentralSeries G n) ≤ n := by
  let I := lowerCentralSeries G n
  have e : lowerCentralSeries (G ⧸ I) n = ⊥ := by
    rw [← lower_map (QuotientGroup.mk' I) QuotientGroup.mk_surjective,
      Subgroup.map_eq_bot_iff,QuotientGroup.ker_mk']
  letI : Group.IsNilpotent (G ⧸ I) := nilpotent_iff_lowerCentralSeries.mpr ⟨n,e⟩
  exact ⟨inferInstance,
    lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp e⟩

theorem lower_normal (V : Subgroup G) [V.Normal] (n : ℕ) :
    ((lowerCentralSeries V n).map V.subtype).Normal := by
  constructor
  rintro _ ⟨x,hx,rfl⟩ g
  let f : V →* V := (MulAut.conjNormal g : MulAut V).toMonoidHom
  exact ⟨f x,lowerCentralSeries.map f n ⟨_,hx,rfl⟩,rfl⟩

theorem core_index (V : Subgroup G) [V.FiniteIndex] (h : V.index ≤ M) :
    V.normalCore.index ≤ M.factorial := by
  have e : V.normalCore.index ∣ V.index.factorial := by
    rw [normalCore_eq_ker,index_ker,index_eq_card,← Nat.card_perm]
    exact card_subgroup_dvd_card (MulAction.toPermHom G (G ⧸ V)).range
  exact (Nat.le_of_dvd (Nat.factorial_pos _) e).trans (Nat.factorial_le h)

/-- Take a characteristic term in the normal core. Its image in the original
structured subgroup lies in the original finite kernel. -/
theorem core_structure (V : Subgroup G) [V.FiniteIndex] (idx : V.index ≤ M)
    (f : V →* H) (inj : Function.Injective f) (I : Subgroup H) [I.Normal] [Finite I]
    [Group.IsNilpotent (H ⧸ I)] (h : 2^Group.nilpotencyClass (H ⧸ I) ≤ D)
    {T : Set G} (inside : ∀ x : V, f x ∈ I → x.val ∈ T) :
    Structure G M D T := by
  let W := V.normalCore
  let i := Subgroup.inclusion V.normalCore_le
  let n := Group.nilpotencyClass (H ⧸ I)
  let N := lowerCentralSeries W n
  have sub : ∀ x ∈ N, f (i x) ∈ I := fun x hx =>
    lower_le I (le_refl n) (lowerCentralSeries.map (f.comp i) n ⟨_,hx,rfl⟩)
  let e : N → I := fun x => ⟨_,sub _ x.property⟩
  have fi : Finite N := Finite.of_injective e (by
    intro x y he
    exact Subtype.ext (Subgroup.inclusion_injective V.normalCore_le
      (inj (congrArg Subtype.val he))))
  obtain ⟨nil,cls⟩ := lower_quotient (G := W) n
  refine ⟨W,inferInstance,N,inferInstance,inferInstance,core_index V idx,fi,
    lower_normal W n,?_,nil,(Nat.pow_le_pow_right (by decide) cls).trans h⟩
  rintro _ ⟨x,hx,rfl⟩
  exact inside _ (sub x hx)



theorem centralize (V : Subgroup G) [V.FiniteIndex] (N : Subgroup V) [N.Normal]
    [Finite N] [Group.IsNilpotent (V ⧸ N)] (cls : Group.nilpotencyClass (V ⧸ N) ≤ n) :
    ∃ (H : Subgroup G) (_ : Group.IsNilpotent H), H.FiniteIndex ∧
      H.index ≤ V.index * (Nat.card N).factorial ∧ Group.nilpotencyClass H ≤ n+1 := by
  let f : V →* MulAut N := MulAut.conjNormal
  let J := f.ker
  have bound : J.index ≤ (Nat.card N).factorial := by
    rw [show J = f.ker from rfl,index_ker,← Nat.card_perm]
    let g : f.range → Equiv.Perm N := fun x => x.val.toEquiv
    exact Nat.card_le_card_of_injective g (by
      intro x y he
      exact Subtype.ext (MulEquiv.ext (fun a => congrArg (fun e : Equiv.Perm N => e a) he)))
  have cen : lowerCentralSeries J n ≤ center J := by
    intro x hx
    have d : x.val ∈ N := lower_le N cls (lowerCentralSeries_map_subtype_le J n ⟨_,hx,rfl⟩)
    apply mem_center_iff.mpr
    intro y
    have e : f y.val = 1 := y.property
    have q : y.val*x.val*y.val⁻¹ = x.val :=
      congrArg (fun e : MulAut N => (e ⟨_,d⟩).val) e
    exact Subtype.ext (mul_inv_eq_iff_eq_mul.mp q)
  have e := lowerCentralSeries_succ_eq_bot cen
  letI : Group.IsNilpotent J := nilpotent_iff_lowerCentralSeries.mpr ⟨n+1,e⟩
  let H := J.map V.subtype
  let g : J →* H := V.subtype.subgroupMap J
  have onto : Function.Surjective g := by
    rintro ⟨_,x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  have idx : H.index = J.index * V.index := index_map_subtype J
  have fin : H.FiniteIndex := finiteIndex_iff.mpr (by
    rw [idx]
    exact mul_ne_zero (show J.FiniteIndex from inferInstance).index_ne_zero
      (show V.FiniteIndex from inferInstance).index_ne_zero)
  exact ⟨H,nilpotent_of_surjective g onto,fin,by rw [idx,mul_comm]; exact Nat.mul_le_mul_left _ bound,
    (nilpotencyClass_le_of_surjective g onto).trans
      (lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp e)⟩

end BGT.LogRank
