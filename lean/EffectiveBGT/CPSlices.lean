module

public import EffectiveBGT.ConstPower
public import EffectiveBGT.ConstPowerTorsionStatement

@[expose] public noncomputable section

namespace BGT.CP
open Classical Finset
open scoped BigOperators Pointwise

variable {G : Type} [Group G] [DecidableEq G] {A U Y P B : Finset G} {r k M : ℕ}

theorem cosets_by_color {α : Type} [Fintype α] (H : Subgroup G) (eq : (P:Set G) = H)
    (sub : Y ⊆ A) (incl : B ⊆ A^4) (color : ↥Y → α)
    (close : ∀ x y : ↥Y, color x = color y → ∀ u ∈ B, ∀ v ∈ B, x.val*u = y.val*v →
      x.val⁻¹*y.val ∈ H) :
    let T := Y.image (QuotientGroup.mk (s := H))
    Y.card ≤ T.card * P.card ∧ T.card * B.card ≤ (A^5).card * Fintype.card α := by
  let T := Y.image (QuotientGroup.mk (s := H))
  have reps (t : ↥T) : ∃ x : ↥Y, (QuotientGroup.mk x.val : G ⧸ H) = t.val := by
    obtain ⟨x,hx,e⟩ := mem_image.mp t.property
    exact ⟨⟨x,hx⟩,e⟩
  choose a val using reps
  constructor
  · have into : Y ⊆ (T.attach.image (fun t => (a t).val))*P := by
      intro x hx
      let t : ↥T := ⟨_,mem_image_of_mem _ hx⟩
      have e : (a t).val⁻¹*x ∈ (H : Set G) := QuotientGroup.eq.mp (val t)
      rw [← eq] at e
      exact Finset.mem_mul.mpr ⟨_,mem_image_of_mem _ (mem_attach _ t),_,e,mul_inv_cancel_left _ _⟩
    exact (card_le_card into).trans (card_mul_le.trans
      (Nat.mul_le_mul_right _ (card_image_le.trans card_attach.le)))
  let f : ↥T × ↥B → ↥(A^5) × α := fun p => (⟨(a p.1).val * p.2.val,by
    rw [pow_succ' A 4]; exact mul_mem_mul (sub (a _).property) (incl p.2.property)⟩,color (a p.1))
  have inj : Function.Injective f := by
    rintro ⟨s,u⟩ ⟨t,v⟩ e
    have w : (a s).val * u.val = (a t).val * v.val := congrArg Subtype.val (congrArg Prod.fst e)
    have st : s = t := by
      apply Subtype.ext
      rw [← val,← val]
      exact QuotientGroup.eq.mpr (close (a s) (a t) (congrArg Prod.snd e) _ u.property _ v.property w)
    subst t
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel w))
  simpa only [Fintype.card_prod,Fintype.card_coe] using Fintype.card_le_of_injective f inj

def roots (L : Finset ℕ) := L.biUnion fun n => Polynomial.nthRootsFinset n (1:ℂ)

theorem roots_card (L : Finset ℕ) : (roots L).card ≤ ∑ n ∈ L, n := by
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro n _
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)

namespace Spectrum
variable (S : Spectrum A U)

theorem char_pow (i : S.I) {x : G} (h : x ∈ S.H) (n : ℕ) :
    S.char i (x^n) = (S.char i x)^n := by
  induction n with
  | zero => simp [S.char_one]
  | succ n ih => rw [pow_succ,pow_succ,S.map _ _ (S.H.pow_mem h n) _ h,ih]

theorem color (row : Fin r → S.I) (L : Finset ℕ) (sub : Y ⊆ A)
    (tors : ∀ x ∈ Y, ∀ y ∈ Y, ∃ n ∈ L, 0 < n ∧ (x⁻¹*y)^n = 1) :
    ∃ f : ↥Y → Fin r → ↥(roots L), ∀ x y, f x = f y →
      ∀ j, S.char (row j) (x.val⁻¹*y.val) = 1 := by
  by_cases ne : Y.Nonempty
  swap
  · exact ⟨fun x => (ne ⟨_,x.property⟩).elim,fun x => (ne ⟨_,x.property⟩).elim⟩
  obtain ⟨t,mt⟩ := ne
  have p := S.H.inv_mem (S.inc t (sub mt))
  have h (x : ↥Y) := S.inc _ (sub x.property)
  have m (x : ↥Y) (j) : S.char (row j) (t⁻¹*x.val) ∈ roots L := by
    obtain ⟨n,mn,hn,d⟩ := tors t mt _ x.property
    exact mem_biUnion.mpr ⟨n,mn,(Polynomial.mem_nthRootsFinset hn _).mpr (by
      rw [← S.char_pow _ (S.H.mul_mem p (h x)),d,S.char_one])⟩
  refine ⟨fun x j => ⟨_,m x j⟩,?_⟩
  intro x y e j
  have eq : S.char (row j) (t⁻¹*x.val) = S.char (row j) (t⁻¹*y.val) :=
    congrArg Subtype.val (congrFun e j)
  rw [S.map _ _ p _ (h x),S.map _ _ p _ (h y)] at eq
  rw [S.map _ _ (S.H.inv_mem (h x)) _ (h y),S.char_inv _ (h x),
    mul_left_cancel₀ (S.nz _ _) eq,inv_mul_cancel₀ (S.nz _ _)]

theorem in_kernel (inv : ∀ x ∈ A, x⁻¹ ∈ A) (pm : 0 < M) (sm : 1/(M:ℝ)+1/M ≤ 1/10)
    (row : Fin r → S.I) (control : Controls (fun x : ↥(S.core (1/M)) => S.phase x.val) row)
    {u v : G} (hu : u ∈ S.core (1/((2*M:ℕ):ℝ))) (hv : v ∈ S.core (1/((2*M:ℕ):ℝ)))
    (e : ∀ j, S.char (row j) (u*v⁻¹) = 1) :
    u*v⁻¹ ∈ S.core (1/M) ∧ S.phase (u*v⁻¹) = 0 := by
  have p : 0 < (M:ℝ) := by positivity
  have eq : 1/((2*M:ℕ):ℝ)+1/((2*M:ℕ):ℝ) = 1/M := by push_cast; field_simp; ring
  have small : 1/((2*M:ℕ):ℝ)+1/((2*M:ℕ):ℝ) ≤ 1/10 := by rw [eq]; linarith
  obtain ⟨h,s,_⟩ := S.core_mul small hu (S.core_inv inv small hv).1
  rw [eq] at s
  have m := S.mem_core.mpr ⟨h,s⟩
  refine ⟨m,?_⟩
  have b := control ⟨_,m⟩ 0 le_rfl (fun j => by simp [phase,e])
  funext i
  simpa using b i

end Spectrum

theorem abelianSlices : AbelianSlices := by
  intro k hk G _ _ A one inv growth
  have dbl : (A^2).card ≤ k*A.card := by simpa using growth 1
  obtain ⟨U,sub,ne,sz,⟨S⟩⟩ := spectrum_exists one inv dbl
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
  let F := S.flat one inv (by positivity) sm
  let B := S.core (1/((2*radiusInv k:ℕ):ℝ))
  have bn : B.Nonempty := ⟨1,S.core_one one (by positivity)⟩
  have b := S.core_size one inv sub ne hk pd (show 0 < 2*radiusInv k by positivity)
    size dbl (growth _)
  refine ⟨F.kernel,F.ker,rfl,⟨_,F.ker_one⟩,fun _ m =>
    (S.mem_core.mp (F.mem_ker.mp m).1).1,(Global.total G).subgroup_coset _ F.data.groupH,?_⟩
  intro L Y incl tors D
  by_cases ny : Y.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp ny]
  obtain ⟨y,hy⟩ := ny
  obtain ⟨n,mn,pn,_⟩ := tors y hy y hy
  have positive : 1 ≤ ∑ j ∈ L, j :=
    pn.trans_le (single_le_sum (f := fun j => j) (fun _ _ => Nat.zero_le _) mn)
  obtain ⟨f,hf⟩ := S.color row L incl tors
  have close (x y : ↥Y) (e : f x = f y) :
      ∀ u ∈ B, ∀ v ∈ B, x.val*u = y.val*v → x.val⁻¹*y.val ∈ F.kernel := by
    intro u hu v hv w
    have q : x.val⁻¹*y.val = u*v⁻¹ := by rw [← mul_inv_eq_iff_eq_mul.mpr w]; group
    rw [q]
    exact F.mem_ker.mpr (S.in_kernel inv pm sm row c hu hv (by rw [← q]; exact hf x y e))
  obtain ⟨small,pack⟩ := cosets_by_color F.kernel (P := F.ker) rfl incl
    (show B ⊆ A^4 from filter_subset ..) f close
  suffices count : (Y.image (QuotientGroup.mk (s := F.kernel))).card ≤ D from
    ⟨small.trans (Nat.mul_le_mul_right _ count),count⟩
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr bn)
  apply pack.trans
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
  have z : (roots L).card^r ≤ (∑ j ∈ L, j)^coords k :=
    (Nat.pow_le_pow_left (roots_card _) _).trans (Nat.pow_le_pow_right positive h.le)
  apply (Nat.mul_le_mul ((growth 4).trans (Nat.mul_le_mul_left _ b)) z).trans
  unfold D sliceLoss B
  exact le_of_eq (by ring)

end BGT.CP
