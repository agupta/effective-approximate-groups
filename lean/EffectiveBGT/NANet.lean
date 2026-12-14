module
public import EffectiveBGT.NACyclic
public import EffectiveBGT.NADistance

@[expose] public noncomputable section
/-! Distorted finite nets. They need only be accurate after
conjugation by a prescribed finite number of factors. -/
namespace BGT.NA
open Classical Finset
open scoped BigOperators Pointwise

variable {G : Type} [Group G] [DecidableEq G] {D E : Finset G}
  {T k : ℕ}

set_option maxRecDepth 8192

structure NetAt (D E : Finset G) (T j : ℕ) where
  I : Type
  finite : Fintype I
  gen : I → G
  mem : ∀ i, gen i ∈ D^j
  tag : G → I
  near : ∀ g ∈ D^j, ∀ v ∈ D^(j*T*Fintype.card I), ∀ y ∈ D^(j+1),
    y⁻¹*(g⁻¹*(v⁻¹*gen (tag g)*v))*y ∈ E

attribute [instance] NetAt.finite

abbrev Net (D E : Finset G) (T : ℕ) := NetAt D E T 80

namespace Net
variable (N : Net D E T) [NeZero T]
  (C : Cutoff D E (layers k T))

abbrev Box := Cyc N.I T

def w (z : N.Box) := Cyc.word N.gen z
def e (g : G) : N.Box := Cyc.bump T (N.tag g)

omit [NeZero T] in
theorem move (sym : ∀ a ∈ D, a⁻¹ ∈ D)
    {g h v : G} (hg : g ∈ D^80) (hh : h ∈ D^80)
    (hv : v ∈ D^(80*T*Fintype.card N.I)) (u : G) (a : G) (ha : a ∈ D) :
    (u*g*h*a⁻¹)⁻¹*(u*(v⁻¹*N.gen (N.tag g)*v)*h*a⁻¹) ∈ E := by
  have l : h*a⁻¹ ∈ D^81 := by
    rw [show (81:ℕ) = 80+1 by decide,pow_succ]
    exact mul_mem_mul hh (sym _ ha)
  have q : (u*g*h*a⁻¹)⁻¹*(u*(v⁻¹*N.gen (N.tag g)*v)*h*a⁻¹) =
      (h*a⁻¹)⁻¹*(g⁻¹*(v⁻¹*N.gen (N.tag g)*v))*(h*a⁻¹) := by group
  rw [q]
  exact N.near g hg v hv _ l

theorem increment (one : (1:G) ∈ D) (sym : ∀ a ∈ D, a⁻¹ ∈ D)
    (p : 0 < k) (t : 1 < T) (growth : (D^4).card ≤ k*D.card)
    (X : Finset G) {g h : G} (hg : g ∈ D^80) (hh : h ∈ D^80) :
    (𝔼 z : N.Box, C.sep k X (N.w (z*N.e g)*h) (N.w z*g*h)) ≤ 5*C.energy k/T := by
  have tp : 0 < T := by omega
  have ep := C.positive one sym k
  have aux (z : N.Box) : C.sep k X (N.w (z*N.e g)*h) (N.w z*g*h) ≤
      C.energy k/T + (4*C.energy k)*Cyc.face (N.tag g) z := by
    by_cases hz : z.toAdd (N.tag g) = -1
    · rw [Cyc.face,ite_eq_left hz,mul_one]
      exact (C.sep_bd ..).trans (le_add_of_nonneg_left (by positivity))
    rw [Cyc.face,ite_eq_right hz,mul_zero,add_zero,C.flip]
    obtain ⟨v,hv,eq⟩ := Cyc.insert_letter one t N.mem (N.tag g) z hz
    unfold w e
    rw [eq]
    exact C.smooth one sym p tp growth _ _ _ (N.move sym hg hh hv _)
  apply (expect_le_expect (s := univ) (fun z _ => aux z)).trans
  rw [expect_add_distrib,expect_const univ_nonempty,← mul_expect,Cyc.exp_face]
  exact le_of_eq (by ring)

theorem basic (one : (1:G) ∈ D) (sym : ∀ a ∈ D, a⁻¹ ∈ D)
    (p : 0 < k) (t : 1 < T) (growth : (D^4).card ≤ k*D.card)
    (X : Finset G) {g : G} (hg : g ∈ D^80) :
    (𝔼 z : N.Box, C.sep k X (N.w (z*N.e g)) (N.w z*g)) ≤ 5*C.energy k/T := by
  simpa only [mul_one] using N.increment C one sym p t growth X hg (one_mem_pow one)

theorem product (one : (1:G) ∈ D) (sym : ∀ a ∈ D, a⁻¹ ∈ D)
    (p : 0 < k) (t : 1 < T) (growth : (D^4).card ≤ k*D.card)
    (X : Finset G) {g h : G} (hg : g ∈ D^40) (hh : h ∈ D^40) :
    (𝔼 z : N.Box, C.sep k X (N.w (z*N.e (g*h))) (N.w (z*(N.e g*N.e h)))) ≤
      45*C.energy k/T := by
  have l := N.basic C one sym p t growth X (into_power one (by decide : 40+40 ≤ 80) hg hh)
  have r := N.increment C one sym p t growth X (pow_subset_pow_right one (by decide) hg)
    (pow_subset_pow_right one (by decide) hh)
  have b := N.basic C one sym p t growth X (pow_subset_pow_right one (by decide) hh)
  rw [← Fintype.expect_equiv (Equiv.mulRight (N.e g))
    (fun z => C.sep k X (N.w (z*N.e g*N.e h)) (N.w (z*N.e g)*h)) _ (fun _ => rfl)] at b
  apply (expect_le_expect (s := univ) (fun z _ => C.tri k X (N.w (z*N.e (g*h)))
    (N.w z*(g*h)) (N.w (z*N.e g)*h) (N.w (z*(N.e g*N.e h))))).trans
  have e (z : N.Box) :
      C.sep k X (N.w z*(g*h)) (N.w (z*N.e g)*h) = C.sep k X (N.w (z*N.e g)*h) (N.w z*g*h) := by
    rw [C.flip,← mul_assoc]
  have f (z : N.Box) :
      C.sep k X (N.w (z*N.e g)*h) (N.w (z*(N.e g*N.e h))) =
        C.sep k X (N.w (z*N.e g*N.e h)) (N.w (z*N.e g)*h) := by rw [C.flip,← mul_assoc]
  simp only [e,f,expect_add_distrib,← mul_expect]
  rw [div_eq_mul_inv] at l r b ⊢
  linarith only [l,r,b]

end Net
end BGT.NA
