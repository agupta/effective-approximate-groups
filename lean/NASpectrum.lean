module
public import CPRank
public import NAPivot
public import NARound
public import Words

@[expose] public section
/-! Approximate real phase coordinates on a bounded neighbourhood.
Only short phase sums are required to be additive. -/
noncomputable section
namespace BGT.NA
open Classical Finset CP
open scoped BigOperators Pointwise

variable {G : Type} [Group G] [DecidableEq G] {D U : Finset G} {ε a b : ℝ} {n : ℕ}

structure Spectrum (D U : Finset G) (ε : ℝ) where
  I : Type
  finite : Fintype I
  v : G → I → ℝ
  unit : v 1 = 0
  add : ∀ x ∈ D^8, ∀ y ∈ D^8, ∀ i, |v x i + v y i| ≤ 3/2 →
    |v (x*y) i - (v x i + v y i)| ≤ ε
  sub : ∀ x ∈ D^8, ∀ y ∈ D^8, ∀ i, |v x i - v y i| ≤ 3/2 →
    |v (x*y⁻¹) i - (v x i - v y i)| ≤ ε
  center : I → G → ℝ
  cap : ∀ i x, |center i x| ≤ 4
  avg : ∀ i, (𝔼 x ∈ U, center i x ^ 2) ≤ 4/1000
  diff : ∀ x ∈ U, ∀ y ∈ U, ∀ i, |center i x - center i y| ≤ 1 →
    |v (x*y⁻¹) i - (center i x - center i y)| ≤ ε
  detect : ∀ x ∈ D^16, (∀ i, |v x i| ≤ 1/10) → x ∈ D^8

attribute [instance] Spectrum.finite

namespace Spectrum
variable (S : Spectrum D U ε) {x y : G}

def close (x : G) (a : ℝ) := ∀ i, |S.v x i| ≤ a

def ball (a : ℝ) := (D^8).filter (fun x => S.close x a ∧ S.close x⁻¹ a)

theorem mem_ball : x ∈ S.ball a ↔ x ∈ D^8 ∧ S.close x a ∧ S.close x⁻¹ a := mem_filter

theorem one_ball (one : (1:G) ∈ D) (p : 0 ≤ a) : 1 ∈ S.ball a :=
  S.mem_ball.mpr ⟨mem_higher one (by decide) one,fun i => by simpa [S.unit] using p,
    fun i => by simpa [S.unit] using p⟩

theorem inv_ball (sym : ∀ x ∈ D, x⁻¹ ∈ D) (h : x ∈ S.ball a) : x⁻¹ ∈ S.ball a := by
  obtain ⟨mx,h,i⟩ := S.mem_ball.mp h
  exact S.mem_ball.mpr ⟨power_sym sym mx,i,by rwa [inv_inv]⟩

theorem mono (le : a ≤ b) : S.ball a ⊆ S.ball b := fun _ h => by
  obtain ⟨m,c,d⟩ := S.mem_ball.mp h
  exact S.mem_ball.mpr ⟨m,fun i => (c i).trans le,fun i => (d i).trans le⟩

theorem sum_close (pe : 0 ≤ ε) (mx : x ∈ D^8) (my : y ∈ D^8)
    (hx : S.close x a) (hy : S.close y b) (le : a+b+ε ≤ 1/10) :
    S.close (x*y) (a+b+ε) := by
  intro i
  have t := (abs_add_le ..).trans (add_le_add (hx i) (hy i))
  have p := S.add x mx y my i (t.trans (by linarith))
  exact (le_trans (abs_sub_abs_le_abs_sub _ _ ) p |> sub_le_iff_le_add.mp).trans
    (by linarith)

theorem combine (sym : ∀ x ∈ D, x⁻¹ ∈ D) (pe : 0 ≤ ε)
    (h : x ∈ S.ball a) (k : y ∈ S.ball b) (le : a+b+ε ≤ 1/10) :
    x*y ∈ S.ball (a+b+ε) := by
  obtain ⟨mx,hx,ix⟩ := S.mem_ball.mp h
  obtain ⟨my,hy,iy⟩ := S.mem_ball.mp k
  have p := S.sum_close pe mx my hx hy le
  have g : x*y ∈ D^16 := by rw [show (16:ℕ) = 8+8 by decide,pow_add]; exact mul_mem_mul mx my
  refine S.mem_ball.mpr ⟨S.detect _ g (fun i => (p i).trans le),p,?_⟩
  rw [mul_inv_rev,add_comm a b]
  exact S.sum_close pe (power_sym sym my) (power_sym sym mx) iy ix (by linarith)

theorem word (one : (1:G) ∈ D) (sym : ∀ x ∈ D, x⁻¹ ∈ D)
    (pe : 0 ≤ ε) (pa : 0 ≤ a) (w : List G) (m : ∀ x ∈ w, x ∈ S.ball a)
    (le : w.length * (a+ε) ≤ (1:ℝ)/10) :
    w.prod ∈ S.ball (w.length * (a+ε)) ∧ ∀ i,
      |S.v w.prod i - Local.weightSum (fun x => S.v x i) w| ≤ w.length*ε := by
  induction w with
  | nil => simp [S.unit,S.one_ball one (le_refl (0:ℝ))]
  | cons x w ih =>
    rw [List.length_cons,Nat.cast_succ,add_mul,one_mul] at le
    have hx := m x (by simp)
    obtain ⟨p,h⟩ := ih (fun y hy => m y (by simp [hy])) (by linarith)
    rw [List.prod_cons,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm,
      add_right_comm a ε]
    refine ⟨S.combine sym pe hx p (by linarith),?_⟩
    intro i
    obtain ⟨mx,cx,_⟩ := S.mem_ball.mp hx
    obtain ⟨my,cy,_⟩ := S.mem_ball.mp p
    have t := (abs_add_le ..).trans (add_le_add (cx i) (cy i))
    have d := S.add _ mx _ my i (t.trans (by linarith))
    rw [Local.weightSum_cons,abs_le]
    constructor <;> linarith [abs_le.mp d,abs_le.mp (h i)]

theorem pads (one : (1:G) ∈ D) (sym : ∀ x ∈ D, x⁻¹ ∈ D)
    (pe : 0 ≤ ε) (pa : 0 ≤ a) (le : 70*(n:ℝ)*(a+ε) ≤ 1/10)
    (col : Fin n → ↥(S.ball a)) (e : Fin n → ℕ) (bound : ∀ i, e i ≤ 70) :
    ∃ z ∈ D^8, S.close z (1/10) ∧ ∀ i,
      |S.v z i - ∑ j, (e j:ℝ)*S.v (col j).val i| ≤ 70*n*ε := by
  let w := (List.finRange n).flatMap (fun j => List.replicate (e j) (col j).val)
  have size : (w.length:ℝ) ≤ 70*n := by
    have l : w.length = ∑ j, e j := by
      rw [show w = _ from rfl,List.length_flatMap,← List.sum_toFinset _ (List.nodup_finRange n),
        List.toFinset_finRange]
      simp
    rw [l]
    exact_mod_cast ((sum_le_sum (s := univ) (fun i _ => bound i)).trans_eq (by simp [mul_comm]))
  have mem (x : G) (hx : x ∈ w) : x ∈ S.ball a := by
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hx
    rw [(List.eq_of_mem_replicate hj)]
    exact (col j).property
  obtain ⟨m,h⟩ := S.word one sym pe pa w mem
    ((mul_le_mul_of_nonneg_right size (by positivity)).trans le)
  obtain ⟨u,b,_⟩ := S.mem_ball.mp m
  refine ⟨w.prod,u,fun i => (b i).trans
    ((mul_le_mul_of_nonneg_right size (by positivity)).trans le),?_⟩
  intro i
  have z : Local.weightSum (fun x => S.v x i) w = ∑ j, (e j:ℝ)*S.v (col j).val i := by
    have aux (l : List (Fin n)) : Local.weightSum (fun x => S.v x i)
        (l.flatMap (fun j => List.replicate (e j) (col j).val)) =
        Local.weightSum (fun j => (e j:ℝ)*S.v (col j).val i) l := by
      induction l with
      | nil => simp
      | cons j l ih => rw [List.flatMap_cons,Local.weightSum_append,Local.weightSum_replicate,
          ih,Local.weightSum_cons]
    rw [show w = _ from rfl,aux,Local.weightSum,← List.sum_toFinset _ (List.nodup_finRange n),
      List.toFinset_finRange]
  rw [← z]
  exact (h i).trans (mul_le_mul_of_nonneg_right size pe)

end Spectrum
end BGT.NA
