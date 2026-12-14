module
public import EffectiveBGT.CPFlat
public import EffectiveBGT.Volume

@[expose] public noncomputable section
/-! In additive coordinates every word has exactly its signed counts.
This sharpens step, properness, and both volume inequalities. -/
namespace BGT.CP
open Classical Finset Local Local.Chart
open scoped BigOperators Pointwise

variable {G I : Type} [Group G] {r n : ℕ}

theorem tree1 {w : Word r} (h : Tree n w) (e : n = 1) : ∃ a, w = [a] := by
  cases h with
  | leaf => exact ⟨_,rfl⟩
  | node l m => have := l.bound; have := m.bound; omega

theorem tree2 {w : Word r} (h : Tree n w) (e : n = 2) :
    ∃ a b, w = Local.bracket [a] [b] := by
  cases h with
  | leaf => contradiction
  | node l m =>
    have := l.bound
    have := m.bound
    obtain ⟨a,rfl⟩ := tree1 l (by omega)
    obtain ⟨b,rfl⟩ := tree1 m (by omega)
    exact ⟨a,b,rfl⟩

theorem balance_integral (w : Word r) : ∃ n : Fin r → ℤ, ∀ i, balance w i = (n i:ℝ) := by
  induction w with
  | nil => exact ⟨0,fun _ => by simp [balance]⟩
  | cons a w ih =>
    obtain ⟨n,h⟩ := ih
    refine ⟨fun i => (if a.1 = i then if a.2 then 1 else -1 else 0)+n i,?_⟩
    intro i
    change (if a.1 = i then signed a else 0) + balance w i = _
    rw [h]
    simp [signed]

namespace Flat
variable (F : Flat G I)

theorem e_val : F.quot.e.val = 0 := (F.val F.one).trans F.unit

theorem prod_val {w : List F.Q} {z : F.Q} (h : F.quot.Product w z) (i : I) :
    z.val i = weightSum (fun x : F.Q => x.val i) w := by
  induction w generalizing z with
  | nil => rw [h.nil,F.e_val]; simp
  | cons x w ih =>
    obtain ⟨a,b,p,q,m⟩ := h.cut _ [x] w rfl
    change a.val+b.val=z.val at m
    rw [← m,Pi.add_apply,p.single,ih q,weightSum_cons]

theorem signed_sum (g : Fin r → F.Q) (w : Word r) (i : I) :
    weightSum (fun x : F.Q => x.val i) (w.map (F.quot.readLetter g)) =
      ∑ j, balance w j * (g j).val i := by
  induction w with
  | nil => simp [balance]
  | cons a w ih =>
    have up (j : Fin r) :
        balance (a::w) j = (if a.1 = j then signed a else 0)+balance w j := weightSum_cons _ _ _
    simp only [List.map_cons,weightSum_cons,up,add_mul,sum_add_distrib,ite_mul,zero_mul,
      sum_ite_eq,mem_univ,ite_true,ih]
    simp [readLetter,signed,ite_mul,quot,flip]
    split <;> rfl

theorem reorder {g : Fin r → F.Q} {N : Fin r → ℝ} {w : Word r} {z : F.Q}
    (box : F.quot.Box g N (values F.quot g N))
    (fit : Fits N w) (h : F.quot.Product (w.map (F.quot.readLetter g)) z) :
    ∃ n : Fin r → ℤ, (∀ i, |(n i:ℝ)| ≤ N i) ∧ F.quot.Product (F.quot.sequence g n) z := by
  obtain ⟨n,e⟩ := balance_integral w
  have b (i) : |(n i:ℝ)| ≤ N i := by rw [← e]; exact (balance_le _ _).trans (fit i)
  obtain ⟨y,hy⟩ := box.1 (ordered n) (ordered_fits.mpr b)
  have eq : z = y := by
    apply Subtype.ext
    funext i
    simp only [F.prod_val h,F.prod_val hy,F.signed_sum,e,balance_ordered]
  exact ⟨n,b,eq.symm ▸ hy⟩

theorem commutator {g : Fin r → F.Q} (a b : Local.Letter r)
    {C : Chart F.quot} (sm : ∀ i, C.d (g i) ≤ 1/1000000) :
    F.quot.Product ((Local.bracket [a] [b]).map (F.quot.readLetter g)) F.quot.e := by
  let w := (Local.bracket [a] [b]).map (F.quot.readLetter g)
  have p : F.quot.Product w (F.quot.val w) := C.product _
    ((C.word_length_bound g sm (Local.bracket [a] [b])).trans (by
      rw [show (Local.bracket [a] [b]).length = 4 from rfl]; norm_num))
  have eq : F.quot.val w = F.quot.e := by
    apply Subtype.ext
    funext i
    rw [F.e_val,F.prod_val p i]
    obtain ⟨j,s⟩ := a
    obtain ⟨k,t⟩ := b
    cases s <;> cases t <;>
      simp [w,Local.bracket,reverseSigns,readLetter,quot,flip]
  exact eq ▸ p

variable {F} {C : Chart F.quot} {δ : ℝ} {g : Fin r → F.Q} {m : Fin r → ℝ} {S : ℕ → F.Q → Prop}
    (T : Tower δ C g m S) (b : Local.Chart.Budget r n δ)
include T b

theorem exact_card : (C.progression g (sides δ m)).card = volume (sides δ m) := by
  apply Nat.le_antisymm _ (T.volume_lower b)
  let f := fun i => ⌊sides δ m i⌋₊
  let eval : Points f → F.Q := fun p => F.quot.val (F.quot.sequence g (raw p))
  have sub : C.progression g (sides δ m) ⊆ univ.image eval := by
    intro z hz
    obtain ⟨w,fit,h⟩ := mem_progression.mp hz
    obtain ⟨l,hl,p⟩ := F.reorder (C.values_box T.side_cost (b.cost.trans (by norm_num))) fit h
    have le (i) : |(l i:ℝ)| ≤ (f i:ℝ) := by
      have a : ((l i).natAbs:ℝ) ≤ sides δ m i := by simpa using hl i
      have q : ((l i).natAbs:ℝ) ≤ (f i:ℝ) := by exact_mod_cast (Nat.le_floor a)
      simpa using q
    obtain ⟨q,hq⟩ := raw_exists le
    exact mem_image.mpr ⟨q,mem_univ _,by unfold eval; rw [hq,Paths.product_val p]⟩
  apply (card_le_card sub).trans
  apply card_image_le.trans
  rw [card_univ,points_card,volume_eq]

theorem exact_normal : F.quot.Normal (C.progression g (sides δ m)) r 1 1 := by
  have small (i : Fin r) := (T.gen i).trans ((T.le i).trans b.small)
  refine ⟨le_rfl,g,sides δ m,T.side_pos,T.main_box b,?_,?_,?_,?_,?_⟩
  · intro w hw
    obtain ⟨a,d,rfl⟩ := tree2 hw rfl
    exact F.commutator a d small
  · intro i j _ a d
    let N (k : Fin r) := if j < k then 1 * sides δ m k / (sides δ m i * sides δ m j) else 0
    have le (k : Fin r) : N k * C.d (g k) ≤ δ := by
      unfold N
      split
      · rw [one_mul]
        exact (mul_le_mul_of_nonneg_right (div_le_self (T.side_pos k).le
          (one_le_mul_of_one_le_of_one_le (T.side_one i) (T.side_one j))) (C.nn _)).trans
            (T.side_cost k)
      rw [zero_mul]; exact b.pos.le
    refine ⟨_,C.values_box le (b.cost.trans (by norm_num)),_,⟨[],?_,?_⟩,
      F.commutator (i,a) (j,d) small⟩
    · intro k
      simp only [List.filter_nil,List.length_nil,Nat.cast_zero]
      have := T.side_pos k
      have := T.side_pos i
      have := T.side_pos j
      split <;> positivity
    exact C.product [] (by simp)
  · intro l hl
    simp only [div_one] at hl
    refine ⟨_,T.realization (T.exponent_bound b hl),?_⟩
    intro j hj p
    simp only [div_one] at hj
    exact T.proper j l (T.exponent_bound b hj) (T.exponent_bound b hl) (Paths.product_val p)
  · rw [one_mul,exact_card T b]
  rw [one_mul,exact_card T b]

end Flat
end BGT.CP
