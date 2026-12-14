module
public import EffectiveBGT.ChartCount

@[expose] public noncomputable section
/-! A discrete Brunn–Minkowski bound with one unit of padding in each
independent direction. The final statement allows arbitrary multiplicities
and only asks for translates of the source fibres in the target. -/
namespace BGT.CP
open Classical Finset LogRank
open scoped BigOperators

abbrev Vec (n : ℕ) := Fin n → ℝ
def Vertex {n : ℕ} (e : Vec n) := ∀ i, e i = 0 ∨ e i = 1

variable {n : ℕ}

def drop (x : Vec (n+1)) : Vec n := fun i => x i.succ

theorem lift_vertex (b : ℝ) (hb : b = 0 ∨ b = 1) {e : Vec n} (he : Vertex e) :
    Vertex (Fin.cons b e : Vec (n+1)) := by
  intro i
  cases i using Fin.cases with
  | zero => exact hb
  | succ i => simpa using he i

theorem two_rows {X Y : Finset (Vec (n+1))} {e : Vec n}
    (vertex : Vertex e)
    (out : ∀ x ∈ X, ∀ y ∈ X, ∀ u, Vertex u → x-y+u ∈ Y)
    {a b : Vec n} {j : ℕ} (hj : 0 < j) (ma : a ∈ layer drop X j)
    (mb : b ∈ layer drop X j) :
    a-b+e ∈ layer drop Y (2*j) := by
  let L := fibre drop X a
  let R := fibre drop X b
  let Z := fibre drop Y (a-b+e)
  have l : j ≤ L.card := (mem_layer drop hj).mp ma
  have r : j ≤ R.card := (mem_layer drop hj).mp mb
  obtain ⟨x,hx,maxx⟩ := exists_max_image L (fun x => x 0) (card_pos.mp (hj.trans_le l))
  obtain ⟨y,hy,maxy⟩ := exists_max_image R (fun y => y 0) (card_pos.mp (hj.trans_le r))
  let p (u v : Vec (n+1)) (t : ℝ) := u - v + (Fin.cons t e : Vec (n+1))
  have ok {u v : Vec (n+1)} (hu : u ∈ L) (hv : v ∈ R) {t : ℝ} (ht : t = 0 ∨ t = 1) :
      p u v t ∈ Z := by
    obtain ⟨mu,eu⟩ := mem_filter.mp hu
    obtain ⟨mv,ev⟩ := mem_filter.mp hv
    refine mem_filter.mpr ⟨out u mu v mv _ (lift_vertex t ht vertex),?_⟩
    rw [← eu,← ev]
    funext i
    simp [drop,p]
  let f (u) := p u y 0
  let g (v) := p x v 1
  have left : Set.InjOn f L :=
    fun _ _ _ _ h => sub_left_inj.mp (add_right_cancel h)
  have right : Set.InjOn g R :=
    fun _ _ _ _ h => sub_right_inj.mp (add_right_cancel h)
  have dis : Disjoint (L.image f) (R.image g) := by
    apply disjoint_left.mpr
    intro z hz h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨v,hv,eq⟩ := mem_image.mp h
    have d := congrFun eq 0
    simp [f,g,p] at d
    linarith [maxx u hu,maxy v hv]
  rw [mem_layer drop (by omega),two_mul]
  apply (Nat.add_le_add l r).trans
  rw [← card_image_iff.mpr left,← card_image_iff.mpr right,← card_union_of_disjoint dis]
  exact card_le_card (union_subset (image_subset_iff.mpr (fun _ hu => ok hu hy (.inl rfl)))
    (image_subset_iff.mpr (fun _ hv => ok hx hv (.inr rfl))))

theorem padded (X Y : Finset (Vec n))
    (out : ∀ x ∈ X, ∀ y ∈ X, ∀ e, Vertex e → x-y+e ∈ Y) :
    2^n*X.card ≤ Y.card := by
  induction n with
  | zero =>
    rw [pow_zero,one_mul]
    by_cases h : X.Nonempty
    · obtain ⟨x,hx⟩ := h
      have ex := out x hx x hx 0 (fun _ => .inl rfl)
      exact (card_le_one.mpr (fun _ _ _ _ => Subsingleton.elim ..)).trans
        (card_pos.mpr ⟨_,ex⟩)
    simp [not_nonempty_iff_eq_empty.mp h]
  | succ n ih =>
    rw [pow_succ',mul_assoc]
    apply le_trans _ (layer_bound drop Y X.card)
    apply Nat.mul_le_mul_left
    conv_lhs => rhs; rw [count_layers drop X]
    rw [Finset.mul_sum]
    exact sum_le_sum (fun j _ => ih _ _ (fun _ ha _ hb _ he =>
      two_rows he out (Nat.succ_pos j) ha hb))

theorem padded_fibres {G : Type} {X Y : Finset G} (B P : G → Vec n)
    (out : ∀ y ∈ X, ∀ e, Vertex e → ∃ f : G → G, Set.InjOn f X ∧
      ∀ x ∈ X, f x ∈ Y ∧ P (f x) = B x - B y + e) :
    2^n * X.card ≤ Y.card := by
  have one : X.card ≤ Y.card := by
    by_cases h : X.Nonempty
    · obtain ⟨y,hy⟩ := h
      obtain ⟨f,inj,hf⟩ := out y hy 0 (fun _ => .inl rfl)
      exact card_le_card_of_injOn f (fun x hx => (hf x hx).1) inj
    simp [not_nonempty_iff_eq_empty.mp h]
  conv_lhs => rhs; rw [count_layers B X]
  conv_rhs => rw [count_layers P Y]
  rw [Finset.mul_sum]
  apply le_trans _ (sum_le_sum_of_subset (f := fun j => (layer P Y (j+1)).card)
    (range_mono one))
  apply sum_le_sum
  intro j _
  apply padded
  intro a ha b hb e he
  rw [mem_layer _ (Nat.succ_pos _)] at ha hb ⊢
  obtain ⟨y,hy⟩ := card_pos.mp ((Nat.succ_pos _).trans_le hb)
  obtain ⟨my,ey⟩ := mem_filter.mp hy
  obtain ⟨f,inj,hf⟩ := out y my e he
  apply ha.trans
  refine card_le_card_of_injOn f ?_ (inj.mono (filter_subset ..))
  intro x hx
  obtain ⟨mx,ex⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨(hf x mx).1,by rw [(hf x mx).2,ex,ey]⟩

end BGT.CP
