module

public import Support

@[expose] public section

/-! Section 4. Factor the words with a fixed ideal at the middle mark
into independent rank slices on its two sides. -/
namespace SharpPoset
open Finset
open scoped Classical
noncomputable section
variable {P : Type} [PartialOrder P] [Fintype P]

def pos (f : Word P) (a : P) := (f.val a).val

theorem pos_inj (f : Word P) : Function.Injective (pos f) :=
  fun _ _ e => f.property.1 (Fin.ext e)

theorem pos_lt (f : Word P) {a b : P} (h : a < b) : pos f a < pos f b :=
  f.property.2 h

theorem pos_bound (f : Word P) (a : P) : pos f a < Fintype.card P := (f.val a).isLt

theorem earlier_card (f : Word P) (a : P) : (earlier f a).card = pos f a := by
  have bij := (Fintype.bijective_iff_injective_and_card f.val).mpr
    ⟨f.property.1,(Fintype.card_fin _).symm⟩
  rw [← card_range (pos f a)]
  refine card_bij (fun b _ => pos f b)
    (fun b hb => mem_range.mpr (mem_filter.mp hb).2)
    (fun _ _ _ _ h => pos_inj f h) ?_
  intro n hn
  have lt := mem_range.mp hn
  obtain ⟨b,hb⟩ := bij.2 ⟨n,lt.trans (pos_bound f a)⟩
  have e : pos f b = n := congrArg Fin.val hb
  exact ⟨b,mem_filter.mpr ⟨mem_univ _,show pos f b < pos f a from e.trans_lt lt⟩,e⟩

theorem rank_pos (f : Word P) (a : P) : rank f a = 1 + pos f a := by
  rw [rank,earlier_card]

def rest (y : P) (B : Finset P) := (insert y B)ᶜ

variable {y : P} {B : Finset P}

omit [PartialOrder P] in
theorem rest_mem (a : P) : a ∈ rest y B ↔ a ∉ B ∧ a ≠ y := by
  simp [rest,and_comm]

theorem rest_size (h : Boundary y B) :
    B.card + 1 + (rest y B).card = Fintype.card P := by
  have le := card_le_card (subset_univ (insert y B))
  rw [card_insert_of_notMem h.fresh,card_univ] at le
  rw [rest,card_compl,card_insert_of_notMem h.fresh]
  omega

def Fiber (y : P) (B : Finset P) := {f : Word P // earlier f y = B}

instance : Fintype (Fiber y B) := by unfold Fiber; infer_instance

theorem middle_pos (f : Fiber y B) : pos f.val y = B.card :=
  (earlier_card f.val y).symm.trans (congrArg card f.property)

theorem left_pos (f : Fiber y B) (a : ↥B) : pos f.val a < B.card := by
  rw [← middle_pos f]
  have ha : a.val ∈ earlier f.val y := by rw [f.property]; exact a.property
  exact (mem_filter.mp ha).2

theorem right_pos (f : Fiber y B) (a : ↥(rest y B)) : B.card < pos f.val a := by
  rw [← middle_pos f]
  obtain ⟨ha,ne⟩ := (rest_mem _).mp a.property
  apply lt_of_not_ge
  intro le
  rcases le.eq_or_lt with e | lt
  · exact ne (pos_inj f.val e)
  apply ha
  have hm : a.val ∈ earlier f.val y := mem_filter.mpr ⟨mem_univ _,lt⟩
  rw [f.property] at hm
  exact hm

def leftWord (f : Fiber y B) : Word ↥B := by
  refine ⟨fun a => ⟨pos f.val a, by rw [Fintype.card_coe]; exact left_pos f a⟩,
    fun _ _ h => Subtype.ext (pos_inj f.val (congrArg (@Fin.val (Fintype.card ↥B)) h)),
    fun _ _ h => pos_lt f.val h⟩

def rightWord (h : Boundary y B) (f : Fiber y B) : Word ↥(rest y B) := by
  have bound (a : ↥(rest y B)) :
      pos f.val a - (B.card+1) < Fintype.card ↥(rest y B) := by
    rw [Fintype.card_coe]
    have := rest_size h
    have := pos_bound f.val a
    have := right_pos f a
    omega
  refine ⟨fun a => ⟨_,bound a⟩,?_,?_⟩
  · intro a b e
    have eq : pos f.val a - (B.card+1) = pos f.val b - (B.card+1) := congrArg Fin.val e
    have := right_pos f a
    have := right_pos f b
    exact Subtype.ext (pos_inj f.val (by omega))
  intro a b lt
  change pos f.val a - (B.card+1) < pos f.val b - (B.card+1)
  have := right_pos f a
  have := pos_lt f.val (show a.val < b.val from lt)
  omega

def place (l : Word ↥B) (r : Word ↥(rest y B)) (a : P) :=
  if ha : a ∈ B then pos l ⟨a,ha⟩
  else if e : a = y then B.card
  else B.card + 1 + pos r ⟨a,(rest_mem _).mpr ⟨ha,e⟩⟩

variable (h : Boundary y B) (l : Word ↥B) (r : Word ↥(rest y B))

theorem place_left (a : P) (ha : a ∈ B) : place l r a = pos l ⟨a,ha⟩ := by
  simp [place,ha]

include h in
theorem place_mid : place l r y = B.card := by simp [place,h.fresh]

theorem place_right (a : P) (ha : a ∈ rest y B) :
    place l r a = B.card + 1 + pos r ⟨a,ha⟩ := by
  obtain ⟨hn,ne⟩ := (rest_mem _).mp ha
  simp [place,hn,ne]

theorem place_before (a : P) : place l r a < B.card ↔ a ∈ B := by
  by_cases ha : a ∈ B
  · rw [place_left l r a ha]
    have lt := pos_bound l ⟨a,ha⟩
    rw [Fintype.card_coe] at lt
    exact iff_of_true lt ha
  simp only [place,dite_eq_right ha]
  split <;> simp [ha]; omega

include h in
theorem place_inj : Function.Injective (place l r) := by
  intro a b eq
  by_cases ha : a ∈ B
  · have hb := (place_before l r b).mp (eq.symm.trans_lt ((place_before l r a).mpr ha))
    rw [place_left l r a ha,place_left l r b hb] at eq
    exact congrArg Subtype.val (pos_inj l eq)
  have hb : b ∉ B := fun e => ha ((place_before l r a).mp
    (eq.trans_lt ((place_before l r b).mpr e)))
  by_cases ea : a = y
  · subst a
    rw [place_mid h] at eq
    by_contra hn
    rw [place_right l r b ((rest_mem b).mpr ⟨hb,Ne.symm hn⟩)] at eq
    omega
  rw [place_right l r a ((rest_mem a).mpr ⟨ha,ea⟩)] at eq
  by_cases eb : b = y
  · subst b
    rw [place_mid h] at eq
    omega
  rw [place_right l r b ((rest_mem b).mpr ⟨hb,eb⟩)] at eq
  exact congrArg Subtype.val (pos_inj r (Nat.add_left_cancel eq))

include h in
theorem place_mono : StrictMono (place l r) := by
  intro a b lt
  by_cases hb : b ∈ B
  · have ha := h.lower b hb a lt.le
    rw [place_left l r a ha,place_left l r b hb]
    exact pos_lt l lt
  by_cases ha : a ∈ B
  · exact ((place_before l r a).mpr ha).trans_le (le_of_not_gt
      (fun e => hb ((place_before l r b).mp e)))
  have eb : b ≠ y := by
    intro e
    subst b
    exact ha ((mem_insert.mp (h.next _ (mem_insert_self _ _) a lt.le)).resolve_left lt.ne)
  rw [place_right l r b ((rest_mem _).mpr ⟨hb,eb⟩)]
  by_cases ea : a = y
  · subst a
    rw [place_mid h]
    omega
  rw [place_right l r a ((rest_mem _).mpr ⟨ha,ea⟩)]
  exact Nat.add_lt_add_left (pos_lt r lt) _

def assemble (h : Boundary y B) (l : Word ↥B) (r : Word ↥(rest y B)) : Fiber y B := by
  have bound (a : P) : place l r a < Fintype.card P := by
    have sz := rest_size h
    by_cases ha : a ∈ B
    · have := (place_before l r a).mpr ha
      omega
    by_cases e : a = y
    · subst a
      rw [place_mid h]
      omega
    have mem := (rest_mem a).mpr ⟨ha,e⟩
    have lt := pos_bound r ⟨a,mem⟩
    rw [Fintype.card_coe] at lt
    rw [place_right l r a mem]
    omega
  refine ⟨⟨fun a => ⟨_,bound a⟩,fun _ _ eq => place_inj h l r (congrArg Fin.val eq),
    fun _ _ lt => place_mono h l r lt⟩,?_⟩
  ext a
  change a ∈ univ.filter (fun b => place l r b < place l r y) ↔ _
  rw [mem_filter,and_iff_right (mem_univ _)]
  rw [place_mid h,place_before]

include h in
theorem rebuild (f : Fiber y B) : assemble h (leftWord f) (rightWord h f) = f := by
  apply Subtype.ext
  apply Subtype.ext
  funext a
  apply Fin.ext
  change place (leftWord f) (rightWord h f) a = pos f.val a
  by_cases ha : a ∈ B
  · rw [place_left _ _ a ha]
    rfl
  by_cases e : a = y
  · subst a
    rw [place_mid h,middle_pos]
  have hm := (rest_mem _).mpr ⟨ha,e⟩
  rw [place_right _ _ a hm]
  exact Nat.add_sub_of_le (right_pos f ⟨a,hm⟩)

include h in
theorem split_left : leftWord (assemble h l r) = l := by
  apply Subtype.ext
  funext a
  apply Fin.ext
  exact place_left l r a a.property

include h in
theorem split_right : rightWord h (assemble h l r) = r := by
  apply Subtype.ext
  funext a
  apply Fin.ext
  change place l r a - (B.card+1) = pos r a
  rw [place_right l r a a.property]
  exact Nat.add_sub_cancel_left _ _

def splitEquiv (h : Boundary y B) : Fiber y B ≃ Word ↥B × Word ↥(rest y B) where
  toFun f := (leftWord f,rightWord h f)
  invFun pair := assemble h pair.1 pair.2
  left_inv := rebuild h
  right_inv := fun ⟨a,b⟩ => Prod.ext (split_left h a b) (split_right h a b)

include h in
theorem gap_split (x : ↥B) (z : ↥(rest y B)) (i j : ℕ) (f : Fiber y B) :
    gaps x.val y z.val i j f.val ↔
      pos (leftWord f) x + i = B.card ∧ rank (rightWord h f) z = j := by
  unfold gaps
  rw [rank_pos,rank_pos,rank_pos,middle_pos,rank_pos]
  change _ ↔ pos f.val x + i = B.card ∧ 1 + (pos f.val z - (B.card+1)) = j
  have := right_pos f z
  omega

def AtCut (x y z : P) (I : Finset P) (i j : ℕ) :=
  {f : Word P // cut y f = I ∧ gaps x y z i j f}

instance (x y z : P) (I : Finset P) (i j : ℕ) : Fintype (AtCut x y z I i j) := by
  unfold AtCut
  infer_instance

theorem cut_prefix (y : P) (I : Finset P) (ideal : CutIdeal y I) (f : Word P) :
    cut y f = I ↔ earlier f y = preds y ∪ I := by
  constructor
  · intro eq
    rw [← eq]
    ext a
    have sub : a ∈ preds y → a ∈ earlier f y :=
      fun h => mem_filter.mpr ⟨mem_univ _,f.property.2 (mem_filter.mp h).2⟩
    simp only [cut,mem_union,mem_sdiff]
    by_cases h : a ∈ preds y
    · simp [h,sub h]
    simp [h]
  intro eq
  unfold cut
  rw [eq]
  ext a
  rw [mem_sdiff,mem_union]
  exact ⟨fun h => h.1.resolve_left h.2, fun h => ⟨.inr h,
    fun hp => (ideal.1 _ h).1 (mem_filter.mp hp).2.le⟩⟩

abbrev LeftSlice (x : ↥B) (i : ℕ) := {l : Word ↥B // pos l x + i = B.card}
abbrev RightSlice (z : ↥(rest y B)) (j : ℕ) := {r : Word ↥(rest y B) // rank r z = j}

def cutEquiv {I : Finset P} (ideal : CutIdeal y I) (x : ↥(preds y ∪ I))
    (z : ↥(rest y (preds y ∪ I))) (i j : ℕ) :
    AtCut x.val y z.val I i j ≃ LeftSlice x i × RightSlice z j := by
  let H := preds y ∪ I
  let mid := middle_boundary y I ideal
  let pack := fun f : AtCut x.val y z.val I i j =>
    (⟨f.val,(cut_prefix y I ideal _).mp f.property.1⟩ : Fiber y H)
  have split (f : AtCut x.val y z.val I i j) :=
    (gap_split mid x z i j (pack f)).mp f.property.2
  let join := fun a : LeftSlice x i × RightSlice z j => assemble mid a.1.val a.2.val
  have good (a : LeftSlice x i × RightSlice z j) : gaps x.val y z.val i j (join a).val := by
    apply (gap_split mid x z i j (join a)).mpr
    unfold join
    rw [split_left,split_right]
    exact ⟨a.1.property,a.2.property⟩
  refine ⟨fun f => (⟨leftWord (pack f),(split f).1⟩,⟨rightWord mid (pack f),(split f).2⟩),
    fun a => ⟨(join a).val,(cut_prefix y I ideal _).mpr (join a).property,good a⟩,?_,?_⟩
  · intro f
    exact Subtype.ext (congrArg (fun u : Fiber y H => u.val) (rebuild mid (pack f)))
  intro a
  exact Prod.ext (Subtype.ext (split_left mid a.1.val a.2.val))
    (Subtype.ext (split_right mid a.1.val a.2.val))

theorem cut_count {I : Finset P} (ideal : CutIdeal y I) (x : ↥(preds y ∪ I))
    (z : ↥(rest y (preds y ∪ I))) (i j : ℕ) :
    Fintype.card (AtCut x.val y z.val I i j) =
      Fintype.card (LeftSlice x i) * Fintype.card (RightSlice z j) := by
  rw [Fintype.card_congr (cutEquiv ideal x z i j),Fintype.card_prod]

variable {K : Type} [Field K]

theorem cut_weight {I : Finset P} (ideal : CutIdeal y I) (x : ↥(preds y ∪ I))
    (z : ↥(rest y (preds y ∪ I))) (i j : ℕ) (w : ℤ → K) :
    (∑ f : Word P, if cut y f = I then weight x.val y z.val w i j f else 0) =
      (Fintype.card (LeftSlice x i) : K) * (Fintype.card (RightSlice z j) : K) *
        w (((preds y ∪ I).card : ℤ) - i) := by
  let A := univ.filter fun f : Word P => cut y f = I ∧ gaps x.val y z.val i j f
  have count : A.card = Fintype.card (AtCut x.val y z.val I i j) := by
    unfold AtCut
    exact (Fintype.card_subtype (fun f : Word P => cut y f = I ∧ gaps x.val y z.val i j f)).symm
  calc
    _ = ∑ f ∈ A, w (((preds y ∪ I).card : ℤ) - i) := by
      unfold A
      rw [sum_filter]
      refine sum_congr rfl fun f _ => ?_
      by_cases hc : cut y f = I
      · by_cases hg : gaps x.val y z.val i j f
        · have e := (cut_prefix y I ideal f).mp hc
          have h₁ := hg.1
          have h₂ : rank f y = 1 + (preds y ∪ I).card := by rw [rank,e]
          have eq : (rank f x.val : ℤ) - 1 = ((preds y ∪ I).card : ℤ) - i := by omega
          simp [weight,hc,hg,eq]
        simp [weight,hc,hg]
      simp [hc]
    _ = _ := by rw [sum_const,nsmul_eq_mul,count,cut_count ideal x z,Nat.cast_mul]


/-- u counts a prescribed reverse rank, with the last letter at rank one. -/
abbrev ReverseSlice (a : P) (t : ℕ) :=
  {f : Word P // pos f a + t = Fintype.card P}

def u (a : P) (t : ℕ) := Fintype.card (ReverseSlice a t)

def rightDual (z : ↥(rest y B)) (t : ℕ) :
    RightSlice z t ≃ ReverseSlice (OrderDual.toDual z) t := by
  have e (f : Word ↥(rest y B)) :
      rank f z = t ↔ pos (reverseWord f) (OrderDual.toDual z) + t =
        Fintype.card (↥(rest y B))ᵒᵈ := by
    have eq := rank_reverse f z
    rw [rank_pos] at eq
    change _ ↔ _ = Fintype.card ↥(rest y B)
    omega
  refine ⟨fun f => ⟨reverseWord f.val,(e _).mp f.property⟩,
    fun g => ⟨reverseWord g.val,(e _).mpr ?_⟩,?_,?_⟩
  · exact (congrArg (fun f => pos f (OrderDual.toDual z) + t) (reverse_twice g.val)).trans g.property
  · exact fun f => Subtype.ext (reverse_twice f.val)
  · exact fun g => Subtype.ext (reverse_twice g.val)

omit [Fintype P] in
theorem left_u (x : ↥B) (i : ℕ) : Fintype.card (LeftSlice x i) = u x i := by
  unfold u ReverseSlice LeftSlice
  simp only [Fintype.card_coe]

theorem factor_positive {x z : P} {i j : ℕ} (reg : Regular x y z i j)
    (I : Finset P) (ideal : CutIdeal y I)
    (hx : x ∈ preds y ∪ I) (hz : z ∈ rest y (preds y ∪ I))
    (r t : ℕ) (hr : 1 ≤ r) (hi : r ≤ i+1) (ht : 1 ≤ t) (hj : t ≤ j+1) :
    Fintype.card (AtCut x y z I r t) =
      u (⟨x,hx⟩ : ↥(preds y ∪ I)) r *
      u (OrderDual.toDual (⟨z,hz⟩ : ↥(rest y (preds y ∪ I)))) t ∧
    0 < Fintype.card (AtCut x y z I r t) := by
  constructor
  · have e := cut_count ideal ⟨x,hx⟩ ⟨z,hz⟩ r t
    rw [left_u,Fintype.card_congr (rightDual _ t)] at e
    exact e
  obtain ⟨f,hf,hg⟩ := realize_cut reg r t hr hi ht hj I ideal
  exact Fintype.card_pos_iff.mpr ⟨⟨f,hf,hg⟩⟩

theorem side_marks {x z : P} {i j : ℕ} (reg : Regular x y z i j)
    (I : Finset P) (ideal : CutIdeal y I) :
    x ∈ preds y ∪ I ∧ z ∈ rest y (preds y ∪ I) := by
  have xy := (reg.left y).mpr le_rfl
  have yz := (reg.right y).mpr le_rfl
  have mid := middle_boundary y I ideal
  exact ⟨mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _,xy⟩)),
    (rest_mem _).mpr ⟨fun h => mid.fresh (mid.lower z h y yz.le),yz.ne.symm⟩⟩

end
end SharpPoset
