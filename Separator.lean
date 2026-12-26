module

public import MaskOrder

@[expose] public section

/-! Section 4. Delete the middle mark and retain the two possible insertion slots. -/
namespace SharpPoset.Separator
open Finset
open scoped Classical
noncomputable section
variable {P : Type} [PartialOrder P] [Fintype P] {y : P} {x z : Without y} {i j d r : ℕ}

abbrev Projected (x z : Without y) (i j : ℕ) :=
  {g : Word (Without y) // pos g z = pos g x + i + j ∧
    (Legal g (pos g x + i) ∨ Legal g (pos g x + i + 1))}

abbrev Original (x z : Without y) (i j d r : ℕ) :=
  {f : Word P // rank f z.val = r ∧ gaps x.val y z.val (i+d) (j+1-d) f}

abbrev Allowed (x z : Without y) (i j d r : ℕ) :=
  {g : Projected x z i j // pos g.val z + 2 = r ∧ Legal g.val (pos g.val x + i + d)}

def dropMark (hi : 0 < i) (hj : 0 < j) (hd : d ≤ 1)
    (f : Original x z i j d r) : Allowed x z i j d r := by
  have h := f.property
  simp only [gaps,rank_pos] at h
  have ex : pos (eraseWord y f.val) x = pos f.val x := by
    rw [erase_pos,shrink,ite_eq_left (by omega)]
  have ez : pos (eraseWord y f.val) z = pos f.val z - 1 := by
    rw [erase_pos,shrink,ite_eq_right (by omega)]
  have ok := erase_legal y f.val
  rw [show pos f.val y = pos (eraseWord y f.val) x + i + d by omega] at ok
  refine ⟨⟨eraseWord y f.val, by omega, ?_⟩, ?_, ok⟩
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with h0|h1
    · left; simpa [h0] using ok
    · right; simpa [h1] using ok
  · change pos (eraseWord y f.val) z + 2 = r
    omega

def restore (hi : 0 < i) (hj : 0 < j) (hd : d ≤ 1)
    (a : Allowed x z i j d r) : Original x z i j d r := by
  refine ⟨putWord _ _ a.property.2, ?_⟩
  have := a.property.1
  have := a.val.property.1
  simp only [gaps,rank_pos,put_self,put_other _ x,put_other _ z,bump]
  split_ifs <;> omega

private theorem samePut {g : Word (Without y)} {s t : ℕ}
    (a : Legal g s) (b : Legal g t) (e : s = t) :
    putWord g s a = putWord g t b := by subst t; rfl

def deletion (x z : Without y) (r : ℕ) (hi : 0 < i) (hj : 0 < j) (hd : d ≤ 1) :
    Original x z i j d r ≃ Allowed x z i j d r where
  toFun := dropMark hi hj hd
  invFun := restore hi hj hd
  left_inv f := by
    apply Subtype.ext
    refine Eq.trans (samePut (dropMark hi hj hd f).property.2 (erase_legal y f.val) ?_)
      (put_erase y f.val)
    change pos (eraseWord y f.val) x + i + d = pos f.val y
    have h := f.property
    simp only [gaps,rank_pos] at h
    rw [erase_pos,shrink,ite_eq_left (by omega)]
    omega
  right_inv a := by
    apply Subtype.ext
    apply Subtype.ext
    exact erase_put a.property.2

variable (hj : 0 < j) (g : Projected x z i j)
include hj in
theorem existsLetter : ∃ a, pos g.val a = pos g.val x + i := by
  apply at_pos
  have := pos_bound g.val z
  have := g.property.1
  omega

def letter (h : 0 < j) (a : Projected x z i j) := (existsLetter h a).choose

include hj in
theorem letter_pos : pos g.val (letter hj g) = pos g.val x + i :=
  (existsLetter hj g).choose_spec

theorem lower (a : Without y) (ha : a.val < y) : pos g.val a ≤ pos g.val x + i := by
  rcases g.property.2 with h|h <;> have := h.before a ha <;> omega

theorem upper (a : Without y) (ha : y < a.val) : pos g.val x + i ≤ pos g.val a := by
  rcases g.property.2 with h|h <;> have := h.after a ha <;> omega

theorem early : Legal g.val (pos g.val x + i) ↔ ¬ (letter hj g).val < y := by
  have e := letter_pos hj g
  constructor
  · intro ok h
    have := ok.before _ h
    omega
  intro h
  refine ⟨by have := pos_bound g.val (letter hj g); omega, ?_, upper g⟩
  intro a ha
  apply lt_of_le_of_ne (lower g a ha)
  intro he
  exact h ((pos_inj g.val (he.trans e.symm) : a = letter hj g) ▸ ha)

theorem late : Legal g.val (pos g.val x + i + 1) ↔ ¬ y < (letter hj g).val := by
  have e := letter_pos hj g
  constructor
  · intro ok h
    have := ok.after _ h
    omega
  intro h
  refine ⟨by have := pos_bound g.val (letter hj g); omega,
    fun a ha => Nat.lt_succ_of_le (lower g a ha), ?_⟩
  intro a ha
  apply Nat.succ_le_of_lt
  apply lt_of_le_of_ne (upper g a ha)
  intro he
  exact h ((pos_inj g.val (he.symm.trans e.symm) : a = letter hj g) ▸ ha)

def beforeSlot (a : Projected x z i j) :=
  (initialSet a.val (pos a.val x + i)).image Subtype.val

theorem nested (b : Projected x z i j) (h : beforeSlot g ⊆ beforeSlot b)
    (u : insert (letter hj g).val (beforeSlot g) ⊆ insert (letter hj b).val (beforeSlot b)) :
    SlotStep (· < y) (y < ·) (letter hj g).val (letter hj b).val := by
  apply slot_of_nesting _ _ _ _ _ _ h u
  · intro hb
    obtain ⟨a,ha,e⟩ := mem_image.mp hb
    have eq : a = letter hj b := Subtype.ext e
    subst a
    exact (mem_filter.mp ha).2.ne (letter_pos hj b)
  · intro c hc
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hc
    exact fun lt => (mem_filter.mp ha).2.not_ge (upper b a lt)
  intro c hc
  let a : Without y := ⟨c,hc.ne⟩
  rcases (lower g a hc).lt_or_eq with lt|eq
  · exact mem_insert_of_mem (mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,lt⟩,rfl⟩)
  exact mem_insert.mpr (.inl (congrArg Subtype.val (pos_inj g.val
    (eq.trans (letter_pos hj g).symm))))

variable (K : Type) [Field K]

theorem slice_card (x z : Without y) (r : ℕ) (hi : 0 < i) (hj : 0 < j) (hd : d ≤ 1) :
    slice z.val (countAt (K := K) x.val y z.val (i+d) (j+1-d) (fun _ => True)) r =
      (Fintype.card (Allowed x z i j d r) : K) := by
  rw [← Fintype.card_congr (deletion x z r hi hj hd)]
  unfold Original
  rw [Fintype.card_subtype]
  simp [slice,countAt,← sum_filter,filter_filter]

open HallStep
variable [LinearOrder K] [IsStrictOrderedRing K]

def fibre (x z : Without y) (i j r : ℕ) :=
  univ.filter fun a : Projected x z i j => pos a.val z + 2 = r

def uniform (h : 0 < ((fibre x z i j r).card : K)) : Law (Projected x z i j) K where
  mass a := if a ∈ fibre x z i j r then ((fibre x z i j r).card : K)⁻¹ else 0
  nonneg _ := by split <;> positivity
  total := by simp [ mul_inv_cancel₀ h.ne']

theorem allowed_mean (h : 0 < ((fibre x z i j r).card : K))
    (blocked : P → Prop)
    (test : ∀ a : Projected x z i j, Legal a.val (pos a.val x + i + d) ↔
      ¬ blocked (letter hj a).val) :
    (Fintype.card (Allowed x z i j d r) : K) =
      (fibre x z i j r).card * (uniform K h).mean
        (canPlace blocked (fun a => (letter hj a).val)) := by
  unfold Allowed
  rw [Fintype.card_subtype,← sum_boole,Law.mean,mul_sum]
  apply sum_congr rfl
  intro a _
  have hm : a ∈ fibre x z i j r ↔ pos a.val z + 2 = r := by simp [fibre]
  by_cases ha : a ∈ fibre x z i j r <;> by_cases hb : blocked (letter hj a).val <;>
    simp [uniform,canPlace,← hm,ha,test a,hb,mul_inv_cancel₀ h.ne']


def Shift (x z : Without y) (i : ℕ) (hj : 0 < j) : Prop :=
  ∀ r (hr : 0 < ((fibre x z i j r).card : K))
      (hs : 0 < ((fibre x z i j (r+1)).card : K)),
      Nonempty (Diagonal.Edge (uniform K hr).mass (uniform K hs).mass
        (fun a b => beforeSlot a ⊆ beforeSlot b ∧
          insert (letter hj a).val (beforeSlot a) ⊆ insert (letter hj b).val (beforeSlot b)))

theorem anchor (x z : Without y) (hi : 0 < i) (hj : 0 < j)
    (interval : ∀ r s t, 0 < (fibre x z i j r).card → 0 < (fibre x z i j s).card →
      r ≤ t → t ≤ s → 0 < (fibre x z i j t).card)
    (step : Shift K x z i hj) :
    Anchor z.val (countAt (K := K) x.val y z.val (i+1) j (fun _ => True))
      (countAt x.val y z.val i (j+1) (fun _ => True)) := by
  refine anchor_of_slots _ _ _ (fun r => ((fibre x z i j r).card : K))
    (· < y) (y < ·) (fun a => (letter hj a).val) (fun _ => uniform K)
    (fun _ => by positivity) ?_ ?_ ?_ ?_
  · intro r s t hr hs lo up
    exact_mod_cast interval r s t (by exact_mod_cast hr) (by exact_mod_cast hs) lo up
  · intro r h
    have empty : fibre x z i j r = ∅ := card_eq_zero.mp (by exact_mod_cast h)
    have zero (d : ℕ) : (Fintype.card (Allowed x z i j d r) : K) = 0 := by
      unfold Allowed
      rw [Fintype.card_subtype,← filter_filter]
      change (((fibre x z i j r).filter _).card : K) = 0
      simp [empty]
    exact ⟨(slice_card K x z r hi hj (d := 1) le_rfl).trans (zero 1),
      (slice_card K x z r hi hj (d := 0) (by decide)).trans (zero 0)⟩
  · intro r hr
    exact ⟨(slice_card K x z r hi hj (d := 1) le_rfl).trans
      (allowed_mean hj K hr (y < ·) (late hj)),
      (slice_card K x z r hi hj (d := 0) (by decide)).trans
      (allowed_mean hj K hr (· < y) (early hj))⟩
  intro r hr hs
  obtain ⟨e⟩ := step r hr hs
  exact ⟨⟨e.mass,e.nn,e.row,e.col,fun a b h =>
    nested hj a b (e.legal a b h).1 (e.legal a b h).2⟩⟩

theorem witness (hi : 0 < i) (hj : 0 < j) (hr : 0 < (fibre x z i j r).card) :
    ∃ f : Word P, rank f y + j ≤ r ∧ r ≤ rank f y + j + 1 := by
  obtain ⟨a,ha⟩ := card_pos.mp hr
  have e := (mem_filter.mp ha).2
  rcases a.property.2 with ok|ok
  · let f := restore hi hj (d := 0) (by decide) (x := x) (z := z) (r := r) ⟨a,e,ok⟩
    have h := f.property
    unfold gaps at h
    exact ⟨f.val,by omega⟩
  let f := restore hi hj (d := 1) le_rfl (x := x) (z := z) (r := r) ⟨a,e,ok⟩
  have h := f.property
  unfold gaps at h
  exact ⟨f.val,by omega⟩

theorem support_interval (reg : Regular x.val y z.val i j) (hi : 0 < i) (hj : 0 < j)
    (r s t : ℕ) (hr : 0 < (fibre x z i j r).card) (hs : 0 < (fibre x z i j s).card)
    (lo : r ≤ t) (up : t ≤ s) : 0 < (fibre x z i j t).card := by
  rcases lo.eq_or_lt with rfl|lt
  · exact hr
  obtain ⟨a,ha⟩ := witness hi hj hr
  obtain ⟨b,hb⟩ := witness hi hj hs
  unfold rank at ha hb
  have sub (f : Word P) : preds y ⊆ earlier f y :=
    fun _ h => mem_filter.mpr ⟨mem_univ _,f.property.2 (mem_filter.mp h).2⟩
  have low : Lower (preds y) := fun _ h _ le =>
    mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt le (mem_filter.mp h).2⟩
  have n := card_le_card (sub a)
  have bd := Single.word_boundary y b
  obtain ⟨B,hB,pre,inc,sz⟩ := grow low bd.lower (sub b) (t-j-2) (by omega) (by omega)
  have no : ∀ c ∈ B, ¬ y ≤ c := fun c hc le => bd.fresh (bd.lower c (inc hc) y le)
  have mid : Boundary y B := ⟨hB,lower_insert hB _ (fun _ h =>
    pre (mem_filter.mpr ⟨mem_univ _,h⟩)),fun h => no y h le_rfl⟩
  obtain ⟨A,ax,ab,nA⟩ := left_boundary reg B mid pre i hi (by omega)
  obtain ⟨C,cz,bc,nC⟩ := right_boundary reg B mid no (j+1) (by omega) le_rfl
  obtain ⟨f,hx,hy,hz⟩ := three_boundaries x.val y z.val A B C ax mid cz ab bc
  have orig : rank f z.val = t ∧ gaps x.val y z.val (i+0) (j+1-0) f := by
    unfold gaps rank
    rw [hx,hy,hz]
    omega
  let g := dropMark hi hj (d := 0) (by decide) (x := x) (z := z) (r := t) ⟨f,orig⟩
  exact card_pos.mpr ⟨g.val,mem_filter.mpr ⟨mem_univ _,g.property.1⟩⟩

theorem exterior (hi : 0 < i) (hj : 0 < j)
    (move : ∀ (Q : Type) [PartialOrder Q] [Fintype Q] (b : Q) (a e : Without b),
      Regular a.val b e.val i j → Shift K a e i hj) : Tilt.ExteriorInput K i j := by
  intro Q _ _ a b e reg
  let x : Without b := ⟨a,((reg.left b).mpr le_rfl).ne⟩
  let z : Without b := ⟨e,((reg.right b).mpr le_rfl).ne.symm⟩
  exact anchor K x z hi hj (support_interval reg hi hj) (move Q b x z reg)

end
end SharpPoset.Separator
