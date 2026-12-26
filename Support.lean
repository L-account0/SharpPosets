module

public import Membership

@[expose] public section

/-! Realize three prescribed initial segments by sorting a monotone score.
The score counts passed boundaries, then strict predecessors, then uses a
fixed enumeration to break ties. -/
namespace SharpPoset
open Finset
open scoped Classical
noncomputable section
variable {P : Type} [PartialOrder P] [Fintype P]

def Lower (I : Finset P) := ∀ a ∈ I, ∀ b, b ≤ a → b ∈ I

omit [Fintype P] in
theorem lower_insert {I : Finset P} (h : Lower I) (x : P)
    (pre : ∀ b, b < x → b ∈ I) : Lower (insert x I) := by
  intro a ha b le
  rcases mem_insert.mp ha with rfl | h'
  · rcases le.eq_or_lt with rfl | lt
    · exact mem_insert_self _ _
    exact mem_insert_of_mem (pre b lt)
  exact mem_insert_of_mem (h a h' b le)

theorem pred_increase {a b : P} (lt : a < b) : (preds a).card < (preds b).card := by
  apply card_lt_card
  refine ⟨fun c hc => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2.trans lt⟩, ?_⟩
  intro rev
  exact lt_irrefl a (mem_filter.mp (rev (mem_filter.mpr ⟨mem_univ a,lt⟩))).2

theorem grow {A B : Finset P} (ha : Lower A) (hb : Lower B) (sub : A ⊆ B)
    (n : ℕ) (lo : A.card ≤ n) (hi : n ≤ B.card) :
    ∃ U, Lower U ∧ A ⊆ U ∧ U ⊆ B ∧ U.card = n := by
  induction n, lo using Nat.le_induction with
  | base => exact ⟨A,ha,Subset.rfl,sub,rfl⟩
  | succ n _ ih =>
    obtain ⟨U,hu,au,ub,sz⟩ := ih (by omega)
    have ne : (B \ U).Nonempty := by
      obtain ⟨x,hx,hn⟩ := exists_of_ssubset
        (show U ⊂ B from ⟨ub,fun h => by have := card_le_card h; omega⟩)
      exact ⟨x,mem_sdiff.mpr ⟨hx,hn⟩⟩
    obtain ⟨x,hx,minimal⟩ := exists_min_image (B \ U) (fun v => (preds v).card) ne
    obtain ⟨xb,xu⟩ := mem_sdiff.mp hx
    refine ⟨insert x U,lower_insert hu x ?_,Subset.trans au (subset_insert _ _),
      insert_subset xb ub, by rw [card_insert_of_notMem xu,sz]⟩
    intro b lt
    by_contra hn
    exact (pred_increase lt).not_ge (minimal b (mem_sdiff.mpr ⟨hb x xb b lt.le,hn⟩))

def key (f : P → ℕ) (a : P) :=
  (Fintype.equivFin P a).val + Fintype.card P * f a

omit [PartialOrder P] in
theorem key_inj (f : P → ℕ) : Function.Injective (key f) := by
  intro a b h
  have e := congrArg (fun n => n % Fintype.card P) h
  simp only [key,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (Fin.isLt _)] at e
  exact (Fintype.equivFin P).injective (Fin.ext e)

omit [PartialOrder P] in
theorem key_lt (f : P → ℕ) {a b : P} (h : f a < f b) : key f a < key f b := by
  have := Nat.mul_le_mul_left (Fintype.card P) h
  have ha := (Fintype.equivFin P a).isLt
  change Fintype.card P * (f a + 1) ≤ _ at this
  rw [Nat.mul_succ] at this
  unfold key
  omega

def prior (f : P → ℕ) (a : P) := univ.filter fun b => key f b < key f a

omit [PartialOrder P] in
theorem prior_lt (f : P → ℕ) {a b : P} (lt : key f a < key f b) :
    (prior f a).card < (prior f b).card := by
  apply card_lt_card
  refine ⟨fun c hc => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2.trans lt⟩, ?_⟩
  intro rev
  exact lt_irrefl _ (mem_filter.mp (rev (mem_filter.mpr ⟨mem_univ a,lt⟩))).2

def sortedWord (f : P → ℕ) (hf : StrictMono f) : Word P := by
  have bound (a : P) : (prior f a).card < Fintype.card P := by
    rw [← card_univ]
    apply card_lt_card
    refine ⟨subset_univ _,fun h => ?_⟩
    exact lt_irrefl _ (mem_filter.mp (h (mem_univ a))).2
  refine ⟨fun a => ⟨_,bound a⟩, ?_,fun _ _ h => prior_lt f (key_lt f (hf h))⟩
  intro a b e
  have he : (prior f a).card = (prior f b).card := congrArg Fin.val e
  apply key_inj f
  exact le_antisymm (le_of_not_gt fun h => (prior_lt f h).ne he.symm)
    (le_of_not_gt fun h => (prior_lt f h).ne he)

structure Boundary (x : P) (A : Finset P) : Prop where
  lower : Lower A
  next : Lower (insert x A)
  fresh : x ∉ A

def side (x : P) (A : Finset P) (a : P) := if a ∈ A then 0 else if a = x then 1 else 2

omit [Fintype P] in
theorem side_mono {x : P} {A : Finset P} (h : Boundary x A) :
    Monotone (side x A) := by
  intro a b le
  by_cases hb : b ∈ A
  · simp [side,hb,h.lower b hb a le]
  by_cases e : b = x
  · subst b
    rcases mem_insert.mp (h.next x (mem_insert_self _ _) a le) with rfl | ha
    · exact le_rfl
    simp [side,ha,hb]
  simp only [side,hb,e,ite_false]
  split_ifs <;> omega

def score (f : P → ℕ) (a : P) :=
  (preds a).card + (Fintype.card P + 1) * f a

theorem score_strict {f : P → ℕ} (hf : Monotone f) : StrictMono (score f) := by
  intro a b h
  exact Nat.add_lt_add_of_lt_of_le (pred_increase h) (Nat.mul_le_mul_left _ (hf h.le))

theorem score_lt {f : P → ℕ} {a b : P} (h : f a < f b) : score f a < score f b := by
  have ha := card_le_card (subset_univ (preds a))
  rw [card_univ] at ha
  have le := Nat.mul_le_mul_left (Fintype.card P + 1) h
  change (Fintype.card P + 1) * (f a + 1) ≤ _ at le
  rw [Nat.mul_succ] at le
  unfold score
  omega

theorem exact_boundary (x : P) (A : Finset P) (f : P → ℕ) (hf : Monotone f)
    (n : ℕ) (atx : f x = n) (before : ∀ a ∈ A, f a < n)
    (after : ∀ a, a ∉ A → a ≠ x → n < f a) :
    earlier (sortedWord _ (score_strict hf)) x = A := by
  ext a
  rw [earlier,mem_filter, and_iff_right (mem_univ _)]
  change (prior (score f) a).card < (prior (score f) x).card ↔ _
  constructor
  · intro lt
    by_contra hn
    by_cases e : a = x
    · subst a; exact lt_irrefl _ lt
    exact lt.asymm (prior_lt _ (key_lt _ (score_lt (atx.trans_lt (after a hn e)))))
  · intro ha
    exact prior_lt _ (key_lt _ (score_lt ((before a ha).trans_eq atx.symm)))

theorem three_boundaries (x y z : P) (A B C : Finset P)
    (ax : Boundary x A) (by' : Boundary y B) (cz : Boundary z C)
    (ab : insert x A ⊆ B) (bc : insert y B ⊆ C) :
    ∃ f : Word P, earlier f x = A ∧ earlier f y = B ∧ earlier f z = C := by
  let l := fun a => side x A a + side y B a + side z C a
  have mono : Monotone l := fun _ _ h =>
    Nat.add_le_add (Nat.add_le_add (side_mono ax h) (side_mono by' h)) (side_mono cz h)
  have xb := ab (mem_insert_self _ _)
  have yc := bc (mem_insert_self _ _)
  have sub (a : P) (h : a ∈ A) := ab (mem_insert_of_mem h)
  have sub' (a : P) (h : a ∈ B) := bc (mem_insert_of_mem h)
  have left (a : P) (h : a ∉ B) : side x A a = 2 := by
    have hn : a ∉ insert x A := fun ha => h (ab ha)
    simp only [mem_insert,not_or] at hn
    simp [side,hn]
  have right (a : P) (h : a ∉ C) : side y B a = 2 := by
    have hn : a ∉ insert y B := fun ha => h (bc ha)
    simp only [mem_insert,not_or] at hn
    simp [side,hn]
  have bound (a : P) : side x A a ≤ 2 := by unfold side; split_ifs <;> omega
  refine ⟨sortedWord _ (score_strict mono), exact_boundary x A l mono 1 ?_ ?_ ?_,
    exact_boundary y B l mono 3 ?_ ?_ ?_, exact_boundary z C l mono 5 ?_ ?_ ?_⟩
  · simp [l,side,ax.fresh,xb,sub' x xb]
  · intro a ha
    simp [l,side,ha,sub a ha,sub' a (sub a ha)]
  · intro a ha ne
    have hx : side x A a = 2 := by simp [side,ha,ne]
    unfold l
    omega
  · unfold l
    rw [left y by'.fresh]
    simp [side,by'.fresh,yc]
  · intro a ha
    have e : side y B a = 0 := by simp [side,ha]
    have d : side z C a = 0 := by simp [side,sub' a ha]
    unfold l
    have := bound a
    omega
  · intro a ha ne
    have e : side y B a = 2 := by simp [side,ha,ne]
    unfold l
    rw [left a ha,e]
    omega
  · unfold l
    rw [left z (fun h => cz.fresh (sub' z h)),right z cz.fresh]
    simp [side,cz.fresh]
  · intro a ha
    have e : side z C a = 0 := by simp [side,ha]
    have d : side y B a ≤ 2 := by unfold side; split_ifs <;> omega
    have := bound a
    unfold l
    omega
  · intro a ha ne
    unfold l
    rw [left a (fun h => ha (sub' a h)),right a ha]
    simp [side,ha,ne]

def belowRoom (x y : P) := univ.filter fun a => a < y ∧ Free x a
def aboveRoom (y z : P) := univ.filter fun a => y < a ∧ Free z a

structure Regular (x y z : P) (i j : ℕ) : Prop where
  left : ∀ a, x < a ↔ y ≤ a
  right : ∀ a, a < z ↔ a ≤ y
  roomL : i ≤ (belowRoom x y).card
  roomR : j ≤ (aboveRoom y z).card

theorem middle_boundary (y : P) (I : Finset P) (ideal : CutIdeal y I) :
    Boundary y (preds y ∪ I) := by
  have low : Lower (preds y ∪ I) := by
    intro a ha b le
    rcases mem_union.mp ha with h | h
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _, le.trans_lt (mem_filter.mp h).2⟩))
    have ne : ¬ y ≤ b := fun l => (ideal.1 a h).2 (l.trans le)
    by_cases l : b ≤ y
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _,
        lt_of_le_of_ne l (fun e => ne e.ge)⟩))
    exact mem_union.mpr (.inr (ideal.2 a h b ⟨l,ne⟩ le))
  refine ⟨low,lower_insert low _ (fun b h =>
    mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _,h⟩))),?_⟩
  intro hy
  rcases mem_union.mp hy with h | h
  · exact lt_irrefl _ (mem_filter.mp h).2
  exact (ideal.1 _ h).1 le_rfl

theorem left_boundary {x y z : P} {i j : ℕ} (reg : Regular x y z i j)
    (B : Finset P) (by' : Boundary y B) (sub : preds y ⊆ B)
    (r : ℕ) (hr : 1 ≤ r) (hi : r ≤ i+1) :
    ∃ A, Boundary x A ∧ insert x A ⊆ B ∧ A.card + r = B.card := by
  have xy := (reg.left y).mpr le_rfl
  have xb : x ∈ B := sub (mem_filter.mpr ⟨mem_univ _,xy⟩)
  have low : Lower (B.erase x) := by
    intro a ha b le
    obtain ⟨ne,mem⟩ := mem_erase.mp ha
    refine mem_erase.mpr ⟨?_,by'.lower a mem b le⟩
    intro e
    subst b
    exact by'.fresh (by'.lower a mem _ ((reg.left a).mp (lt_of_le_of_ne le ne.symm)))
  have pre : Lower (preds x) := fun _ ha _ le =>
    mem_filter.mpr ⟨mem_univ _, le.trans_lt (mem_filter.mp ha).2⟩
  have incl : preds x ⊆ B.erase x := by
    intro a ha
    have h := (mem_filter.mp ha).2
    exact mem_erase.mpr ⟨h.ne,by'.lower x xb a h.le⟩
  have room : belowRoom x y ⊆ B.erase x \ preds x := by
    intro a ha
    obtain ⟨lt,h,_⟩ := (mem_filter.mp ha).2
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun e => h e.le,
      sub (mem_filter.mpr ⟨mem_univ _,lt⟩)⟩,fun l => h (mem_filter.mp l).2.le⟩
  have count := reg.roomL.trans (card_le_card room)
  have add := card_sdiff_add_card_eq_card incl
  have sz := card_erase_of_mem xb
  have pos := card_pos.mpr (show B.Nonempty from ⟨_,xb⟩)
  obtain ⟨A,lo,pa,ab,n⟩ := grow pre low incl (B.card-r) (by omega) (by omega)
  exact ⟨A,⟨lo,lower_insert lo _ (fun b h => pa (mem_filter.mpr ⟨mem_univ _,h⟩)),
    fun h => (mem_erase.mp (ab h)).1 rfl⟩,insert_subset xb (Subset.trans ab (erase_subset _ _)),
    by omega⟩

theorem right_boundary {x y z : P} {i j : ℕ} (reg : Regular x y z i j)
    (B : Finset P) (by' : Boundary y B) (no : ∀ a ∈ B, ¬ y ≤ a)
    (t : ℕ) (ht : 1 ≤ t) (hj : t ≤ j+1) :
    ∃ C, Boundary z C ∧ insert y B ⊆ C ∧ B.card + t = C.card := by
  let D := univ.filter fun a => ¬ z ≤ a
  have yz := (reg.right y).mpr le_rfl
  have low : Lower D := fun _ ha _ le =>
    mem_filter.mpr ⟨mem_univ _,fun h => (mem_filter.mp ha).2 (h.trans le)⟩
  have incl : insert y B ⊆ D := by
    intro a ha
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_insert.mp ha with rfl | h
    · exact yz.not_ge
    exact fun le => no a h (yz.le.trans le)
  have room : aboveRoom y z ⊆ D \ insert y B := by
    intro a ha
    obtain ⟨lt,_,hn⟩ := (mem_filter.mp ha).2
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hn⟩,fun h =>
      (mem_insert.mp h).elim lt.ne.symm (fun hb => no _ hb lt.le)⟩
  have count := reg.roomR.trans (card_le_card room)
  have add := card_sdiff_add_card_eq_card incl
  have sz := card_insert_of_notMem by'.fresh
  obtain ⟨C,lo,bc,cd,n⟩ := grow by'.next low incl (B.card+t) (by omega) (by omega)
  refine ⟨C,⟨lo,lower_insert lo _ ?_,fun h => (mem_filter.mp (cd h)).2 le_rfl⟩,bc,n.symm⟩
  intro b h
  exact bc (by'.next y (mem_insert_self _ _) b ((reg.right b).mp h))

/-- Section 4, the positivity assertion in the cut equation. -/
theorem realize_cut {x y z : P} {i j : ℕ} (reg : Regular x y z i j)
    (r t : ℕ) (hr : 1 ≤ r) (hi : r ≤ i+1) (ht : 1 ≤ t) (hj : t ≤ j+1)
    (I : Finset P) (ideal : CutIdeal y I) :
    ∃ f : Word P, cut y f = I ∧ gaps x y z r t f := by
  let B := preds y ∪ I
  have mid : Boundary y B := middle_boundary y I ideal
  have no (a : P) (ha : a ∈ B) : ¬ y ≤ a :=
    fun le => mid.fresh (mid.lower a ha y le)
  obtain ⟨A,ax,ab,n⟩ := left_boundary reg B mid subset_union_left r hr hi
  obtain ⟨C,cz,bc,m⟩ := right_boundary reg B mid no t ht hj
  obtain ⟨f,hx,hy,hz⟩ := three_boundaries x y z A B C ax mid cz ab bc
  refine ⟨f,?_,?_⟩
  · unfold cut
    rw [hy]
    ext a
    constructor
    · intro ha
      obtain ⟨h,hn⟩ := mem_sdiff.mp ha
      exact (mem_union.mp h).resolve_left hn
    intro h
    exact mem_sdiff.mpr ⟨mem_union.mpr (.inr h),
      fun ha => (ideal.1 _ h).1 (mem_filter.mp ha).2.le⟩
  · unfold gaps rank
    rw [hx,hy,hz]
    omega

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem weight_positive {x y z : P} {i j : ℕ} (reg : Regular x y z i j)
    (w : ℤ → K) (hw : ∀ a, 0 < w a)
    (r t : ℕ) (hr : 1 ≤ r) (hi : r ≤ i+1) (ht : 1 ≤ t) (hj : t ≤ j+1) :
    0 < table x y z w r t := by
  have empty : CutIdeal y ∅ := by simp [CutIdeal]
  obtain ⟨f,_,hf⟩ := realize_cut reg r t hr hi ht hj ∅ empty
  apply sum_pos' _ ⟨f,mem_univ _,by simp [weight,hf,hw]⟩
  intro a _
  unfold weight
  split
  · exact (hw _).le
  exact le_rfl

theorem full_support {x y z : P} {i j : ℕ} (reg : Regular x y z i j)
    (w : ℤ → K) (hw : ∀ a, 0 < w a)
    (r t : ℕ) (hr : 1 ≤ r) (hi : r ≤ i+1) (ht : 1 ≤ t) (hj : t ≤ j+1)
    (pos : 0 < table x y z w r t) (I : Finset P) (ideal : CutIdeal y I) :
    occurs y (wordLaw x y z w (fun a => (hw a).le) r t pos) I := by
  obtain ⟨f,eq,hf⟩ := realize_cut reg r t hr hi ht hj I ideal
  refine ⟨f,div_pos ?_ pos,eq⟩
  simp [weight,hf,hw]

open HallStep

theorem regular_membership {x y z : P} {i j : ℕ} (reg : Regular x y z i j)
    (w : ℤ → K) (hw : ∀ a, 0 < w a) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hp : 0 < table x y z w (i+1) j) (hq : 0 < table x y z w i (j+1))
    (restore : ∀ p q, CutReach y
      (wordLaw x y z w (fun a => (hw a).le) (i+1) j hp)
      (wordLaw x y z w (fun a => (hw a).le) i (j+1) hq) p q →
      ∀ c, Varies y p c → Isolated y p c →
      ∃ (D : Type) (_ : Fintype D), Nonempty (Restoration y c p q D))
    (c : P) :
    (wordLaw x y z w (fun a => (hw a).le) i (j+1) hq).mean (letter y c) ≤
    (wordLaw x y z w (fun a => (hw a).le) (i+1) j hp).mean (letter y c) := by
  refine positive_membership y _ _ ?_ restore c
  intro I ideal
  exact ⟨full_support reg w hw _ _ (by omega) le_rfl hj (by omega) hp I ideal,
    full_support reg w hw _ _ hi (by omega) (by omega) le_rfl hq I ideal⟩

end
end SharpPoset
