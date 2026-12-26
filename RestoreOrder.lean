module

public import Neighbour

@[expose] public section

/-! Section 4. Compare the two restoration multipliers at nested cuts. -/
namespace SharpPoset.Restore
open Finset
open scoped Classical
noncomputable section
variable {P Q K : Type} [PartialOrder P] [PartialOrder Q]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {A B : Finset P} {x c d : P} {r : ℕ}

def copies (A : Finset P) (x : P) (r : ℕ) :=
  if h : x ∈ A then u (⟨x,h⟩ : ↥A) r else 0

structure Label (f : Q → P) (A : Finset P) : Prop where
  inj : Function.Injective f
  ord : ∀ v w, f v < f w ↔ v < w
  range : ∀ z, z ∈ A ↔ ∃ v, f v = z

namespace Label
variable {f : Q → P} (h : Label f A)
include h

theorem remove (v : Q) : Label (fun z : Without v => f z.val) (A.erase (f v)) := by
  refine ⟨fun _ _ e => Subtype.ext (h.inj e),fun _ _ => h.ord _ _,?_⟩
  intro z
  rw [mem_erase,h.range]
  constructor
  · rintro ⟨ne,w,rfl⟩
    exact ⟨⟨w,fun e => ne (congrArg f e)⟩,rfl⟩
  · rintro ⟨w,rfl⟩
    exact ⟨fun e => w.property (h.inj e),w.val,rfl⟩

theorem count [Fintype Q] (v : Q) (r : ℕ) : copies A (f v) r = u v r := by
  have mem (z : Q) := (h.range (f z)).mpr ⟨z,rfl⟩
  let g := fun z : Q => (⟨f z,mem z⟩ : ↥A)
  have bij : Function.Bijective g := by
    refine ⟨fun _ _ e => h.inj (congrArg Subtype.val e),?_⟩
    intro z
    obtain ⟨a,ha⟩ := (h.range _).mp z.property
    exact ⟨a,Subtype.ext ha⟩
  rw [copies,dite_eq_left (mem v)]
  exact u_relabel (Equiv.ofBijective g bij) h.ord v r
end Label

theorem labels (A : Finset P) : Label (Subtype.val : ↥A → P) A :=
  ⟨Subtype.val_injective,fun _ _ => Iff.rfl,fun z =>
    ⟨fun hz => ⟨⟨z,hz⟩,rfl⟩,by rintro ⟨v,rfl⟩; exact v.property⟩⟩

def ratio (K : Type) [Field K] (A : Finset P) (x c : P) (r : ℕ) :=
  (copies (insert c A) x r : K) / copies A x r

def TopAt (c : P) (A : Finset P) := ∀ a ∈ A, ¬ c < a

theorem top (h : TopAt c A) (hc : c ∈ A) : MaximalLetter (⟨c,hc⟩ : ↥A) :=
  fun a => h _ a.property

attribute [-instance] Subtype.instDecidableEq in
theorem same (hx : x ∈ A) (hc : c ∉ A) (h : TopAt c (insert c A))
    (l : 0 < copies A x r) (u' : 0 < copies A x (r+1)) :
    ratio K A x c r ≤ ratio K A x c (r+1) := by
  let C := insert c A
  let z : ↥C := ⟨c,mem_insert_self _ _⟩
  have xc : x ≠ c := fun e => hc (e ▸ hx)
  let a : Without z := ⟨⟨x,mem_insert_of_mem hx⟩,fun e =>
    xc (congrArg Subtype.val e)⟩
  have old (i : ℕ) : copies A x i = u a i := by
    have eq := ((labels C).remove z).count a i
    change copies ((insert c A).erase c) x i = _ at eq
    rwa [erase_insert hc] at eq
  have new (i : ℕ) : copies (insert c A) x i = u a.val i := (labels C).count a.val i
  rw [old] at l u'
  simp only [ratio,old,new]
  exact Single.equal_base (top h z.property) a l u'

attribute [-instance] Subtype.instDecidableEq in
theorem extra (hx : x ∈ A) (hd : d ∉ A) (hc : c ∉ insert d A)
    (ht : TopAt c (insert c (insert d A))) (dt : TopAt d (insert c (insert d A)))
    (l : 0 < copies A x r) (u' : 0 < copies (insert d A) x (r+1)) :
    ratio K A x c r ≤ ratio K (insert d A) x c (r+1) := by
  let C := insert c (insert d A)
  let D : ↥C := ⟨d,mem_insert_of_mem (mem_insert_self _ _)⟩
  let E : ↥C := ⟨c,mem_insert_self _ _⟩
  have cd : c ≠ d := fun e => hc (mem_insert.mpr (Or.inl e))
  have ne : D ≠ E := fun e => cd (congrArg Subtype.val e.symm)
  have xc : x ≠ c := fun e => hc (mem_insert_of_mem (e ▸ hx))
  have xd : x ≠ d := fun e => hd (e ▸ hx)
  let a : Without (⟨D,ne⟩ : Without E) :=
    ⟨⟨⟨x,mem_insert_of_mem (mem_insert_of_mem hx)⟩,fun e =>
      xc (congrArg Subtype.val e)⟩,
      fun e => xd (congrArg (fun z : Without E => z.val.val) e)⟩
  have old (i : ℕ) : copies A x i = u a i := by
    have eq := (((labels C).remove E).remove ⟨D,ne⟩).count a i
    change copies (((insert c (insert d A)).erase c).erase d) x i = _ at eq
    rwa [erase_insert hc,erase_insert hd] at eq
  have bigger (i : ℕ) : copies (insert d A) x i = u a.val i := by
    have eq := ((labels C).remove E).count a.val i
    change copies ((insert c (insert d A)).erase c) x i = _ at eq
    rwa [erase_insert hc] at eq
  have restored (i : ℕ) : copies (insert c A) x i = u (commuteDelete D E ne a).val i := by
    have eq := ((labels C).remove D).count (commuteDelete D E ne a).val i
    change copies ((insert c (insert d A)).erase d) x i = _ at eq
    rwa [erase_insert_of_ne cd,erase_insert hd] at eq
  have both (i : ℕ) : copies (insert c (insert d A)) x i = u a.val.val i :=
    (labels C).count a.val.val i
  rw [old] at l
  rw [bigger] at u'
  simp only [ratio,old,bigger,restored,both]
  exact Single.double_maximal ne (top dt D.property) (top ht E.property) a l u'

theorem nested (hx : x ∈ A) (hc : c ∉ B) (h : Allowed A B)
    (low : ∀ a ∈ A, ∀ v ∈ B, v ≤ a → v ∈ A)
    (ht : TopAt c (insert c B)) (sep : ∀ d ∈ B \ A, ¬ d < c)
    (l : 0 < copies A x r) (u' : 0 < copies B x (r+1)) :
    ratio K A x c r ≤ ratio K B x c (r+1) := by
  by_cases eq : A = B
  · subst B
    exact same hx hc ht l u'
  obtain ⟨d,db,da⟩ := exists_of_ssubset (show A ⊂ B from
    ⟨h.1,fun rev => eq (Subset.antisymm h.1 rev)⟩)
  have diff := mem_sdiff.mpr ⟨db,da⟩
  have be : B = insert d A := by
    apply Subset.antisymm _ (insert_subset db h.1)
    intro v hv
    by_cases m : v ∈ A
    · exact mem_insert_of_mem m
    · exact mem_insert.mpr (Or.inl (card_le_one.mp h.2 v (mem_sdiff.mpr ⟨hv,m⟩) d diff))
  have dt : TopAt d (insert c B) := by
    intro v hv lt
    rcases mem_insert.mp hv with e | vb
    · subst v
      exact sep d diff lt
    have va := (mem_insert.mp (show v ∈ insert d A by rwa [← be])).resolve_left lt.ne.symm
    exact da (low v va d db lt.le)
  subst B
  exact extra hx da hc ht dt l u'

def multiplier (w : ℤ → K) (A : Finset P) (x c : P) (r : ℕ) :=
  ratio K A x c r * (w ((A.card : ℤ) - r + 1) / w ((A.card : ℤ) - r))

theorem weighted (w : ℤ → K) (hw : ∀ z, 0 < w z) (lc : LogConcave w)
    (h : Allowed A B) (cmp : ratio K A x c r ≤ ratio K B x c (r+1)) :
    multiplier w A x c r ≤ multiplier w B x c (r+1) := by
  unfold multiplier
  apply mul_le_mul cmp _ (div_nonneg (hw _).le (hw _).le)
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have eq := card_sdiff_add_card_eq_card h.1
  have small := h.2
  let z : ℤ := (A.card : ℤ) - r
  have alt : (B.card : ℤ) - (↑(r+1 : ℕ) : ℤ) = z ∨
      (B.card : ℤ) - (↑(r+1 : ℕ) : ℤ) = z-1 := by unfold z; omega
  rcases alt with e | e
  · rw [e]
  rw [e,sub_add_cancel,div_le_div_iff₀ (hw _) (hw _),mul_comm]
  exact (lc z).trans_eq (pow_two _)

variable [Fintype P] {I J : Finset P} {y z : P}

def Alone (y c : P) := Free y c ∧ ∀ a, Free y a → ¬ c < a ∧ ¬ a < c

abbrev block (y : P) (I : Finset P) := preds y ∪ I

theorem block_order (hi : CutIdeal y I) (hj : CutIdeal y J) (hc : Alone y c)
    (out : c ∉ J) (h : Allowed I J) (hx : x < y)
    (l : 0 < copies (block y I) x r) (u' : 0 < copies (block y J) x (r+1)) :
    ratio K (block y I) x c r ≤ ratio K (block y J) x c (r+1) ∧
      Allowed (block y I) (block y J) := by
  have sub : Allowed (block y I) (block y J) := by
    refine ⟨union_subset_union (Subset.refl _) h.1,le_trans (card_le_card ?_) h.2⟩
    intro v hv
    simp only [block,mem_sdiff,mem_union] at hv ⊢
    tauto
  have no : c ∉ block y J := by
    intro m
    exact (mem_union.mp m).elim (fun p => hc.1.1 (mem_filter.mp p).2.le) out
  have xin : x ∈ block y I := mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hx⟩)
  refine ⟨nested xin no sub (fun a ha v _ => (middle_boundary y I hi).lower a ha v)
    ?_ ?_ l u',sub⟩
  · intro a ha lt
    rcases mem_insert.mp ha with e | m
    · exact lt.ne e.symm
    rcases mem_union.mp m with p | j
    · exact hc.1.1 (lt.trans (mem_filter.mp p).2).le
    exact (hc.2 a (hj.1 _ j)).1 lt
  · intro d hd
    obtain ⟨m,no'⟩ := mem_sdiff.mp hd
    have dj := (mem_union.mp m).resolve_left (fun p => no' (mem_union_left _ p))
    exact (hc.2 d (hj.1 _ dj)).2

open OrderDual

def mirror (y c : P) (I : Finset P) : Finset Pᵒᵈ :=
  univ.filter fun a => Free y (ofDual a) ∧ ofDual a ≠ c ∧ ofDual a ∉ I

theorem mirror_mem (a : Pᵒᵈ) :
    a ∈ mirror y c I ↔ Free y (ofDual a) ∧ ofDual a ≠ c ∧ ofDual a ∉ I :=
  mem_filter.trans (and_iff_right (mem_univ _))

omit [Fintype P] in
theorem dual_free (a b : P) : Free (toDual a) (toDual b) ↔ Free a b := and_comm

omit [Fintype P] in
theorem dual_alone (hc : Alone y c) : Alone (toDual y) (toDual c) := by
  refine ⟨(dual_free _ _).mpr hc.1,?_⟩
  intro a ha
  have t := hc.2 (ofDual a) ((dual_free y (ofDual a)).mp ha)
  exact ⟨t.2,t.1⟩

theorem mirror_ideal (hc : Alone y c) (hi : CutIdeal y I) :
    CutIdeal (toDual y) (mirror y c I) := by
  refine ⟨fun a ha => (dual_free y (ofDual a)).mpr (mirror_mem a |>.mp ha).1,?_⟩
  intro a ha b fb le
  obtain ⟨fa,ne,no⟩ := (mirror_mem a).mp ha
  have ab : ofDual a ≤ ofDual b := le
  refine (mirror_mem b).mpr ⟨(dual_free y (ofDual b)).mp fb,?_,fun m =>
    no (hi.2 _ m _ fa ab)⟩
  intro eq
  exact (hc.2 _ fa).2 (lt_of_le_of_ne (ab.trans_eq eq) ne)

theorem mirror_allowed (y c : P) (h : Allowed I J) :
    Allowed (mirror y c J) (mirror y c I) := by
  have diff (v : Pᵒᵈ) (hv : v ∈ mirror y c I \ mirror y c J) : ofDual v ∈ J \ I := by
    obtain ⟨m,no⟩ := mem_sdiff.mp hv
    obtain ⟨f,ne,n⟩ := (mirror_mem _).mp m
    exact mem_sdiff.mpr ⟨Classical.byContradiction fun nj => no ((mirror_mem _).mpr ⟨f,ne,nj⟩),n⟩
  constructor
  · intro a ha
    obtain ⟨f,ne,n⟩ := (mirror_mem _).mp ha
    exact (mirror_mem _).mpr ⟨f,ne,fun m => n (h.1 m)⟩
  · exact card_le_one.mpr fun a ha b hb =>
      ofDual.injective (card_le_one.mp h.2 _ (diff a ha) _ (diff b hb))

def back (y c : P) (I : Finset P) := block (toDual y) (mirror y c I)

theorem back_mem (hi : CutIdeal y I) (hc : Alone y c) (v : P) :
    toDual v ∈ back y c I ↔ v ∈ rest y (block y I) ∧ v ≠ c := by
  unfold back block
  rw [mem_union,mirror_mem,rest_mem,mem_union]
  have p : v ∈ preds y ↔ v < y := mem_filter.trans (and_iff_right (mem_univ _))
  have q : toDual v ∈ preds (toDual y) ↔ y < v :=
    mem_filter.trans (and_iff_right (mem_univ _))
  rw [p,q]
  constructor
  · rintro (l | ⟨f,ne,no⟩)
    · refine ⟨⟨fun h => h.elim l.asymm (fun m => (hi.1 _ m).2 l.le),l.ne.symm⟩,?_⟩
      rintro rfl
      exact hc.1.2 l.le
    · exact ⟨⟨fun h => h.elim (fun lt => f.1 lt.le) no,fun e => f.1 e.le⟩,ne⟩
  · rintro ⟨⟨no,ne⟩,nc⟩
    by_cases le : y ≤ v
    · exact Or.inl (lt_of_le_of_ne le ne.symm)
    exact Or.inr ⟨⟨fun h => no (Or.inl (lt_of_le_of_ne h ne)),le⟩,nc,
      fun m => no (Or.inr m)⟩

theorem comparisons {i j : ℕ} (w : ℤ → K) (hw : ∀ v, 0 < w v) (lc : LogConcave w)
    (hi : CutIdeal y I) (hj : CutIdeal y J) (hc : Alone y c)
    (out : c ∉ J) (h : Allowed I J) (hx : x < y) (hz : y < z)
    (li : 0 < copies (block y I) x i) (lj : 0 < copies (block y J) x (i+1))
    (ri : 0 < copies (back y c I) (toDual z) (j+1))
    (rj : 0 < copies (back y c J) (toDual z) j) :
    multiplier w (block y I) x c i ≤ multiplier w (block y J) x c (i+1) ∧
      ratio K (back y c J) (toDual z) (toDual c) j ≤
        ratio K (back y c I) (toDual z) (toDual c) (j+1) := by
  obtain ⟨cmp,sub⟩ := block_order (K := K) hi hj hc out h hx li lj
  have no : toDual c ∉ mirror y c I := fun m => ((mirror_mem _).mp m).2.1 rfl
  exact ⟨weighted w hw lc sub cmp,(block_order (K := K) (mirror_ideal hc hj)
    (mirror_ideal hc hi) (dual_alone hc) no (mirror_allowed y c h)
    (show toDual z < toDual y from hz) rj ri).1⟩

def product (w : ℤ → K) (A : Finset P) (D : Finset Pᵒᵈ) (x z : P) (i j : ℕ) :=
  (copies A x i : K) * copies D (toDual z) j * w ((A.card : ℤ) - i)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem mass_formula (w : ℤ → K) (i j : ℕ) (hi : CutIdeal y I)
    (hx : x < y) (hz : y < z) (D : Finset Pᵒᵈ)
    (eq : ∀ v, toDual v ∈ D ↔ v ∈ rest y (block y I)) :
    cutMass x y z w i j I = product w (block y I) D x z i j := by
  have xm : x ∈ block y I := mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hx⟩)
  have zm : z ∈ rest y (block y I) := by
    refine (rest_mem _).mpr ⟨?_,hz.ne.symm⟩
    intro m
    rcases mem_union.mp m with p | q
    · exact hz.asymm (mem_filter.mp p).2
    exact (hi.1 _ q).2 hz.le
  let Z : ↥(rest y (block y I)) := ⟨z,zm⟩
  let f := fun a : (↥(rest y (block y I)))ᵒᵈ => toDual (ofDual a).val
  have lab : Label f D := by
    refine ⟨fun a b e => ofDual.injective (Subtype.ext (toDual.injective e)),
      fun _ _ => Iff.rfl,?_⟩
    intro v
    rw [show v ∈ D ↔ ofDual v ∈ rest y (block y I) from eq (ofDual v)]
    constructor
    · intro m
      exact ⟨toDual (⟨ofDual v,m⟩ : ↥(rest y (block y I))),rfl⟩
    · rintro ⟨a,rfl⟩
      exact (ofDual a).property
  have right : copies D (toDual z) j = u (toDual Z) j := lab.count (toDual Z) j
  unfold cutMass product
  rw [cut_weight hi ⟨x,xm⟩ Z i j w,left_u,Fintype.card_congr (rightDual Z j),
    right,copies,dite_eq_left xm]
  rfl

omit [Fintype P] in
theorem put_ideal (hc : Alone y c) (hi : CutIdeal y I) : CutIdeal y (insert c I) := by
  constructor
  · intro a ha
    rcases mem_insert.mp ha with rfl | m
    · exact hc.1
    exact hi.1 _ m
  intro a ha b fb le
  rcases mem_insert.mp ha with rfl | m
  · exact mem_insert.mpr (Or.inl (Classical.byContradiction fun ne =>
      (hc.2 _ fb).2 (lt_of_le_of_ne le ne)))
  exact mem_insert_of_mem (hi.2 a m b fb le)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem placements (w : ℤ → K) (i j : ℕ) (hi : CutIdeal y I)
    (hc : Alone y c) (out : c ∉ I) (hx : x < y) (hz : y < z) :
    cutMass x y z w i j (insert c I) =
      product w (insert c (block y I)) (back y c I) x z i j ∧
    cutMass x y z w i j I =
      product w (block y I) (insert (toDual c) (back y c I)) x z i j := by
  have eq : block y (insert c I) = insert c (block y I) := by
    ext; simp [block]
  have cm : c ∈ rest y (block y I) := by
    refine (rest_mem _).mpr ⟨?_,fun e => hc.1.1 e.le⟩
    intro m
    exact (mem_union.mp m).elim (fun p => hc.1.1 (mem_filter.mp p).2.le) out
  constructor
  · rw [← eq]
    apply mass_formula w i j (put_ideal hc hi) hx hz
    intro v
    rw [back_mem hi hc,eq,rest_mem,rest_mem,mem_insert]
    tauto
  · apply mass_formula w i j hi hx hz
    intro v
    rw [mem_insert,toDual.injective.eq_iff,back_mem hi hc]
    by_cases e : v = c
    · subst v; simp [cm]
    simp [e]

theorem restore_mass (w : ℤ → K) (hw : ∀ v, 0 < w v) (i j : ℕ) (hi : CutIdeal y I)
    (hc : Alone y c) (out : c ∉ I) (hx : x < y) (hz : y < z)
    (l : 0 < copies (block y I) x i) (r' : 0 < copies (back y c I) (toDual z) j) :
    let base := product w (block y I) (back y c I) x z i j
    cutMass x y z w i j (insert c I) = base * multiplier w (block y I) x c i ∧
    cutMass x y z w i j I = base * ratio K (back y c I) (toDual z) (toDual c) j := by
  obtain ⟨left,right⟩ := placements w i j hi hc out hx hz
  have no : c ∉ block y I := fun m =>
    (mem_union.mp m).elim (fun p => hc.1.1 (mem_filter.mp p).2.le) out
  have ln : (copies (block y I) x i : K) ≠ 0 := (Nat.cast_pos.mpr l).ne'
  have rn : (copies (back y c I) (toDual z) j : K) ≠ 0 := (Nat.cast_pos.mpr r').ne'
  have cancel (a b d e f : K) (ha : a ≠ 0) (hd : d ≠ 0) :
      e * b * f = a * b * d * (e / a * (f / d)) := by
    calc
      _ = (a * (e / a)) * b * (d * (f / d)) := by rw [mul_div_cancel₀ _ ha,mul_div_cancel₀ _ hd]
      _ = _ := by ring
  dsimp only
  rw [left,right]
  unfold product multiplier ratio
  constructor
  · rw [card_insert_of_notMem no,Nat.cast_add,Nat.cast_one,
      show (↑(block y I).card : ℤ) + 1 - i = ↑(block y I).card - i + 1 by omega]
    exact cancel _ _ _ _ _ ln (hw _).ne'
  · rw [mul_comm _ (copies (insert (toDual c) (back y c I)) (toDual z) j : K),
      mul_comm _ (copies (back y c I) (toDual z) j : K),mul_right_comm _ _ (_ / _),
      mul_right_comm _ _ (_ / _),mul_div_cancel₀ _ rn]
    congr 6


section Deletion
attribute [-instance] Subtype.instDecidableEq
variable {a b e : Without c} {S : Finset (Without c)}

def liftCut (S : Finset (Without c)) := S.image Subtype.val

omit [PartialOrder P] [Fintype P] in
theorem lift_mem (v : Without c) : v.val ∈ liftCut S ↔ v ∈ S :=
  by simp [liftCut,v.property]

omit [PartialOrder P] [Fintype P] in
theorem lift_out (S : Finset (Without c)) : c ∉ liftCut S := by
  intro m
  obtain ⟨v,_,eq⟩ := mem_image.mp m
  exact v.property eq

omit [Fintype P] in
theorem lift_ideal (hc : Alone b.val c) (hi : CutIdeal b S) :
    CutIdeal b.val (liftCut S) := by
  constructor
  · intro v hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    have fr := hi.1 _ ha
    exact ⟨fr.1,fr.2⟩
  · intro v hv u fr le
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    have ne : u ≠ c := by
      intro eq
      subst u
      have fa := hi.1 _ ha
      exact (hc.2 a.val ⟨fa.1,fa.2⟩).1 (lt_of_le_of_ne le (Ne.symm a.property))
    exact (lift_mem (⟨u,ne⟩ : Without c)).mpr (hi.2 a ha _ ⟨fr.1,fr.2⟩ le)

theorem lift_block (hc : Alone b.val c) (S : Finset (Without c)) :
    Label (fun v : ↥(block b S) => v.val.val) (block b.val (liftCut S)) := by
  refine ⟨fun _ _ eq => Subtype.ext (Subtype.ext eq),fun _ _ => Iff.rfl,?_⟩
  intro v
  constructor
  · intro m
    have ne : v ≠ c := by
      rintro rfl
      exact (mem_union.mp m).elim (fun p => hc.1.1 (mem_filter.mp p).2.le) (lift_out S)
    let u : Without c := ⟨v,ne⟩
    refine ⟨⟨u,?_⟩,rfl⟩
    rcases mem_union.mp m with p | q
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp p).2⟩)
    exact mem_union_right _ ((lift_mem u).mp q)
  · rintro ⟨u,rfl⟩
    rcases mem_union.mp u.property with p | q
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp p).2⟩)
    exact mem_union_right _ ((lift_mem u.val).mpr q)

theorem lift_rest (hc : Alone b.val c) (hi : CutIdeal b S) :
    Label (fun v : (↥(rest b (block b S)))ᵒᵈ => toDual (ofDual v).val.val)
      (back b.val c (liftCut S)) := by
  have mem (v : Without c) : v.val ∈ block b.val (liftCut S) ↔ v ∈ block b S := by
    rw [mem_union,mem_union,lift_mem]
    exact or_congr (by unfold preds; rw [mem_filter,mem_filter]; simp only [mem_univ,true_and]; rfl) Iff.rfl
  refine ⟨fun _ _ eq => ofDual.injective (Subtype.ext (Subtype.ext (toDual.injective eq))),
    fun _ _ => Iff.rfl,?_⟩
  intro v
  rw [show v ∈ back b.val c (liftCut S) ↔ _ from back_mem (lift_ideal hc hi) hc (ofDual v)]
  constructor
  · rintro ⟨m,ne⟩
    let u : Without c := ⟨ofDual v,ne⟩
    obtain ⟨no,nb⟩ := (rest_mem _).mp m
    have hu : u ∈ rest b (block b S) :=
      (rest_mem _).mpr ⟨mt (mem u).mpr no,fun eq => nb (congrArg Subtype.val eq)⟩
    exact ⟨toDual (⟨u,hu⟩ : ↥(rest b (block b S))),rfl⟩
  · rintro ⟨w,rfl⟩
    obtain ⟨no,nb⟩ := (rest_mem _).mp (ofDual w).property
    exact ⟨(rest_mem _).mpr ⟨mt (mem _).mp no,fun eq => nb (Subtype.ext eq)⟩,
      (ofDual w).val.property⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem deletion_mass (w : ℤ → K) (i j : ℕ) (hc : Alone b.val c) (hi : CutIdeal b S)
    (ha : a ∈ block b S) (he : e ∈ rest b (block b S)) :
    cutMass a b e w i j S =
      product w (block b.val (liftCut S)) (back b.val c (liftCut S)) a.val e.val i j := by
  let X : ↥(block b S) := ⟨a,ha⟩
  let Z : ↥(rest b (block b S)) := ⟨e,he⟩
  have l : copies (block b.val (liftCut S)) a.val i = u X i := (lift_block hc S).count X i
  have r' : copies (back b.val c (liftCut S)) (toDual e.val) j = u (toDual Z) j :=
    (lift_rest hc hi).count (toDual Z) j
  have eq : (block b.val (liftCut S)).card = (block b S).card := by
    have lab := lift_block hc S
    have h : block b.val (liftCut S) =
        (univ : Finset ↥(block b S)).image (fun v => v.val.val) := by
      ext v
      simp only [lab.range,mem_image,mem_univ,true_and]
    rw [h,card_image_of_injective _ lab.inj,card_univ,Fintype.card_coe]
  unfold cutMass product
  rw [cut_weight hi X Z i j w,left_u,Fintype.card_congr (rightDual Z j),l,r',eq]
  rfl

theorem restore_cut {m n : ℕ} (reg : Regular a b e m n)
    (w : ℤ → K) (hw : ∀ v, 0 < w v) (hc : Alone b.val c) (hi : CutIdeal b S)
    (i j : ℕ) (pi : 1 ≤ i) (bi : i ≤ m+1) (pj : 1 ≤ j) (bj : j ≤ n+1) :
    let I := liftCut S
    cutMass a.val b.val e.val w i j (insert c I) =
      cutMass a b e w i j S * multiplier w (block b.val I) a.val c i ∧
    cutMass a.val b.val e.val w i j I =
      cutMass a b e w i j S * ratio K (back b.val c I) (toDual e.val) (toDual c) j := by
  obtain ⟨ha,he⟩ := side_marks reg S hi
  obtain ⟨eq,pos⟩ := factor_positive reg S hi ha he i j pi bi pj bj
  rw [eq] at pos
  have l : 0 < copies (block b.val (liftCut S)) a.val i := by
    have t := (lift_block hc S).count ⟨a,ha⟩ i
    exact t.symm ▸ Nat.pos_of_mul_pos_right pos
  have r' : 0 < copies (back b.val c (liftCut S)) (toDual e.val) j := by
    have t := (lift_rest hc hi).count (toDual (⟨e,he⟩ : ↥(rest b (block b S)))) j
    exact t.symm ▸ Nat.pos_of_mul_pos_left pos
  dsimp only
  rw [deletion_mass w i j hc hi ha he]
  exact restore_mass w hw i j (lift_ideal hc hi) hc (lift_out S)
    ((reg.left b).mpr le_rfl) ((reg.right b).mpr le_rfl) l r'

end Deletion
end
end SharpPoset.Restore
