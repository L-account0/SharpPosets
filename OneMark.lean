module

public import Insert

@[expose] public section

/-! Section 3. Reverse-rank slices and the exchange of a mark with
its neighbour. Slots refer to positions after deleting the mark. -/
namespace SharpPoset
open Finset
open scoped Classical
noncomputable section
variable {P : Type} [PartialOrder P] [Fintype P] {x : P}

def initialSet (f : Word P) (n : ℕ) := univ.filter fun a => pos f a < n

theorem initialSet_size (f : Word P) (n : ℕ) (hn : n ≤ Fintype.card P) :
    (initialSet f n).card = n := by
  have bij := (Fintype.bijective_iff_injective_and_card f.val).mpr
    ⟨f.property.1,(Fintype.card_fin _).symm⟩
  refine Eq.trans ?_ (card_range n)
  refine card_bij (fun a _ => pos f a) (fun _ ha => mem_range.mpr (mem_filter.mp ha).2)
    (fun _ _ _ _ e => pos_inj f e) ?_
  intro i hi
  have lt := mem_range.mp hi
  obtain ⟨a,ha⟩ := bij.2 ⟨i,lt.trans_le hn⟩
  have eq : pos f a = i := congrArg Fin.val ha
  exact ⟨a,mem_filter.mpr ⟨mem_univ _,eq.trans_lt lt⟩,eq⟩

def zone (x : P) (a : Without x) :=
  if a.val < x then 0 else if x < a.val then 2 else 1

omit [Fintype P] in
theorem zone_mono (x : P) : Monotone (zone x) := by
  intro a b le
  have hab : a.val ≤ b.val := le
  unfold zone
  by_cases hb : b.val < x
  · simp [hb,hab.trans_lt hb]
  by_cases ha : x < a.val
  · simp [ha,ha.not_gt,hb,ha.trans_le hab]
  simp only [ite_eq_right hb,ite_eq_right ha]
  split_ifs <;> omega

def grouped (x : P) := sortedWord _ (score_strict (zone_mono x))

theorem grouped_lt {a b : Without x} (lt : zone x a < zone x b) :
    pos (grouped x) a < pos (grouped x) b :=
  prior_lt _ (key_lt _ (score_lt lt))

/-- One deletion word realizes every slot that occurs in any extension. -/
theorem grouped_legal (x : P) (f : Word P) : Legal (grouped x) (pos f x) := by
  have ok := erase_legal x f
  have sz := initialSet_size (eraseWord x f) _ ok.bound
  refine ⟨ok.bound,?_,?_⟩
  · intro a ha
    have sub : earlier (grouped x) a ⊂ initialSet (eraseWord x f) (pos f x) := by
      constructor
      · intro b hb
        have lt : pos (grouped x) b < pos (grouped x) a := (mem_filter.mp hb).2
        have pre : b.val < x := by
          by_contra hn
          apply lt.asymm
          apply grouped_lt
          simp only [zone,ite_eq_left ha,ite_eq_right hn]
          split <;> omega
        exact mem_filter.mpr ⟨mem_univ _,ok.before b pre⟩
      intro rev
      exact lt_irrefl _ (mem_filter.mp (rev (mem_filter.mpr ⟨mem_univ a,ok.before a ha⟩))).2
    simpa only [earlier_card,sz] using card_lt_card sub
  intro a ha
  have sub : initialSet (eraseWord x f) (pos f x) ⊆ earlier (grouped x) a := by
    intro b hb
    have hn : ¬ x < b.val := fun h => (ok.after b h).not_gt (mem_filter.mp hb).2
    refine mem_filter.mpr ⟨mem_univ _,grouped_lt ?_⟩
    simp only [zone,ite_eq_left ha,ite_eq_right ha.not_gt,ite_eq_right hn]
    split <;> omega
  simpa only [earlier_card,sz] using card_le_card sub

def Available (x : P) (s : ℕ) (f : Word P) :=
  s ≤ Fintype.card P ∧ Legal (eraseWord x f) (Fintype.card P - s)

abbrev Moves (x : P) (r s : ℕ) := {f : ReverseSlice x r // Available x s f.val}

variable {r s : ℕ}

theorem reverse_bounds (f : ReverseSlice x r) :
    0 < r ∧ r ≤ Fintype.card P ∧ Fintype.card P - r = pos f.val x := by
  have := f.property
  have := pos_bound f.val x
  omega

def exchange (f : Moves x r s) : Moves x s r := by
  let g := putWord _ _ f.property.2
  have eq : pos g x = Fintype.card P - s := put_self _
  have le := f.property.1
  refine ⟨⟨g,by omega⟩,(reverse_bounds f.val).2.1,?_⟩
  change Legal (eraseWord x g) _
  unfold g
  rw [erase_put,(reverse_bounds f.val).2.2]
  exact erase_legal x _

theorem twice (f : Moves x r s) : exchange (exchange f) = f := by
  apply Subtype.ext
  apply Subtype.ext
  have e : eraseWord x (exchange f).val.val = eraseWord x f.val.val := erase_put f.property.2
  have aux (g : Word (Without x)) (n : ℕ) (hg : g = eraseWord x f.val.val)
      (hn : n = pos f.val.val x) (ok : Legal g n) : putWord g n ok = f.val.val := by
    subst g n
    exact put_erase x _
  exact aux _ _ e (reverse_bounds f.val).2.2 (exchange f).property.2

def switches (x : P) (r s : ℕ) := Fintype.card (Moves x r s)

theorem switches_symm (x : P) (r s : ℕ) : switches x r s = switches x s r :=
  Fintype.card_congr (⟨exchange,exchange,twice,twice⟩ : Moves x r s ≃ Moves x s r)

theorem switches_pos (hr : 0 < u x r) (hs : 0 < u x s) : 0 < switches x r s := by
  obtain ⟨f⟩ := Fintype.card_pos_iff.mp hr
  obtain ⟨g⟩ := Fintype.card_pos_iff.mp hs
  let v := putWord _ _ (grouped_legal x f.val)
  have eq : pos v x = pos f.val x := put_self _
  apply Fintype.card_pos_iff.mpr
  refine ⟨⟨⟨v,by rw [eq]; exact f.property⟩,(reverse_bounds g).2.1,?_⟩⟩
  change Legal (eraseWord x v) _
  unfold v
  rw [erase_put,(reverse_bounds g).2.2]
  exact grouped_legal x g.val

theorem interval_u (hr : 0 < u x r) (hs : 0 < u x s)
    {t : ℕ} (lo : r ≤ t) (hi : t ≤ s) : 0 < u x t := by
  obtain ⟨f⟩ := Fintype.card_pos_iff.mp hr
  obtain ⟨g⟩ := Fintype.card_pos_iff.mp hs
  have hf := f.property
  have hg := g.property
  have a := grouped_legal x f.val
  have b := grouped_legal x g.val
  have ok : Legal (grouped x) (Fintype.card P - t) := by
    refine ⟨le_trans (by omega) a.bound,fun v h => (b.before v h).trans_le (by omega),
      fun v h => le_trans (by omega) (a.after v h)⟩
  exact Fintype.card_pos_iff.mpr ⟨⟨putWord _ _ ok,by rw [put_self]; omega⟩⟩

theorem at_pos (f : Word P) (n : ℕ) (hn : n < Fintype.card P) :
    ∃ a, pos f a = n := by
  have bij := (Fintype.bijective_iff_injective_and_card f.val).mpr
    ⟨f.property.1,(Fintype.card_fin _).symm⟩
  obtain ⟨a,ha⟩ := bij.2 ⟨n,hn⟩
  exact ⟨a,congrArg Fin.val ha⟩

theorem left_iff (f : ReverseSlice x r) :
    Available x (r+1) f.val ↔ ∃ a, Free x a ∧ pos f.val a + 1 = pos f.val x := by
  have h := f.property
  have bound := pos_bound f.val x
  constructor
  · rintro ⟨le,ok⟩
    obtain ⟨a,ha⟩ := at_pos f.val (pos f.val x - 1) (by omega)
    have lt : pos f.val a < pos f.val x := by omega
    have ne : a ≠ x := fun e => lt.ne (congrArg (pos f.val) e)
    refine ⟨a,⟨?_,?_⟩,by omega⟩
    · intro ax
      have b := ok.before ⟨a,ne⟩ (lt_of_le_of_ne ax ne)
      rw [erase_pos,shrink,ite_eq_left lt] at b
      dsimp only at b
      omega
    intro xa
    exact lt.asymm (pos_lt f.val (lt_of_le_of_ne xa ne.symm))
  rintro ⟨a,free,ha⟩
  have old := erase_legal x f.val
  refine ⟨by omega,le_trans (by omega) old.bound,?_,fun b hb =>
    le_trans (by omega) (old.after b hb)⟩
  intro b hb
  have lt := pos_lt f.val hb
  have ne : pos f.val b ≠ pos f.val a := by
    intro e
    exact free.1 ((pos_inj f.val e) ▸ hb.le)
  rw [erase_pos,shrink,ite_eq_left lt]
  omega

theorem right_iff (f : ReverseSlice x (r+1)) :
    Available x r f.val ↔ ∃ a, Free x a ∧ pos f.val a = pos f.val x + 1 := by
  have h := f.property
  have sz := without_card x
  constructor
  · rintro ⟨le,ok⟩
    have bound := ok.bound
    obtain ⟨a,ha⟩ := at_pos f.val (pos f.val x + 1) (by omega)
    have lt : pos f.val x < pos f.val a := by omega
    have ne : a ≠ x := fun e => lt.ne.symm (congrArg (pos f.val) e)
    refine ⟨a,⟨?_,?_⟩,ha⟩
    · intro ax
      exact lt.asymm (pos_lt f.val (lt_of_le_of_ne ax ne))
    intro xa
    have b := ok.after ⟨a,ne⟩ (lt_of_le_of_ne xa ne.symm)
    rw [erase_pos,shrink,ite_eq_right lt.not_gt] at b
    dsimp only at b
    omega
  rintro ⟨a,free,ha⟩
  have old := erase_legal x f.val
  have := pos_bound f.val a
  refine ⟨by omega,by omega,fun b hb => (old.before b hb).trans_le (by omega),?_⟩
  intro b hb
  have lt := pos_lt f.val hb
  have ne : pos f.val b ≠ pos f.val a := by
    intro e
    exact free.2 ((pos_inj f.val e) ▸ hb.le)
  rw [erase_pos,shrink,ite_eq_right lt.not_gt]
  omega

def MaximalLetter (d : P) := ∀ a, ¬ d < a

variable {d : P} {a : Without d}

theorem last_legal (hd : MaximalLetter d) (g : Word (Without d)) :
    Legal g (Fintype.card (Without d)) :=
  ⟨le_rfl,fun v _ => pos_bound g v,fun v h => (hd v h).elim⟩

abbrev Ends (d x : P) (s : ℕ) :=
  {f : ReverseSlice x s // pos f.val d + 1 = Fintype.card P}

def appendLast (hd : MaximalLetter d) (g : ReverseSlice a r) :
    Ends d a.val (r+1) := by
  let f := putWord _ _ (last_legal hd g.val)
  have hx : pos f a = pos g.val a := by
    unfold f
    rw [put_other,bump,ite_eq_left (pos_bound g.val a)]
  refine ⟨⟨f,?_⟩,?_⟩
  · have := g.property
    have := without_card d
    omega
  change pos f d + 1 = _
  unfold f
  rw [put_self,without_card]

def deleteLast (a : Without d) (f : Ends d a.val (r+1)) : ReverseSlice a r := by
  refine ⟨eraseWord d f.val.val,?_⟩
  have hd := f.property
  have hx := f.val.property
  have := other_pos f.val.val a
  have := without_card d
  rw [erase_pos,shrink,ite_eq_left (by omega)]
  omega

def lastEquiv (hd : MaximalLetter d) (a : Without d) (r : ℕ) :
    ReverseSlice a r ≃ Ends d a.val (r+1) := by
  refine ⟨appendLast hd,deleteLast a,fun g => Subtype.ext (erase_put (last_legal hd g.val)),?_⟩
  intro f
  have aux (n : ℕ) (hn : n = pos f.val.val d) (ok : Legal (eraseWord d f.val.val) n) :
      putWord _ _ ok = f.val.val := by
    subst n
    exact put_erase _ _
  have := f.property
  have := without_card d
  exact Subtype.ext (Subtype.ext (aux _ (by omega) (last_legal hd _)))

theorem end_count (hd : MaximalLetter d) (a : Without d) (r : ℕ) :
    Fintype.card (Ends d a.val (r+1)) = u a r :=
  (Fintype.card_congr (lastEquiv hd a r)).symm

theorem append_positive (hd : MaximalLetter d) (hr : 0 < u a r) :
    0 < u a.val (r+1) := by
  obtain ⟨f⟩ := Fintype.card_pos_iff.mp hr
  exact Fintype.card_pos_iff.mpr ⟨(appendLast hd f).val⟩

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def swapProb (K : Type) [Field K] (x : P) (r s : ℕ) : K :=
  (switches x r s : K) / u x r

def endProb (K : Type) [Field K] (d x : P) (s : ℕ) : K :=
  (Fintype.card (Ends d x s) : K) / u x s

/-- The equal-base case of Lemma 4 follows from the two endpoint
comparisons. No positivity of the enlarged slices is assumed. -/
theorem one_base (hd : MaximalLetter d) (a : Without d) (r : ℕ)
    (hr : 0 < u a r) (hs : 0 < u a (r+1))
    (left : 0 < u a.val r → swapProb K a r (r+1) ≤ swapProb K a.val r (r+1))
    (right : swapProb K a.val (r+1) r ≤ swapProb K a (r+1) r) :
    (u a.val r : K) / u a r ≤ (u a.val (r+1) : K) / u a (r+1) := by
  rcases Nat.eq_zero_or_pos (u a.val r) with zero | pos
  · rw [zero,Nat.cast_zero,zero_div]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have A : (0 : K) < u a r := Nat.cast_pos.mpr hr
  have B : (0 : K) < u a (r+1) := Nat.cast_pos.mpr hs
  have C : (0 : K) < u a.val r := Nat.cast_pos.mpr pos
  have D : (0 : K) < u a.val (r+1) := Nat.cast_pos.mpr (append_positive hd hr)
  have T : (0 : K) < switches a r (r+1) := Nat.cast_pos.mpr (switches_pos hr hs)
  have l := (div_le_div_iff₀ A C).mp (left pos)
  unfold swapProb at right
  rw [switches_symm a.val (r+1),switches_symm a (r+1)] at right
  have u' := (div_le_div_iff₀ D B).mp right
  apply (div_le_div_iff₀ A B).mpr
  apply (mul_le_mul_iff_right₀ T).mp
  linarith only [mul_le_mul_of_nonneg_right l B.le,mul_le_mul_of_nonneg_right u' A.le]

/-- The second base has one more maximal letter. Compare the chance
of ending in that letter before and after the other addition. -/
theorem two_base {Q : Type} [PartialOrder Q] [Fintype Q] {e : Q}
    (hd : MaximalLetter d) (he : MaximalLetter e) (a : Without d) (b : Without e)
    (r : ℕ) (hr : 0 < u a r) (hs : 0 < u a.val (r+1))
    (last : 0 < u b r → endProb K e b.val (r+1) ≤ endProb K d a.val (r+1)) :
    (u b r : K) / u a r ≤ (u b.val (r+1) : K) / u a.val (r+1) := by
  rcases Nat.eq_zero_or_pos (u b r) with zero | pos
  · rw [zero,Nat.cast_zero,zero_div]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have A : (0 : K) < u a r := Nat.cast_pos.mpr hr
  have B : (0 : K) < u a.val (r+1) := Nat.cast_pos.mpr hs
  have D : (0 : K) < u b.val (r+1) := Nat.cast_pos.mpr (append_positive he pos)
  have h := last pos
  unfold endProb at h
  rw [end_count he b,end_count hd a] at h
  apply (div_le_div_iff₀ A B).mpr
  rw [mul_comm _ (u a r : K)]
  exact (div_le_div_iff₀ D B).mp h


/-- Add a maximal letter whose predecessors are exactly the down-set
of a. At reverse rank r there are r slots strictly after a. -/
structure Above (a : Without d) : Prop where
  top : MaximalLetter d
  pred : ∀ v : Without d, v.val < d ↔ v ≤ a

theorem after_legal (h : Above a) (g : ReverseSlice a r) (k : Fin r) :
    Legal g.val (pos g.val a + 1 + k.val) := by
  have := g.property
  refine ⟨by omega,?_,fun v hv => (h.top v hv).elim⟩
  intro v hv
  rcases ((h.pred v).mp hv).eq_or_lt with e | lt
  · subst v; omega
  have := pos_lt g.val lt
  omega

def putAfter (h : Above a) (g : ReverseSlice a r) (k : Fin r) :
    ReverseSlice a.val (r+1) := by
  refine ⟨putWord _ _ (after_legal h g k),?_⟩
  rw [put_other,bump,ite_eq_left (by omega)]
  have := g.property
  have := without_card d
  omega

theorem before_added (h : Above a) (f : ReverseSlice a.val (r+1)) :
    pos f.val a < pos f.val d := pos_lt f.val ((h.pred a).mpr le_rfl)

def takeAfter (h : Above a) (f : ReverseSlice a.val (r+1)) :
    ReverseSlice a r × Fin r := by
  have := f.property
  have := pos_bound f.val d
  have := without_card d
  have lt := before_added h f
  refine (⟨eraseWord d f.val,?_⟩,⟨pos f.val d - (pos f.val a + 1),by omega⟩)
  rw [erase_pos,shrink,ite_eq_left lt]
  omega

def afterEquiv (h : Above a) (r : ℕ) :
    ReverseSlice a r × Fin r ≃ ReverseSlice a.val (r+1) := by
  refine ⟨fun p => putAfter h p.1 p.2, takeAfter h,?_,?_⟩
  · rintro ⟨g,k⟩
    apply Prod.ext
    · exact Subtype.ext (erase_put (after_legal h g k))
    apply Fin.ext
    change pos (putWord _ _ (after_legal h g k)) d -
      (pos (putWord _ _ (after_legal h g k)) a + 1) = k.val
    rw [put_self,put_other,bump,ite_eq_left (by omega),Nat.add_sub_cancel_left]
  intro f
  have aux (n : ℕ) (hn : n = pos f.val d) (ok : Legal (eraseWord d f.val) n) :
      putWord _ _ ok = f.val := by
    subst n
    exact put_erase _ _
  apply Subtype.ext
  refine aux _ ?_ (after_legal h (takeAfter h f).1 (takeAfter h f).2)
  change pos (eraseWord d f.val) a + 1 + (pos f.val d - (pos f.val a + 1)) = _
  have lt := before_added h f
  rw [erase_pos,shrink,ite_eq_left lt,Nat.add_sub_of_le lt]

theorem after_count (h : Above a) (r : ℕ) : u a.val (r+1) = u a r * r := by
  have eq := Fintype.card_congr (afterEquiv h r)
  rw [Fintype.card_prod,Fintype.card_fin] at eq
  exact eq.symm

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem ratio_as_addition (h : Above a) (r : ℕ) :
    rankRatio K a r = (u a.val (r+1) : K) / u a (r+1) := by
  rw [rankRatio,after_count h,Nat.cast_mul,mul_comm]

theorem same_rank_order (h : Above a) (r : ℕ)
    (hr : 0 < u a (r+1)) (hs : 0 < u a (r+2))
    (left : 0 < u a.val (r+1) → swapProb K a (r+1) (r+2) ≤ swapProb K a.val (r+1) (r+2))
    (right : swapProb K a.val (r+2) (r+1) ≤ swapProb K a (r+2) (r+1)) :
    rankRatio K a r ≤ rankRatio K a (r+1) := by
  rw [ratio_as_addition h,ratio_as_addition h]
  exact one_base h.top a (r+1) hr hs left right


theorem u_relabel {Q : Type} [PartialOrder Q] [Fintype Q] (e : P ≃ Q)
    (ord : ∀ v w, e v < e w ↔ v < w) (a : P) (t : ℕ) : u (e a) t = u a t := by
  have mono : StrictMono e := fun v w h => (ord v w).mpr h
  have rev : StrictMono e.symm := by
    intro v w h
    apply (ord _ _).mp
    simpa using h
  apply Fintype.card_congr
  apply (relabelEquiv e mono rev).subtypeEquiv
  intro f
  change pos f (e a) + t = Fintype.card Q ↔
    pos (relabel e mono f) a + t = Fintype.card P
  rw [relabel_pos,Fintype.card_congr e]

/-- In the enlarged poset d and e are the extra cut letter and the
insertion letter. Deleting them in either order gives the same base. -/
def commuteDelete (d e : P) (ne : d ≠ e) :
    Without (⟨d,ne⟩ : Without e) ≃ Without (⟨e,ne.symm⟩ : Without d) where
  toFun v := ⟨⟨v.val.val,fun h => v.property (Subtype.ext h)⟩,
    fun h => v.val.property (congrArg Subtype.val h)⟩
  invFun v := ⟨⟨v.val.val,fun h => v.property (Subtype.ext h)⟩,
    fun h => v.val.property (congrArg Subtype.val h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

-- Use the same classical equality decision on nested deletions as in
-- the generic after_count and two_base statements.
attribute [-instance] Subtype.instDecidableEq in
theorem extra_rank_order {e : P} (ne : d ≠ e) (hd : MaximalLetter d)
    (v : Without (⟨d,ne⟩ : Without e)) (above : Above v.val) (r : ℕ)
    (hr : 0 < u v (r+1)) (hs : 0 < u v.val (r+2))
    (last : 0 < u (commuteDelete d e ne v).val (r+1) →
      endProb K d v.val.val (r+2) ≤
      endProb K (⟨d,ne⟩ : Without e) v.val (r+2)) :
    rankRatio K v r ≤ rankRatio K v.val (r+1) := by
  let w := commuteDelete d e ne v
  have top : MaximalLetter (⟨d,ne⟩ : Without e) := fun t => hd t.val
  have small : Above w := by
    refine ⟨fun t => above.top t.val,?_⟩
    intro t
    exact above.pred (⟨t.val.val,fun h => t.property (Subtype.ext h)⟩ : Without e)
  have eq (t : ℕ) : u w t = u v t :=
    u_relabel (commuteDelete d e ne) (fun _ _ => Iff.rfl) v t
  have left : rankRatio K v r = (u w.val (r+1) : K) / u v (r+1) := by
    have count : u w.val (r+1) = u v r * r :=
      (after_count small r).trans (congrArg (· * r) (eq r))
    rw [count,Nat.cast_mul,mul_comm,rankRatio]
  rw [left,ratio_as_addition above]
  exact two_base top hd v w.val (r+1) hr hs last

end
end SharpPoset
