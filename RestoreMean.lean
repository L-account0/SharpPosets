module

public import RestoreOrder

@[expose] public section

/-! Section 4. Sum restoration identities on a common family of cuts. -/
namespace SharpPoset.Restore
open Finset HallStep OrderDual
open scoped Classical
noncomputable section
attribute [-instance] Subtype.instDecidableEq
variable {P K : Type} [PartialOrder P] [Fintype P]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {c x y z : P} {a b e : Without c} {i j m n : ℕ} {w : ℤ → K}

def place (t : Bool) (S : Finset (Without c)) :=
  if t then insert c (liftCut S) else liftCut S

omit [Fintype P] [PartialOrder P] in
theorem old_mem (t : Bool) (S : Finset (Without c)) (v : Without c) :
    v.val ∈ place t S ↔ v ∈ S := by
  cases t <;> simp only [place,ite_true,Bool.false_eq_true,ite_false,mem_insert,
    v.property,false_or,lift_mem]

omit [Fintype P] [PartialOrder P] in
theorem placed (t : Bool) (S : Finset (Without c)) : c ∈ place t S ↔ t = true := by
  cases t <;> simp [place,lift_out]

omit [PartialOrder P] [LinearOrder K] [IsStrictOrderedRing K] in
theorem partition (c : P) (t : Bool) (F : Finset P → K) :
    (∑ I : Finset P, if (c ∈ I ↔ t = true) then F I else 0) =
      ∑ S : Finset (Without c), F (place t S) := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun S _ => place t S) (fun S _ => mem_filter.mpr
    ⟨mem_univ _,placed t S⟩) ?_ ?_ (fun _ _ => rfl)
  · intro S _ T _ eq
    ext v
    rw [← old_mem t S v,eq,old_mem]
  · intro I h
    let S := univ.filter fun v : Without c => v.val ∈ I
    refine ⟨S,mem_univ _,?_⟩
    ext v
    by_cases eq : v = c
    · subst v
      exact (placed t S).trans (mem_filter.mp h).2.symm
    · exact (old_mem t S ⟨v,eq⟩).trans (mem_filter.trans (and_iff_right (mem_univ _)))

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem invalid (w : ℤ → K) (x y z : P) (i j : ℕ) {I : Finset P}
    (h : ¬ CutIdeal y I) : cutMass x y z w i j I = 0 := by
  apply sum_eq_zero
  intro f _
  exact ite_eq_right (fun (eq : cut y f = I) => h (eq ▸ cut_ideal y f))

omit [Fintype P] in
theorem lower_ideal {S : Finset (Without c)} (t : Bool)
    (h : CutIdeal b.val (place t S)) : CutIdeal b S := by
  constructor
  · intro v hv
    have fr := h.1 _ ((old_mem t S v).mpr hv)
    exact ⟨fr.1,fr.2⟩
  · intro v hv u fu le
    exact (old_mem t S u).mp (h.2 _ ((old_mem t S v).mpr hv) u.val ⟨fu.1,fu.2⟩ le)

def factor (w : ℤ → K) (a b e : Without c) (i j : ℕ) (t : Bool) (S : Finset (Without c)) :=
  if t then multiplier w (block b.val (liftCut S)) a.val c i
  else ratio K (back b.val c (liftCut S)) (toDual e.val) (toDual c) j

theorem every_cut (reg : Regular a b e m n) (hw : ∀ v, 0 < w v) (hc : Alone b.val c)
    (pi : 1 ≤ i) (bi : i ≤ m+1) (pj : 1 ≤ j) (bj : j ≤ n+1)
    (t : Bool) (S : Finset (Without c)) :
    cutMass a.val b.val e.val w i j (place t S) =
      cutMass a b e w i j S * factor w a b e i j t S := by
  by_cases hi : CutIdeal b S
  · obtain ⟨l,r⟩ := restore_cut reg w hw hc hi i j pi bi pj bj
    cases t
    · exact r
    · exact l
  rw [invalid _ _ _ _ _ _ (mt (lower_ideal (b := b) t) hi),invalid _ _ _ _ _ _ hi,zero_mul]

/-- Unnormalized representation, allowing a common mask from earlier tests. -/
def Represents (p : Law (Word P) K) (x y z : P) (w : ℤ → K) (i j : ℕ)
    (M : Finset P → K) (D : K) :=
  0 < D ∧ ∀ f, D * p.mass f = weight x y z w i j f * M (cut y f)

theorem initial (x y z : P) (hw : ∀ v, 0 ≤ w v) (pos : 0 < table x y z w i j) :
    Represents (wordLaw x y z w hw i j pos) x y z w i j (fun _ => 1) (table x y z w i j) := by
  refine ⟨pos,fun f => ?_⟩
  rw [mul_one]
  exact mul_div_cancel₀ _ pos.ne'

theorem restrict {p : Law (Word P) K} {M : Finset P → K} {D : K}
    (rep : Represents p x y z w i j M D) (T : Finset P → K)
    (nn : ∀ f, 0 ≤ T (cut y f)) (pos : 0 < p.mean (fun f => T (cut y f))) :
    Represents (restrictLaw p _ nn pos) x y z w i j (fun I => M I * T I)
      (D * p.mean (fun f => T (cut y f))) := by
  refine ⟨mul_pos rep.1 pos,fun f => ?_⟩
  simp only [restrictLaw,conditioned,mul_assoc,mul_div_cancel₀ _ pos.ne']
  rw [← mul_assoc,rep.2,mul_assoc]

omit [IsStrictOrderedRing K] in
theorem integrate {p : Law (Word P) K} {M : Finset P → K} {D : K}
    (rep : Represents p x y z w i j M D) (T : Finset P → K) :
    D * p.mean (fun f => T (cut y f)) = ∑ I, cutMass x y z w i j I * (M I * T I) := by
  rw [← sum_cuts x y z w i j (fun I => M I * T I),Law.mean,mul_sum]
  apply sum_congr rfl
  intro f _
  rw [← mul_assoc,rep.2,mul_assoc]

def branch (c : P) (t : Bool) (I : Finset P) : K :=
  if (c ∈ I ↔ t = true) then 1 else 0

variable {p : Law (Word P) K} {q : Law (Word (Without c)) K}
  {M : Finset P → K} {N : Finset (Without c) → K} {D E : K}

theorem branch_mean (reg : Regular a b e m n) (hw : ∀ v, 0 < w v) (hc : Alone b.val c)
    (pi : 1 ≤ i) (bi : i ≤ m+1) (pj : 1 ≤ j) (bj : j ≤ n+1)
    (orig : Represents p a.val b.val e.val w i j M D)
    (del : Represents q a b e w i j N E)
    (t : Bool) (mask : ∀ S, M (place t S) = N S) :
    D * p.mean (fun f => branch c t (cut b.val f)) =
    E * q.mean (fun f => factor w a b e i j t (cut b f)) := by
  rw [integrate orig,integrate del]
  simp only [branch,mul_ite,mul_one,mul_zero]
  rw [partition c t (fun I => cutMass a.val b.val e.val w i j I * M I)]
  apply sum_congr rfl
  intro S _
  rw [every_cut reg hw hc pi bi pj bj,mask]
  ring

theorem normalized_membership (reg : Regular a b e m n) (hw : ∀ v, 0 < w v)
    (hc : Alone b.val c) (pi : 1 ≤ i) (bi : i ≤ m+1) (pj : 1 ≤ j) (bj : j ≤ n+1)
    (orig : Represents p a.val b.val e.val w i j M D)
    (del : Represents q a b e w i j N E)
    (mask : ∀ t S, M (place t S) = N S) :
    let L := q.mean (fun f => factor w a b e i j true (cut b f))
    let R := q.mean (fun f => factor w a b e i j false (cut b f))
    0 < L + R ∧ freq b.val p c = L / (L + R) := by
  have yes := branch_mean reg hw hc pi bi pj bj orig del true (mask true)
  have no := branch_mean reg hw hc pi bi pj bj orig del false (mask false)
  have on : (fun f => branch (K := K) c true (cut b.val f)) = letter b.val c := by
    funext f
    simp [branch,letter]
  have off : (fun f => branch (K := K) c false (cut b.val f)) = absent b.val c := by
    funext f
    by_cases h : c ∈ cut b.val f <;> simp [branch,absent,letter,h]
  rw [on] at yes
  rw [off,absent_mean] at no
  let L := q.mean (fun f => factor w a b e i j true (cut b f))
  let R := q.mean (fun f => factor w a b e i j false (cut b f))
  change D * freq b.val p c = E * L at yes
  change D * (1 - freq b.val p c) = E * R at no
  have total : E * (L + R) = D := by
    rw [mul_add,← yes,← no,← mul_add,add_sub_cancel,mul_one]
  have pos : 0 < L + R := by
    apply lt_of_mul_lt_mul_left _ del.1.le
    rw [mul_zero,total]
    exact orig.1
  refine ⟨pos,(eq_div_iff pos.ne').mpr ?_⟩
  apply mul_left_cancel₀ del.1.ne'
  rw [mul_comm (freq b.val p c),← mul_assoc,total,yes]


omit [Fintype P] [PartialOrder P] in
theorem lift_allowed {I J : Finset (Without c)} (h : Allowed I J) :
    Allowed (liftCut I) (liftCut J) := by
  refine ⟨image_mono Subtype.val h.1,?_⟩
  have eq : liftCut J \ liftCut I = liftCut (J \ I) := by
    ext v
    by_cases e : v = c
    · subst v; simp [lift_out]
    let u : Without c := ⟨v,e⟩
    change u.val ∈ _ ↔ u.val ∈ _
    rw [mem_sdiff,lift_mem,lift_mem,lift_mem,mem_sdiff]
  rw [eq,liftCut,card_image_of_injective _ Subtype.val_injective]
  exact h.2

theorem support_sides (reg : Regular a b e m n) (hc : Alone b.val c)
    (pi : 1 ≤ i) (bi : i ≤ m+1) (pj : 1 ≤ j) (bj : j ≤ n+1)
    {S : Finset (Without c)} (hi : CutIdeal b S) :
    0 < copies (block b.val (liftCut S)) a.val i ∧
    0 < copies (back b.val c (liftCut S)) (toDual e.val) j := by
  obtain ⟨ha,he⟩ := side_marks reg S hi
  obtain ⟨eq,pos⟩ := factor_positive reg S hi ha he i j pi bi pj bj
  rw [eq] at pos
  have l := (lift_block hc S).count ⟨a,ha⟩ i
  have r := (lift_rest hc hi).count (toDual (⟨e,he⟩ : ↥(rest b (block b S)))) j
  exact ⟨l.symm ▸ Nat.pos_of_mul_pos_right pos,r.symm ▸ Nat.pos_of_mul_pos_left pos⟩

theorem factor_order (reg : Regular a b e i j) (hc : Alone b.val c)
    (hw : ∀ v, 0 < w v) (lc : LogConcave w) (pi : 1 ≤ i) (pj : 1 ≤ j)
    (s t : Word (Without c)) (rel : move b s t) :
    factor w a b e i (j+1) true (cut b s) ≤ factor w a b e (i+1) j true (cut b t) ∧
    factor w a b e (i+1) j false (cut b t) ≤ factor w a b e i (j+1) false (cut b s) := by
  have si := cut_ideal b s
  have ti := cut_ideal b t
  obtain ⟨li,ri⟩ := support_sides reg hc pi (by omega) (by omega) le_rfl si
  obtain ⟨lj,rj⟩ := support_sides reg hc (by omega) le_rfl pj (by omega) ti
  exact comparisons w hw lc (lift_ideal hc si) (lift_ideal hc ti) hc (lift_out _)
    (lift_allowed rel) ((reg.left _).mpr le_rfl) ((reg.right _).mpr le_rfl) li lj ri rj

theorem factor_nn (hw : ∀ v, 0 < w v) (a b e : Without c) (i j : ℕ)
    (t : Bool) (S : Finset (Without c)) : 0 ≤ factor w a b e i j t S := by
  cases t
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (div_nonneg (hw _).le (hw _).le)

def assemble (reg : Regular a b e i j) (hc : Alone b.val c)
    (hw : ∀ v, 0 < w v) (lc : LogConcave w) (pi : 1 ≤ i) (pj : 1 ≤ j)
    {p' : Law (Word P) K} {q' : Law (Word (Without c)) K} {D' E' : K}
    (lo : Represents p a.val b.val e.val w i (j+1) M D)
    (hi : Represents p' a.val b.val e.val w (i+1) j M D')
    (dl : Represents q a b e w i (j+1) N E)
    (du : Represents q' a b e w (i+1) j N E')
    (mask : ∀ t S, M (place t S) = N S)
    (edge : Diagonal.Edge q.mass q'.mass (move b)) :
    Restoration b.val c p' p (Word (Without c)) := by
  have L := normalized_membership reg hw hc pi (by omega) (by omega) le_rfl lo dl mask
  have H := normalized_membership reg hw hc (by omega) le_rfl pj (by omega) hi du mask
  exact {
    lower := q
    upper := q'
    rel := move b
    edge := edge
    Lq := fun s => factor w a b e i (j+1) true (cut b s)
    Rq := fun s => factor w a b e i (j+1) false (cut b s)
    Lp := fun s => factor w a b e (i+1) j true (cut b s)
    Rp := fun s => factor w a b e (i+1) j false (cut b s)
    left := fun s t h => (factor_order reg hc hw lc pi pj s t h).1
    right := fun s t h => (factor_order reg hc hw lc pi pj s t h).2
    nnL := fun _ => factor_nn hw _ _ _ _ _ _ _
    nnR := fun _ => factor_nn hw _ _ _ _ _ _ _
    posQ := L.1
    posP := H.1
    restoreQ := L.2
    restoreP := H.2 }


theorem deletion_regular (reg : Regular a.val b.val e.val i j)
    (hc : Free b.val c) : Regular a b e i j := by
  refine ⟨fun v => reg.left v.val,fun v => reg.right v.val,?_,?_⟩
  · have sub : belowRoom a.val b.val ⊆ liftCut (belowRoom a b) := by
      intro v hv
      obtain ⟨_,lt,fr⟩ := mem_filter.mp hv
      have ne : v ≠ c := fun h => hc.1 (h ▸ lt.le)
      exact (lift_mem (⟨v,ne⟩ : Without c)).mpr
        (mem_filter.mpr ⟨mem_univ _,lt,fr.1,fr.2⟩)
    exact reg.roomL.trans ((card_le_card sub).trans card_image_le)
  · have sub : aboveRoom b.val e.val ⊆ liftCut (aboveRoom b e) := by
      intro v hv
      obtain ⟨_,lt,fr⟩ := mem_filter.mp hv
      have ne : v ≠ c := fun h => hc.2 (h ▸ lt.le)
      exact (lift_mem (⟨v,ne⟩ : Without c)).mpr
        (mem_filter.mpr ⟨mem_univ _,lt,fr.1,fr.2⟩)
    exact reg.roomR.trans ((card_le_card sub).trans card_image_le)

def EdgeAt (x y z : P) (w : ℤ → K) (i j : ℕ) :=
  0 < table x y z w i (j+1) → 0 < table x y z w (i+1) j →
    Nonempty (Diagonal.Edge (law x y z w i (j+1)) (law x y z w (i+1) j) (move y))

/-- The unconditioned exceptional-letter step requires just the
adjacent coupling in the deletion order. -/
theorem from_deletion (reg : Regular a.val b.val e.val i j) (hc : Alone b.val c)
    (hw : ∀ v, 0 < w v) (lc : LogConcave w) (pi : 1 ≤ i) (pj : 1 ≤ j)
    (adj : EdgeAt a b e w i j)
    (pl : 0 < table a.val b.val e.val w i (j+1))
    (pu : 0 < table a.val b.val e.val w (i+1) j) :
    freq b.val (wordLaw a.val b.val e.val w (fun v => (hw v).le) i (j+1) pl) c ≤
    freq b.val (wordLaw a.val b.val e.val w (fun v => (hw v).le) (i+1) j pu) c := by
  have small := deletion_regular (a := a) (b := b) (e := e) reg hc.1
  have l := weight_positive small w hw i (j+1) pi (by omega) (by omega) le_rfl
  have u := weight_positive small w hw (i+1) j (by omega) le_rfl pj (by omega)
  obtain ⟨edge⟩ := adj l u
  let nn := fun v => (hw v).le
  exact restored_order (assemble small hc hw lc pi pj
    (initial _ _ _ nn pl) (initial _ _ _ nn pu)
    (initial _ _ _ nn l) (initial _ _ _ nn u) (fun _ _ => rfl) edge)


/-- The two conditional measures retain the same cut multiplier even
when their normalizing constants differ. -/
theorem common_mask {p₀ q₀ p₁ q₁ : Law (Word P) K} {i' j' : ℕ}
    (hp : Represents p₀ x y z w i j M D) (hq : Represents q₀ x y z w i' j' M E)
    (path : CutReach y p₀ q₀ p₁ q₁) :
    ∃ F A B, Represents p₁ x y z w i j F A ∧ Represents q₁ x y z w i' j' F B := by
  induction path with
  | base => exact ⟨_,_,_,hp,hq⟩
  | step _ d X test nn pp qq ih =>
    obtain ⟨F,A,B,l,r⟩ := ih
    rcases test with rfl | rfl
    · let T := fun I : Finset P => if d ∈ I then (1 : K) else 0
      exact ⟨_,_,_,restrict l T nn pp,restrict r T nn qq⟩
    · let T := fun I : Finset P => 1 - (if d ∈ I then (1 : K) else 0)
      exact ⟨_,_,_,restrict l T nn pp,restrict r T nn qq⟩

end
end SharpPoset.Restore
