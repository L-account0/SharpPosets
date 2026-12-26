module

public import Insert

@[expose] public section

/-! Section 2. Count the two possible gaps for inserting a letter
constrained only by the outer marks. -/
namespace SharpPoset
open Finset
open scoped Classical
noncomputable section
variable {P : Type} [PartialOrder P] [Fintype P] {c : P}
  {x y z : Without c} {i j : ℕ}

abbrev Part (c : P) (x y z : Without c) (i j : ℕ) (left : Bool) :=
  {f : GapWords x.val y.val z.val (i+1) (j+1) //
    if left then pos f.val c < pos f.val y else ¬ pos f.val c < pos f.val y}

abbrev Source (x y z : Without c) (i j : ℕ) (left : Bool) :=
  GapWords x y z (if left then i else i+1) (if left then j+1 else j) ×
    Fin (if left then i else j)

variable {left : Bool}

def anchorSlot (p : Source x y z i j left) :=
  (if left then pos p.1.val x else pos p.1.val y) + 1 + p.2.val

theorem slot_ok (h : Between x z) (p : Source x y z i j left) :
    Legal p.1.val (anchorSlot p) := by
  have hg := p.1.property
  have hk := p.2.isLt
  apply slot_legal h <;> cases left <;>
    simp only [gaps,rank_pos,anchorSlot,Bool.false_eq_true,ite_false,ite_true] at * <;> omega

theorem bump_cases (s n : ℕ) : (n < s ∧ bump s n = n) ∨ (s ≤ n ∧ bump s n = n+1) := by
  unfold bump
  split <;> omega

theorem shrink_cases (s n : ℕ) :
    (n < s ∧ shrink s n = n) ∨ (s ≤ n ∧ shrink s n = n-1) := by
  unfold shrink
  split <;> omega

def fill (h : Between x z) (p : Source x y z i j left) : Part c x y z i j left := by
  let f := putWord p.1.val _ (slot_ok h p)
  have hg := p.1.property
  have hk := p.2.isLt
  have ex := bump_cases (anchorSlot p) (pos p.1.val x)
  have ey := bump_cases (anchorSlot p) (pos p.1.val y)
  have ez := bump_cases (anchorSlot p) (pos p.1.val z)
  refine ⟨⟨f,?_⟩,?_⟩
  · cases left <;> simp only [gaps,rank_pos,f,put_other,anchorSlot,
      Bool.false_eq_true,ite_false,ite_true] at * <;> omega
  · change if left then pos f c < pos f y else ¬ pos f c < pos f y
    cases left <;> simp only [gaps,rank_pos,f,put_other,put_self,anchorSlot,
      Bool.false_eq_true,ite_false,ite_true] at * <;> omega

def offset (f : Part c x y z i j left) :=
  if left then pos f.val.val x else pos f.val.val y

theorem recover_bounds (h : Between x z) (f : Part c x y z i j left) :
    gaps x y z (if left then i else i+1) (if left then j+1 else j)
      (eraseWord c f.val.val) ∧
    offset f < pos f.val.val c ∧
    pos f.val.val c < offset f + 1 + (if left then i else j) := by
  have lo := pos_lt f.val.val ((h.lower x).mpr le_rfl)
  have hi := pos_lt f.val.val ((h.upper z).mpr le_rfl)
  have ne := other_pos f.val.val y
  have hg := f.val.property
  have side := f.property
  have ex := shrink_cases (pos f.val.val c) (pos f.val.val x)
  have ey := shrink_cases (pos f.val.val c) (pos f.val.val y)
  have ez := shrink_cases (pos f.val.val c) (pos f.val.val z)
  cases left <;> simp only [gaps,rank_pos,offset,erase_pos,
    Bool.false_eq_true,ite_false,ite_true] at * <;> omega

def recover (h : Between x z) (f : Part c x y z i j left) : Source x y z i j left :=
  (⟨eraseWord c f.val.val,(recover_bounds h f).1⟩,
    ⟨pos f.val.val c - (offset f + 1),by
      have := (recover_bounds h f).2
      omega⟩)

theorem recover_fill (h : Between x z) (p : Source x y z i j left) :
    recover h (fill h p) = p := by
  apply Prod.ext
  · exact Subtype.ext (erase_put (slot_ok h p))
  apply Fin.ext
  change pos (putWord _ _ (slot_ok h p)) c - (offset (fill h p)+1) = p.2.val
  rw [put_self]
  have e : (fill h p).val.val = putWord _ _ (slot_ok h p) := rfl
  unfold offset
  rw [e,put_other,put_other]
  have ex := bump_cases (anchorSlot p) (pos p.1.val x)
  have ey := bump_cases (anchorSlot p) (pos p.1.val y)
  cases left <;> simp only [anchorSlot,Bool.false_eq_true,ite_false,ite_true] at * <;> omega

theorem fill_recover (h : Between x z) (f : Part c x y z i j left) :
    fill h (recover h f) = f := by
  have he : anchorSlot (recover h f) = pos f.val.val c := by
    have lo := (recover_bounds h f).2.1
    change (if left then pos (eraseWord c f.val.val) x else pos (eraseWord c f.val.val) y)
      + 1 + (pos f.val.val c - (offset f + 1)) = _
    have ex := shrink_cases (pos f.val.val c) (pos f.val.val x)
    have ey := shrink_cases (pos f.val.val c) (pos f.val.val y)
    cases left <;> simp only [offset,erase_pos,Bool.false_eq_true,ite_false,ite_true] at * <;> omega
  have eq (n : ℕ) (hn : n = pos f.val.val c) (ok : Legal (eraseWord c f.val.val) n) :
      putWord (eraseWord c f.val.val) n ok = f.val.val := by
    subst n
    exact put_erase _ _
  exact Subtype.ext (Subtype.ext (eq _ he (slot_ok h (recover h f))))

def partEquiv (h : Between x z) (y : Without c) (i j : ℕ) (left : Bool) :
    Source x y z i j left ≃ Part c x y z i j left :=
  ⟨fill h,recover h,recover_fill h,fill_recover h⟩

def count (a b d : P) (r t : ℕ) := Fintype.card (GapWords a b d r t)

theorem outer_count (h : Between x z) (y : Without c) (i j : ℕ) :
    count x.val y.val z.val (i+1) (j+1) =
      count x y z i (j+1) * i + count x y z (i+1) j * j := by
  let G := GapWords x.val y.val z.val (i+1) (j+1)
  let E := fun f : G => pos f.val c < pos f.val y
  have split : Fintype.card (Part c x y z i j true) +
      Fintype.card (Part c x y z i j false) = Fintype.card G := by
    simp only [Part,ite_true,Bool.false_eq_true,ite_false]
    rw [Fintype.card_subtype E,Fintype.card_subtype (fun a => ¬ E a),
      card_filter_add_card_filter_not,card_univ]
  rw [← Fintype.card_congr (partEquiv h y i j true),
      ← Fintype.card_congr (partEquiv h y i j false)] at split
  simp only [Source,Fintype.card_prod,Fintype.card_fin,ite_true,Bool.false_eq_true,ite_false] at split
  exact split.symm

theorem count_relabel {Q : Type} [PartialOrder Q] [Fintype Q] (e : P ≃ Q)
    (ord : ∀ u v, e u < e v ↔ u < v) (a b d : P) (i j : ℕ) :
    count (e a) (e b) (e d) i j = count a b d i j := by
  have mono : StrictMono e := fun u v h => (ord u v).mpr h
  have rev : StrictMono e.symm := by
    intro u v h
    apply (ord _ _).mp
    simpa using h
  apply Fintype.card_congr
  apply (relabelEquiv e mono rev).subtypeEquiv
  intro f
  change gaps _ _ _ _ _ f ↔ gaps a b d i j (relabel e mono f)
  simp only [gaps,rank_pos,relabel_pos]

theorem extended_count {a d : P} (h : a < d) (b : P) (i j : ℕ) :
    count (Extended.old h a) (Extended.old h b) (Extended.old h d) (i+1) (j+1) =
      count a b d i (j+1) * i + count a b d (i+1) j * j := by
  have eq := outer_count (Extended.between h) (Extended.lift h b) i j
  have old := count_relabel (Extended.oldEquiv h)
    (fun _ _ => by rw [lt_iff_le_not_ge,lt_iff_le_not_ge]; rfl) a b d
  exact eq.trans (congrArg₂ (· + ·) (congrArg (· * i) (old i (j+1)))
    (congrArg (· * j) (old (i+1) j)))

theorem unit_table {K : Type} [Field K] (a b d : P) (i j : ℕ) :
    table a b d (fun _ => (1 : K)) i j = (count a b d i j : K) := by
  rw [table_gap]
  simp [count]

/-- The original chain together with u below every point except x. -/
def Fork (n : ℕ) := Option (Fin (n+1))

namespace Fork
variable {n : ℕ}
instance : Fintype (Fork n) := by unfold Fork; infer_instance

def main (v : Fin (n+1)) : Fork n := some v
def extra (n : ℕ) : Fork n := none
def start (n : ℕ) := main (0 : Fin (n+1))

def rel (a b : Fork n) : Prop :=
  match (a : Option (Fin (n+1))), (b : Option (Fin (n+1))) with
  | none,none => True
  | none,some v => 0 < v.val
  | some _,none => False
  | some v,some w => v ≤ w

instance : PartialOrder (Fork n) where
  le := rel
  le_refl a := by cases a <;> simp [rel]
  le_trans a b c := by
    cases a <;> cases b <;> cases c <;> simp only [rel] <;> intros <;> first | trivial | omega
  le_antisymm a b := by
    cases a <;> cases b <;> simp only [rel] <;> intros <;> first | rfl | contradiction | exact congrArg some (by omega)

theorem size (n : ℕ) : Fintype.card (Fork n) = n+2 := by
  unfold Fork
  rw [Fintype.card_option,Fintype.card_fin]

theorem main_lt (v w : Fin (n+1)) : main v < main w ↔ v < w := by
  rw [lt_iff_le_not_ge,lt_iff_le_not_ge]
  rfl

theorem extra_lt (v : Fin (n+1)) (h : 0 < v.val) : extra n < main v := by
  rw [lt_iff_le_not_ge]
  exact ⟨h,fun e => e⟩

def index (b : Bool) (a : Fork n) : ℕ :=
  match (a : Option (Fin (n+1))) with
  | none => if b then 0 else 1
  | some v => if v.val = 0 then (if b then 1 else 0) else v.val+1

def exampleWord (n : ℕ) (b : Bool) : Word (Fork n) := by
  have bound (a : Fork n) : index b a < Fintype.card (Fork n) := by
    rw [size]
    cases a <;> cases b <;> simp [index] <;> split_ifs <;> omega
  refine ⟨fun a => ⟨_,bound a⟩,?_,?_⟩
  · intro a d eq
    have e : index b a = index b d := congrArg Fin.val eq
    cases a <;> cases d <;> cases b <;> simp only [index,ite_true,Bool.false_eq_true,ite_false] at e <;> first | rfl | (split_ifs at e <;> first | omega | exact congrArg some (by omega))
  intro a d lt
  change index b a < index b d
  rw [lt_iff_le_not_ge] at lt
  change rel a d ∧ ¬ rel d a at lt
  cases a <;> cases d <;> cases b <;> simp only [rel,index,Bool.false_eq_true,ite_false,ite_true] at lt ⊢ <;> first | exact False.elim lt.1 | exact (lt.2 lt.1).elim | contradiction | (split_ifs <;> try omega)

theorem main_pos (f : Word (Fork n)) (v : Fin (n+1)) (hv : 0 < v.val) :
    pos f (main v) = v.val + 1 := by
  have low (k : ℕ) (hk : 0 < k) (hn : k < n+1) :
      k+1 ≤ pos f (main ⟨k,hn⟩) := by
    induction k, hk using Nat.le_induction with
    | base =>
      have h₁ := pos_lt f ((main_lt 0 ⟨1,hn⟩).mpr (show (0 : ℕ) < 1 from Nat.zero_lt_one))
      have h₂ := pos_lt f (extra_lt ⟨1,hn⟩ (Nat.zero_lt_one))
      have ne : pos f (main 0) ≠ pos f (extra n) := by
        intro e
        have bad : some (0 : Fin (n+1)) = none := pos_inj f e
        cases bad
      change 2 ≤ pos f (main ⟨1,hn⟩)
      omega
    | succ k _ ih =>
      have h : k < n+1 := by omega
      have := pos_lt f ((main_lt ⟨k,h⟩ ⟨k+1,hn⟩).mpr (by exact Nat.lt_succ_self k))
      have := ih h
      omega
  have upper (k : ℕ) (hk : k < n+1) : pos f (main ⟨k,hk⟩) ≤ k+1 := by
    by_contra! bad
    have more (t : ℕ) (ht : k ≤ t) (hn : t < n+1) : t+1 < pos f (main ⟨t,hn⟩) := by
      induction t, ht using Nat.le_induction with
      | base => exact bad
      | succ t _ ih =>
        have h : t < n+1 := by omega
        have := pos_lt f ((main_lt ⟨t,h⟩ ⟨t+1,hn⟩).mpr (Nat.lt_succ_self t))
        have := ih h
        omega
    have h := more n (by omega) (Nat.lt_succ_self n)
    have e := pos_bound f (main ⟨n,Nat.lt_succ_self n⟩)
    rw [size] at e
    omega
  exact le_antisymm (upper v.val v.isLt) (low v.val hv v.isLt)

theorem two_words (hn : 0 < n) (f : Word (Fork n)) :
    ∃ b, f = exampleWord n b := by
  let v : Fin (n+1) := ⟨1,by omega⟩
  have ev : pos f (main v) = 2 := main_pos f v Nat.zero_lt_one
  have hu := pos_lt f (extra_lt v Nat.zero_lt_one)
  have hx := pos_lt f ((main_lt 0 v).mpr (show (0 : ℕ) < 1 from Nat.zero_lt_one))
  have ne : pos f (main 0) ≠ pos f (extra n) := by
    intro e
    have bad : some (0 : Fin (n+1)) = none := pos_inj f e
    cases bad
  have cases01 : ∃ b : Bool, pos f (main 0) = (if b then 1 else 0) ∧
      pos f (extra n) = (if b then 0 else 1) := by
    by_cases h : pos f (main 0) = 0
    · exact ⟨false, h,show pos f (extra n) = 1 by omega⟩
    exact ⟨true,show pos f (main 0) = 1 by omega,show pos f (extra n) = 0 by omega⟩
  obtain ⟨b,h₁,h₂⟩ := cases01
  refine ⟨b,Subtype.ext ?_⟩
  funext a
  apply Fin.ext
  change pos f a = index b a
  cases a with
  | none => exact h₂
  | some w =>
    by_cases h : w.val = 0
    · have eq : w = 0 := Fin.ext h
      subst w
      exact h₁
    change pos f (main w) = if w.val = 0 then _ else _
    rw [ite_eq_right h, main_pos f w (by omega)]

def middle (k l : ℕ) := main (n := k+l) ⟨k,by omega⟩
def last (n : ℕ) := main (n := n) ⟨n,by omega⟩

theorem base_gaps (k l : ℕ) (hk : 0 < k) (b : Bool) (i j : ℕ) :
    gaps (start (k+l)) (middle k l) (last (k+l)) i j (exampleWord (k+l) b) ↔
      i = (if b then k else k+1) ∧ j = l := by
  simp only [gaps,rank_pos]
  have hx : pos (exampleWord (k+l) b) (start (k+l)) = if b then 1 else 0 := rfl
  have hy : pos (exampleWord (k+l) b) (middle k l) = k+1 := by
    change (if k = 0 then _ else k+1) = _
    rw [ite_eq_right hk.ne']
  have hz : pos (exampleWord (k+l) b) (last (k+l)) = k+l+1 := by
    change (if k+l = 0 then _ else k+l+1) = _
    rw [ite_eq_right (by omega)]
  rw [hx,hy,hz]
  cases b <;> simp <;> omega

theorem base_count (k l : ℕ) (hk : 0 < k) (i j : ℕ) :
    count (start (k+l)) (middle k l) (last (k+l)) i j =
      if (i = k ∨ i = k+1) ∧ j = l then 1 else 0 := by
  unfold count
  split
  · next h =>
    obtain ⟨b,hb⟩ : ∃ b : Bool, i = (if b then k else k+1) := by
      rcases h.1 with e|e
      · exact ⟨true,e⟩
      exact ⟨false,e⟩
    apply Fintype.card_eq_one_iff.mpr
    refine ⟨⟨exampleWord _ b,(base_gaps k l hk b i j).mpr ⟨hb,h.2⟩⟩,?_⟩
    rintro ⟨f,hf⟩
    obtain ⟨d,rfl⟩ := two_words (by omega) f
    have hd := ((base_gaps k l hk d i j).mp hf).1
    have e : d = b := by cases d <;> cases b <;> simp at * <;> omega
    subst d
    rfl
  · next h =>
    apply Fintype.card_eq_zero_iff.mpr
    constructor
    rintro ⟨f,hf⟩
    obtain ⟨b,rfl⟩ := two_words (by omega) f
    have hb := (base_gaps k l hk b i j).mp hf
    exact h ⟨by cases b <;> simp at hb <;> omega,hb.2⟩

theorem ends (n : ℕ) (hn : 0 < n) : start n < last n :=
  (main_lt _ _).mpr hn

end Fork

def WidthTwo (P : Type) [PartialOrder P] : Prop :=
  (∃ color : P → Bool, ∀ a b, color a = color b → a ≤ b ∨ b ≤ a) ∧
  ∃ a b : P, ¬ a ≤ b ∧ ¬ b ≤ a

namespace Fork
variable {n : ℕ}

def color (hn : 0 < n) (a : Extended (ends n hn)) : Bool :=
  match (a : Option (Fork n)) with
  | none => true
  | some none => false
  | some (some v) => decide (v.val = 0)

theorem fork_le (a b : Fork n) : a ≤ b ↔ rel a b := Iff.rfl
theorem width (hn : 0 < n) : WidthTwo (Extended (ends n hn)) := by
  refine ⟨⟨color hn,?_⟩,Extended.old (ends n hn) (start n),
    Extended.old (ends n hn) (extra n),fun h => h,fun h => Nat.lt_irrefl 0 h⟩
  rintro (_|(_|v)) (_|(_|w)) h <;>
    change Extended.rel _ _ _ ∨ Extended.rel _ _ _ <;>
    simp only [color,Extended.rel,start,last,main] at * <;> first | trivial | (simp at h; done) | skip
  · right
    change w ≤ 0
    simp at h
    exact le_of_eq h
  · left; exact le_rfl
  · left
    change 0 < w.val
    simp at h
    exact Nat.pos_of_ne_zero (fun e => h (Fin.ext e))
  · left
    change v ≤ 0
    simp at h
    exact le_of_eq h
  · right
    change 0 < v.val
    simp at h
    exact Nat.pos_of_ne_zero (fun e => h (Fin.ext e))
  · exact le_total v w

variable (k l : ℕ) (hk : 0 < k)

theorem witness (r s : ℕ) (hr : 0 < r) : start (r+s) < last (r+s) := ends _ (hr.trans_le (Nat.le_add_right _ _))

abbrev X := Extended.old (witness k l hk) (start (k+l))
abbrev Y := Extended.old (witness k l hk) (middle k l)
abbrev Z := Extended.old (witness k l hk) (last (k+l))

theorem entries (hl : 0 < l) :
    let F := count (X k l hk) (Y k l hk) (Z k l hk)
    F (k+2) l = k+1 ∧ F k (l+1) = l ∧ F (k+1) l = k ∧ F (k+1) (l+1) = l := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  dsimp only [X,Y,Z]
  simp only [Nat.succ_eq_add_one,extended_count,base_count _ _ (show 0 < m+1 by omega)]
  simp only [or_true,true_or,and_true,true_and,ite_true]
  split_ifs <;> omega

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem optimal_first (hl : 0 < l) (m : K) :
    let F := table (X k l hk) (Y k l hk) (Z k l hk) (fun _ => (1 : K))
    F (k+2) l * F k (l+1) ≤ m * F (k+1) l * F (k+1) (l+1) ↔
      ((k : K)+1)/k ≤ m := by
  obtain ⟨a,b,c,d⟩ := entries k l hk hl
  apply SharpRatio.multiplier_iff _ _ _ hk hl <;>
    simp only [unit_table,a,b,c,d,Nat.cast_add,Nat.cast_one]

theorem optimal_second (hl : 0 < l) (m : K) :
    let F := table (OrderDual.toDual (Z k l hk)) (OrderDual.toDual (Y k l hk))
      (OrderDual.toDual (X k l hk)) (fun _ => (1 : K))
    F l (k+2) * F (l+1) k ≤ m * F l (k+1) * F (l+1) (k+1) ↔
      ((k : K)+1)/k ≤ m := by
  have dual (r t : ℕ) :
      table (OrderDual.toDual (Z k l hk)) (OrderDual.toDual (Y k l hk))
        (OrderDual.toDual (X k l hk)) (fun _ => (1 : K)) r t =
      table (X k l hk) (Y k l hk) (Z k l hk) (fun _ => (1 : K)) t r := by
    rw [← suffix_eq_dual]
    rfl
  simp only [dual]
  exact optimal_first k l hk hl m


theorem only_entries (i j : ℕ) (hi : 0 < i) (hj : 0 < j)
    (nz : count (X k l hk) (Y k l hk) (Z k l hk) i j ≠ 0) :
    (i = k+2 ∧ j = l) ∨ (i = k ∧ j = l+1) ∨
    (i = k+1 ∧ j = l) ∨ (i = k+1 ∧ j = l+1) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have e := extended_count (witness k l hk) (middle k l) r s
  rw [base_count k l hk,base_count k l hk] at e
  change count (X k l hk) (Y k l hk) (Z k l hk) (r+1) (s+1) ≠ 0 at nz
  rw [e] at nz
  split_ifs at nz <;> omega

theorem dual_width {A : Type} [PartialOrder A] (h : WidthTwo A) : WidthTwo Aᵒᵈ := by
  obtain ⟨⟨color,chain⟩,u,v,hu,hv⟩ := h
  exact ⟨⟨fun a => color a,fun a b e => (chain a b e).symm⟩,
    OrderDual.toDual u,OrderDual.toDual v,hv,hu⟩

theorem witness_properties (hl : 0 < l) :
    Fintype.card (Extended (witness k l hk)) = k+l+3 ∧
    WidthTwo (Extended (witness k l hk)) ∧
    WidthTwo (Extended (witness k l hk))ᵒᵈ ∧
    X k l hk < Y k l hk ∧ Y k l hk < Z k l hk := by
  have wd : WidthTwo (Extended (witness k l hk)) := width (n := k+l) (by omega)
  refine ⟨?_,wd,dual_width wd,?_,?_⟩
  · change Fintype.card (Option (Fork (k+l))) = _
    rw [Fintype.card_option,size]
  · rw [lt_iff_le_not_ge]
    change start (k+l) ≤ middle k l ∧ ¬ middle k l ≤ start (k+l)
    exact lt_iff_le_not_ge.mp ((main_lt _ _).mpr hk)
  · rw [lt_iff_le_not_ge]
    change middle k l ≤ last (k+l) ∧ ¬ last (k+l) ≤ middle k l
    apply lt_iff_le_not_ge.mp
    exact (main_lt _ _).mpr (show k < k+l by omega)

end Fork
end
end SharpPoset
