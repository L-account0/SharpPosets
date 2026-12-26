module

public import Stationary
public import Mathlib.Data.Fintype.Option
public import PrefixMoves

@[expose] public section

/-! Section 3. Local legality of the joint jumps at a mark. A null
endpoint represents the adjacent empty block. -/
namespace SharpPoset.Nesting
open PrefixMoves
open scoped Classical
noncomputable section
variable {P : Type} [PartialOrder P]

def Unrelated (a b : P) := ¬ a ≤ b ∧ ¬ b ≤ a
def Accept (w a b : P) := Unrelated a w ∧ Unrelated w b ∧ Unrelated a b

/-- The properties of a prefix needed here are shared by both orders.
If the lower state lacks a newly added maximal point, that point cannot
be a predecessor of the mark or its immediate successor. -/
structure Before (w : P) (S : Set P) : Prop where
  earlier : ∀ a ∈ S, ¬ w ≤ a
  contains : ∀ a, a < w → a ∈ S
  lower : ∀ a ∈ S, ∀ b, b ≤ a → b ∈ S

def Last (S : Set P) : Option P → Prop
  | none => True
  | some a => a ∈ S ∧ ∀ b ∈ S, ¬ a < b

def First (w : P) (S : Set P) : Option P → Prop
  | none => True
  | some b => b ∉ S ∧ b ≠ w ∧ ∀ a, a < b → a ∈ S ∨ a = w

def update (w : P) (S : Set P) : Option P → Option P → Set P
  | some a, some b => if Accept w a b then PrefixMoves.move S a b else S
  | _, _ => S

variable {S : Set P} {w v : P}

theorem extra_free (lo : Before w S) (up : Before w (insert v S)) (hv : v ∉ S) :
    Unrelated v w := by
  have h := up.earlier v (Set.mem_insert _ _)
  exact ⟨fun le => hv (lo.contains _ (lt_of_le_of_ne le (fun e => h e.ge))),h⟩

theorem left_change (lo : Before w S) (up : Before w (insert v S)) (hv : v ∉ S)
    {a b : P} (fb : First w S (some b)) (fb' : First w (insert v S) (some b))
    (ok : Accept w a b) : Accept w v b := by
  have free := extra_free lo up hv
  have ne : v ≠ b := fun e => fb'.1 (e ▸ Set.mem_insert v S)
  refine ⟨free,ok.2.1,?_,fun le => fb'.1 (up.lower v (Set.mem_insert _ _) b le)⟩
  intro le
  rcases fb.2.2 v (lt_of_le_of_ne le ne) with h | h
  · exact hv h
  exact free.1 h.le

theorem right_change (lo : Before w S) (up : Before w (insert v S)) (hv : v ∉ S)
    {a b : P} (la : Last S (some a)) (la' : Last (insert v S) (some a))
    (ok : Accept w a b) : Accept w a v := by
  have free := extra_free lo up hv
  have ne : a ≠ v := fun e => hv (e ▸ la.1)
  exact ⟨ok.1,⟨free.2,free.1⟩,fun le => la'.2 v (Set.mem_insert _ _) (lt_of_le_of_ne le ne),
    fun le => hv (lo.lower a la.1 v le)⟩

theorem can_lower (hv : v ∉ S) {a : Option P} (la : Last S a) :
    oneMore (update w S a (some v)) (insert v S) := by
  cases a with
  | none => exact unchanged hv
  | some a =>
    rw [update]
    split
    · exact lowerOnly hv la.1
    exact unchanged hv

theorem can_upper (hv : v ∉ S) {b : Option P} (fb : First w (insert v S) b) :
    oneMore S (update w (insert v S) (some v) b) := by
  cases b with
  | none => exact unchanged hv
  | some b =>
    rw [update]
    split
    · exact upperOnly hv fb.1
    exact unchanged hv

theorem coupled_moves (lo : Before w S) (up : Before w (insert v S)) (hv : v ∉ S)
    {a b a' b' : Option P} (la : Last S a) (fb : First w S b)
    (la' : Last (insert v S) a') (fb' : First w (insert v S) b')
    (last : a = a' ∨ a' = some v) (first : b = b' ∨ b = some v) :
    oneMore (update w S a b) (update w (insert v S) a' b') ∨
    (oneMore (update w S a b) (insert v S) ∧ oneMore S (update w (insert v S) a' b')) := by
  rcases last with rfl | rfl <;> rcases first with rfl | rfl
  · left
    cases a with
    | none => exact unchanged hv
    | some a =>
      cases b with
      | none => exact unchanged hv
      | some b =>
        rw [update,update]
        split
        · exact matched hv la.1 fb'.1
        exact unchanged hv
  · left
    cases a with
    | none => exact unchanged hv
    | some a =>
      cases b' with
      | none => exact can_lower hv la
      | some t =>
        by_cases h : Accept w a t
        · rw [update,ite_eq_left (right_change lo up hv la la' h),update,ite_eq_left h]
          exact firstDiff hv la.1 fb'.1
        rw [show update w (insert v S) (some a) (some t) = insert v S by rw [update,ite_eq_right h]]
        exact can_lower hv la
  · left
    cases b with
    | none => cases a <;> exact unchanged hv
    | some b =>
      cases a with
      | none => exact can_upper hv fb'
      | some a =>
        by_cases h : Accept w a b
        · rw [update,ite_eq_left h,update,ite_eq_left (left_change lo up hv fb fb' h)]
          exact lastDiff hv la.1 fb'.1
        rw [update,ite_eq_right h]
        exact can_upper hv fb'
  exact .inr ⟨can_lower hv la,can_upper hv fb'⟩


open Chain Finset
variable [Fintype P] {M X Y K : Type} [Fintype M] [Fintype X] [Fintype Y]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]

abbrev Proposal (M P : Type) := M × Option P × Option P

structure Blocks (mark : M → P) (X K : Type) [Fintype X] [Field K] [LinearOrder K] where
  pre : X → M → Set P
  valid : ∀ x m, Before (mark m) (pre x m)
  p : X → M → Option P → K
  q : X → M → Option P → K
  pn : ∀ x m a, 0 ≤ p x m a
  qn : ∀ x m a, 0 ≤ q x m a
  pt : ∀ x m, ∑ a, p x m a = 1
  qt : ∀ x m, ∑ a, q x m a = 1
  last : ∀ x m a, 0 < p x m a → Last (pre x m) a
  first : ∀ x m b, 0 < q x m b → First (mark m) (pre x m) b
  step : X → Proposal M P → X
  here : ∀ x m a b, 0 < p x m a → 0 < q x m b →
    pre (step x (m,a,b)) m = update (mark m) (pre x m) a b
  away : ∀ x m a b, 0 < p x m a → 0 < q x m b →
    ∀ n, n ≠ m → pre (step x (m,a,b)) n = pre x n

variable {mark : M → P} (A : Blocks mark X K) (B : Blocks mark Y K)

def intensity (x : X) (α : Proposal M P) := A.p x α.1 α.2.1 * A.q x α.1 α.2.2

def Nested (x : X) (y : Y) := ∀ m, oneMore (A.pre x m) (B.pre y m)

def ComparableEnds := ∀ x y, Nested A B x y → ∀ m v, v ∉ A.pre x m →
    B.pre y m = insert v (A.pre x m) →
    (∀ a, a ≠ some v → B.p y m a ≤ A.p x m a) ∧
    (∀ b, b ≠ some v → A.q x m b ≤ B.q y m b)

theorem block_coupling (w : X → K) (z : Y → K)
    (lower : Equilibrium A.step (intensity A) w) (upper : Equilibrium B.step (intensity B) z)
    (start : ∃ x y, Nested A B x y) (ends : ComparableEnds A B) :
    ∃ π : X → Y → K, (∀ x y, 0 ≤ π x y) ∧ (∀ x, ∑ y, π x y = w x) ∧
      (∀ y, ∑ x, π x y = z y) ∧ (∀ x y, 0 < π x y → Nested A B x y) := by
  apply marked_coupling _ _ _ _ _ _ lower upper _ start
  intro x y nest m
  obtain ⟨v,hv,eq⟩ := nest m
  obtain ⟨lp,rq⟩ := ends x y nest m v hv eq
  obtain ⟨e⟩ := endpoint_proposals _ _ _ _ (some v)
    (A.pn x m) (A.qn x m) (B.pn y m) (B.qn y m)
    ((A.pt x m).trans (B.pt y m).symm) ((A.qt x m).trans (B.qt y m).symm) lp rq
  refine ⟨⟨e.mass,e.nn,e.row,e.col,?_⟩⟩
  rintro ⟨a,b⟩ ⟨c,d⟩ pos
  have l : 0 < A.p x m a * A.q x m b := by
    rw [← show ∑ j, e.mass (a,b) j = A.p x m a * A.q x m b from e.row _]
    exact sum_pos' (fun j _ => e.nn _ j) ⟨_,mem_univ _,pos⟩
  have u : 0 < B.p y m c * B.q y m d := by
    rw [← show ∑ i, e.mass i (c,d) = B.p y m c * B.q y m d from e.col _]
    exact sum_pos' (fun i _ => e.nn i _) ⟨_,mem_univ _,pos⟩
  have ha := pos_of_mul_pos_left l (A.qn _ _ _)
  have hb := pos_of_mul_pos_right l (A.pn _ _ _)
  have hc := pos_of_mul_pos_left u (B.qn _ _ _)
  have hd := pos_of_mul_pos_right u (B.pn _ _ _)
  have legal := e.legal _ _ pos
  have up := B.valid y m
  have last := B.last y m c hc
  have first := B.first y m d hd
  rw [eq] at up last first
  have localStep := coupled_moves (A.valid x m) up hv (A.last x m a ha) (A.first x m b hb)
    last first legal.1 legal.2
  rcases localStep with both | ⟨left,right⟩
  · left
    intro n
    by_cases h : n = m
    · subst n
      rw [A.here _ _ _ _ ha hb,B.here _ _ _ _ hc hd,eq]
      exact both
    rw [A.away _ _ _ _ ha hb n h,B.away _ _ _ _ hc hd n h]
    exact nest n
  right
  constructor
  · intro n
    by_cases h : n = m
    · subst n
      rw [A.here _ _ _ _ ha hb,eq]
      exact left
    rw [A.away _ _ _ _ ha hb n h]
    exact nest n
  intro n
  by_cases h : n = m
  · subst n
    rw [B.here _ _ _ _ hc hd,eq]
    exact right
  rw [B.away _ _ _ _ hc hd n h]
  exact nest n

end
end SharpPoset.Nesting
