module

public import Mathlib.Data.Set.Insert

@[expose] public section

/- At a given mark let S be the lower prefix and insert v S the upper
prefix.  Legal moves remove a member and insert a nonmember. The rate
argument is in JointRates.lean. No ordering assumption is needed here. -/
namespace PrefixMoves
variable {α : Type*} {S : Set α} {a b v t : α}

def move (S : Set α) (a b : α) : Set α := insert b (S \ {a})

def oneMore (L U : Set α) : Prop := ∃ d, d ∉ L ∧ U = insert d L

theorem unchanged (hv : v ∉ S) : oneMore S (insert v S) :=
  ⟨v, hv, rfl⟩

-- Same last and first letters, both moves accepted.
theorem matched (hv : v ∉ S) (ha : a ∈ S) (hb : b ∉ insert v S) :
    oneMore (move S a b) (move (insert v S) a b) := by
  simp only [Set.mem_insert_iff] at hb
  refine ⟨v, ?_, ?_⟩
  · simp [move]
    grind
  · ext x
    simp [move]
    grind

-- Only last letters differ. The upper move removes v.
theorem lastDiff (hv : v ∉ S) (ha : a ∈ S) (hb : b ∉ insert v S) :
    oneMore (move S a b) (move (insert v S) v b) := by
  simp only [Set.mem_insert_iff] at hb
  refine ⟨a, ?_, ?_⟩
  · simp [move]
    grind
  · ext x
    simp [move]
    grind

-- Only first letters differ. The lower move inserts v.
theorem firstDiff (hv : v ∉ S) (ha : a ∈ S) (ht : t ∉ insert v S) :
    oneMore (move S a v) (move (insert v S) a t) := by
  simp only [Set.mem_insert_iff] at ht
  refine ⟨t, ?_, ?_⟩
  · simp [move]
    grind
  · ext x
    simp [move]
    grind

-- These are the two possible unilateral moves in all cases.
theorem lowerOnly (hv : v ∉ S) (ha : a ∈ S) :
    oneMore (move S a v) (insert v S) := by
  refine ⟨a, ?_, ?_⟩
  · simp [move]
    grind
  · ext x
    simp [move]
    grind

theorem upperOnly (hv : v ∉ S) (ht : t ∉ insert v S) :
    oneMore S (move (insert v S) v t) := by
  simp only [Set.mem_insert_iff] at ht
  refine ⟨t, by grind, ?_⟩
  ext x
  simp [move]
  grind

-- If both pairs differ, the simultaneous jump actually loses nesting.
theorem bothDiffer (hv : v ∉ S) (ha : a ∈ S) (ht : t ∉ insert v S) :
    oneMore (move S a v) (insert v S) ∧
    oneMore S (move (insert v S) v t) ∧
    ¬ (move S a v ⊆ move (insert v S) v t) := by
  refine ⟨lowerOnly hv ha, upperOnly hv ht, ?_⟩
  intro h
  have hmem := h (show v ∈ move S a v from Set.mem_insert _ _)
  simp only [Set.mem_insert_iff] at ht
  simp [move] at hmem
  grind

end PrefixMoves
