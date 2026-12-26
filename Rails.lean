module

public import SeparatorLift

@[expose] public section

/-! Section 4. The marked chain after removing y. A false tag denotes
the left separator, a true tag the right one. -/
namespace SharpPoset.Separator
open Finset Multi
open scoped Classical
noncomputable section
variable {P : Type} [PartialOrder P] [Fintype P] {y : P} {x z : Without y} {i j : ℕ}

abbrev Tag (i j : ℕ) := {b : Bool // if b then 1 < j else 1 < i}
abbrev Marks (i j : ℕ) := Bool ⊕ Tag i j

def Rail (_ : Regular x.val y z.val i j) := Without y ⊕ Tag i j

variable (reg : Regular x.val y z.val i j)

instance : Fintype (Rail reg) := by unfold Rail; infer_instance

def old (a : Without y) : Rail reg := Sum.inl a
def tag (b : Tag i j) : Rail reg := Sum.inr b

def low (x : Without y) (b : Bool) := if b then y else x.val
def high (z : Without y) (b : Bool) := if b then z.val else y

def rel (a b : Rail reg) : Prop :=
  match (a : Without y ⊕ Tag i j), (b : Without y ⊕ Tag i j) with
  | .inl u, .inl v => u.val ≤ v.val
  | .inl u, .inr k => u.val ≤ low x k.val
  | .inr k, .inl u => high z k.val ≤ u.val
  | .inr k, .inr l => k.val ≤ l.val

include reg in
theorem xy : x.val < y := (reg.left y).mpr le_rfl
include reg in
theorem yz : y < z.val := (reg.right y).mpr le_rfl
include reg in
theorem low_le (k : Bool) : low x k ≤ y := by
  cases k <;> simp [low,(xy reg).le]
include reg in
theorem le_high (k : Bool) : y ≤ high z k := by
  cases k <;> simp [high,(yz reg).le]

instance : PartialOrder (Rail reg) where
  le := rel reg
  le_refl a := by cases a <;> exact le_rfl
  le_trans a b c := by
    cases a <;> cases b <;> cases c <;> simp only [rel] <;> intro h k
    · exact h.trans k
    · exact h.trans k
    · exact h.trans ((low_le reg _).trans ((le_high reg _).trans k))
    · apply h.trans
      revert k
      rename_i u v
      cases u.val <;> cases v.val <;> simp [low,(xy reg).le]
    · exact h.trans k
    · rename_i u v t
      exact (v.property (le_antisymm (k.trans (low_le reg _)) ((le_high reg _).trans h))).elim
    · apply le_trans _ k
      revert h
      rename_i u v t
      cases u.val <;> cases v.val <;> simp [high,(yz reg).le]
    · exact h.trans k
  le_antisymm a b := by
    cases a <;> cases b <;> simp only [rel] <;> intro h k
    · exact congrArg Sum.inl (Subtype.ext (le_antisymm h k))
    · rename_i u v
      exact (u.property (le_antisymm (h.trans (low_le reg _)) ((le_high reg _).trans k))).elim
    · rename_i u v
      exact (v.property (le_antisymm (k.trans (low_le reg _)) ((le_high reg _).trans h))).elim
    · exact congrArg Sum.inr (Subtype.ext (le_antisymm h k))

def mark : Marks i j → Rail reg
  | .inl false => old reg x
  | .inl true => old reg z
  | .inr b => tag reg b


theorem old_lt (u v : Without y) : old reg u < old reg v ↔ u.val < v.val := by
  rw [lt_iff_le_not_ge,lt_iff_le_not_ge]
  rfl

theorem old_tag (u : Without y) (k : Tag i j) :
    old reg u < tag reg k ↔ u.val ≤ low x k.val :=
  ⟨fun h => h.le,fun h => lt_of_le_of_ne h (by intro e; cases e)⟩

theorem tag_old (k : Tag i j) (u : Without y) :
    tag reg k < old reg u ↔ high z k.val ≤ u.val :=
  ⟨fun h => h.le,fun h => lt_of_le_of_ne h (by intro e; cases e)⟩

theorem above (m : Marks i j) (u : Without y) (h : mark reg m < old reg u) : y ≤ u.val := by
  rcases m with (_|_)|k
  · exact (reg.left _).mp ((old_lt reg _ _).mp h)
  · exact (yz reg).le.trans ((old_lt reg _ _).mp h).le
  exact (le_high reg _).trans ((tag_old reg _ _).mp h)

theorem below (m : Marks i j) (u : Without y) (h : old reg u < mark reg m) : u.val ≤ y := by
  rcases m with (_|_)|k
  · exact ((old_lt reg _ _).mp h).le.trans (xy reg).le
  · exact (reg.right _).mp ((old_lt reg _ _).mp h)
  exact ((old_tag reg _ _).mp h).trans (low_le reg _)

theorem loose : SharpPoset.Commute.Loose (Set.range (mark reg)) := by
  rintro _ ⟨m,rfl⟩ _ ⟨n,rfl⟩ c h l
  cases c with
  | inl u => exact (u.property (le_antisymm (below reg n u l) (above reg m u h))).elim
  | inr k => exact ⟨.inr k,rfl⟩

def extra (n : ℕ) := if 1 < n then 1 else 0

def ranks (p : ℕ) : Marks i j → ℕ
  | .inl false => p
  | .inl true => p + i + j + extra i + extra j
  | .inr k => if k.val then p + i + extra i + 1 else p + i

theorem ranks_next (p : ℕ) :
    (ranks (i := i) (j := j) (p+1)) = fun m => ranks p m + 1 := by
  funext m
  rcases m with (_|_)|⟨(_|_),h⟩ <;> simp [ranks] <;> omega

theorem ranks_gap (hi : 0 < i) (hj : 0 < j) (p : ℕ) (m n : Marks i j) :
    m = n ∨ ranks p m + 1 < ranks p n ∨ ranks p n + 1 < ranks p m := by
  rcases m with (_|_)|⟨(_|_),hm⟩ <;> rcases n with (_|_)|⟨(_|_),hn⟩ <;>
    simp [ranks,extra] <;> (try have h := hm; simp at h) <;> (try have g := hn; simp at g) <;> (try split_ifs) <;> omega

theorem ranks_inj (hi : 0 < i) (hj : 0 < j) (p : ℕ) :
    Function.Injective (ranks (i := i) (j := j) p) := by
  intro m n e
  rcases ranks_gap hi hj p m n with h|h|h
  · exact h
  all_goals omega

theorem spaced (hi : 0 < i) (hj : 0 < j) (p : ℕ) (m n : Marks i j) :
    ranks p m + 1 ≠ ranks p n := by
  rcases ranks_gap hi hj p m n with h|h|h
  · subst n; omega
  all_goals omega

theorem ordered (hi : 0 < i) (hj : 0 < j) (p : ℕ) :
    Ordered (mark reg) (ranks p) := by
  intro m n lt
  have xz := (xy reg).trans (yz reg)
  rcases m with (_|_)|⟨(_|_),hm⟩ <;> rcases n with (_|_)|⟨(_|_),hn⟩ <;>
    simp [ranks,extra] at lt <;> try contradiction
  all_goals try solve | split_ifs at lt <;> omega
  all_goals first
    | exact (old_lt reg _ _).mpr xz
    | apply (old_tag reg _ _).mpr; simp [low,(xy reg).le]
    | apply (tag_old reg _ _).mpr; simp [high,(yz reg).le]
    | exact lt_of_le_of_ne (show false ≤ true by decide) (by intro e; cases e)

end
end SharpPoset.Separator
