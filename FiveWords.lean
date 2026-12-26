module

public import Mathlib.Data.List.Permutation
public import Mathlib.Data.Fintype.Basic

@[expose] public section

/-!
Section 2 of "Couplings of linear extensions and sharp cross-product inequalities for finite posets".
Filtering all permutations by the strict order P gives the witness.
The integers from zero through four serve as labels.
-/

namespace FiveWords

abbrev Label := Fin 5
abbrev Word := List Label
abbrev x : Label := 0
abbrev y : Label := 1
abbrev z : Label := 2
abbrev u : Label := 3
abbrev d : Label := 4

def labels : Word := [x,y,z,u,d]

-- The five generating comparisons and their two transitive consequences.
def pairs : List (Label × Label) :=
  [(x,y), (y,z), (u,y), (x,d), (d,z), (x,z), (u,z)]

def P (a b : Label) : Prop := (a,b) ∈ pairs
instance : DecidableRel P := fun _ _ => by unfold P; infer_instance

theorem strictOrder :
    (∀ a, ¬ P a a) ∧ (∀ a b c, P a b → P b c → P a c) := by decide +kernel

-- Every transitive relation containing the generators contains P.
theorem generated (R : Label → Label → Prop)
    (t : ∀ a b c, R a b → R b c → R a c)
    (xy : R x y) (yz : R y z) (uy : R u y) (xd : R x d) (dz : R d z) :
    ∀ a b, P a b → R a b := by
  intro a b h
  simp [P, pairs] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  exacts [xy, yz, uy, xd, dz, t _ _ _ xy yz, t _ _ _ uy yz]

-- Witness a two-element antichain and exclude every three-element antichain.
def inc (a b : Label) := a ≠ b ∧ ¬ P a b ∧ ¬ P b a
instance : DecidableRel inc := fun _ _ => by unfold inc; infer_instance

theorem widthTwo : inc u x ∧ (∀ a b c, inc a b → inc a c → ¬ inc b c) := by
  decide +kernel

def enumerate (edges : List (Label × Label)) : List Word :=
  labels.permutations'.filter fun w =>
    edges.all fun e => decide (w.idxOf e.1 < w.idxOf e.2)

def extensions := enumerate pairs
def dual := enumerate (pairs.map Prod.swap)

theorem exhaustive (w : Word) :
    w ∈ extensions ↔ w.Perm labels ∧ ∀ a b, P a b → w.idxOf a < w.idxOf b := by
  simp only [extensions, enumerate, List.mem_filter, List.mem_permutations', List.all_eq_true,
    decide_eq_true_eq, P, Prod.forall]

theorem dualExhaustive (w : Word) :
    w ∈ dual ↔ w.Perm labels ∧ ∀ a b, P a b → w.idxOf b < w.idxOf a := by
  simp only [dual, enumerate, List.mem_filter, List.mem_permutations', List.all_eq_true,
    List.forall_mem_map, decide_eq_true_eq, P, Prod.forall, Prod.swap_prod_mk]

theorem allLabels : labels.Nodup ∧ (∀ a : Label, a ∈ labels) := by decide +kernel

theorem noRepeats (edges : List (Label × Label)) : (enumerate edges).Nodup :=
  ((List.permutations_perm_permutations' labels).nodup_iff.mp
    (List.nodup_permutations labels allLabels.1)).filter _

theorem fiveWords : extensions =
    [[x,u,y,d,z], [u,x,y,d,z], [x,u,d,y,z], [u,x,d,y,z], [x,d,u,y,z]] := by
  decide +kernel

-- Zero-based positions give the same differences as one-based ranks.
def gaps (a b c : Label) (w : Word) : Int × Int :=
  ((w.idxOf b : Int) - w.idxOf a, (w.idxOf c : Int) - w.idxOf b)

theorem gapTable :
    extensions.map (fun w => (gaps x y z w, gaps x z y w)) =
      [((2,2),(4,-2)), ((1,2),(3,-2)), ((3,1),(4,-1)),
       ((2,1),(3,-1)), ((3,1),(4,-1))] := by
  rw [fiveWords]
  decide +kernel

def count (ws : List Word) (a b c : Label) (i j : Int) : Nat :=
  (ws.filter fun w => decide (gaps a b c w = (i,j))).length

def F := count extensions x y z
def G := count extensions x z y
def D := count dual z y x

theorem cpc1Failure :
    F 3 1 * F 1 2 = 2 ∧ F 2 1 * F 2 2 = 1 ∧
    F 3 1 * F 1 2 > F 2 1 * F 2 2 := by
  unfold F
  rw [fiveWords]
  decide +kernel

theorem cpc2DualFailure :
    D 1 3 * D 2 1 = 2 ∧ D 1 2 * D 2 2 = 1 ∧
    D 1 3 * D 2 1 > D 1 2 * D 2 2 := by
  decide +kernel

theorem signedMinor :
    (G 3 (-2), G 3 (-1), G 4 (-2), G 4 (-1)) = (1, 1, 1, 2) ∧
    (G 3 (-2) : Int) * G 4 (-1) - (G 3 (-1) : Int) * G 4 (-2) = 1 := by
  unfold G
  rw [fiveWords]
  decide +kernel

theorem support (i j : Int) (h : F i j ≠ 0) : i + j = 3 ∨ i + j = 4 := by
  by_contra hsum
  apply h
  unfold F count
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro w hw
  simp only [decide_eq_true_eq]
  intro he
  apply hsum
  rw [← show (gaps x y z w).1 = i from congrArg Prod.fst he,
      ← show (gaps x y z w).2 = j from congrArg Prod.snd he]
  simp [fiveWords] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem ordinary (i j : Int) : F i j * F (i+1) (j+1) = 0 := by
  by_cases h : F i j = 0
  · simp [h]
  have h' : F (i+1) (j+1) = 0 := by
    by_contra hn
    have := support i j h
    have := support (i+1) (j+1) hn
    omega
  simp [h']


end FiveWords
