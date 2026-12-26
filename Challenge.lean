module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.Archimedean.Basic

@[expose] public section
namespace Diagonal
open Finset
variable {K S : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype S]

structure Edge (p q : S → K) (R : S → S → Prop) where
  mass : S → S → K
  nn : ∀ x y, 0 ≤ mass x y
  row : ∀ x, ∑ y, mass x y = p x
  col : ∀ y, ∑ x, mass x y = q y
  legal : ∀ x y, 0 < mass x y → R x y
end Diagonal

namespace SharpPoset
open Finset
open scoped Classical
noncomputable section
variable {P K : Type} [PartialOrder P] [Fintype P]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def Word (P : Type) [PartialOrder P] [Fintype P] :=
  {f : P → Fin (Fintype.card P) // Function.Injective f ∧ StrictMono f}

instance : Fintype (Word P) := by unfold Word; infer_instance

def earlier (f : Word P) (y : P) : Finset P := univ.filter fun a => f.val a < f.val y
def rank (f : Word P) (y : P) := 1 + (earlier f y).card
def preds (y : P) : Finset P := univ.filter fun a => a < y
def cut (y : P) (f : Word P) := earlier f y \ preds y
variable (x y z : P) (w : ℤ → K)

def gaps (i j : ℕ) (f : Word P) : Prop :=
  rank f y = rank f x + i ∧ rank f z = rank f y + j

def weight (i j : ℕ) (f : Word P) : K :=
  if gaps x y z i j f then w ((rank f x : ℤ) - 1) else 0

def table (i j : ℕ) := ∑ f, weight x y z w i j f
def law (i j : ℕ) (f : Word P) := weight x y z w i j f / table x y z w i j
def move (a b : Word P) := cut y a ⊆ cut y b ∧ (cut y b \ cut y a).card ≤ 1

/-- Theorem 1 as a proposition. The weight and the poset are fixed. -/
def Adjacent : Prop :=
  ∀ i j : ℕ, 0 < i → 0 < j →
    0 < table x y z w i (j+1) → 0 < table x y z w (i+1) j →
    Nonempty (Diagonal.Edge (law x y z w i (j+1)) (law x y z w (i+1) j) (move y))
def suffixTable (i j : ℕ) : K :=
  ∑ f : Word P, if gaps x y z i j f then w ((Fintype.card P : ℤ) - rank f z) else 0
def First (F : ℕ → ℕ → K) (k l : ℕ) : Prop :=
  F (k+2) l * F k (l+1) ≤ ((k : K)+1) / k * F (k+1) l * F (k+1) (l+1)

def Second (F : ℕ → ℕ → K) (k l : ℕ) : Prop :=
  F k (l+2) * F (k+1) l ≤ ((l : K)+1) / l * F k (l+1) * F (k+1) (l+1)

def LogConcave (g : ℤ → K) := ∀ a, g (a-1) * g (a+1) ≤ g a ^ 2
def IntervalSupport (g : ℤ → K) :=
  ∀ a b c : ℤ, a ≤ b → b ≤ c → 0 < g a → 0 < g c → 0 < g b

end
variable {K P : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K]
  [PartialOrder P] [Fintype P] {w : ℤ → K}

theorem paper (x y z : P) (nn : ∀ a, 0 ≤ w a) (lc : LogConcave w)
    (supp : IntervalSupport w) :
    Adjacent x y z w ∧
    (∀ i j, 0 < i → 0 < j → First (table x y z w) i j) ∧
    (∀ i j, 0 < i → 0 < j → Second (suffixTable x y z w) i j) := by sorry
end SharpPoset
