module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Averaging the insertion ratios and testing sharpness

In Section 5 let F be the weighted table, q the cut law at (k+1,ℓ+1),
and p the cut law at (k+2,ℓ). The proof here starts with the coupling,
the comparison of the insertion factors on its support, and the two
restoration identities after multiplication by their denominators.
No construction of an order, coupling, restoration map or limiting
argument is assumed to have been formalized. The last two lemmas use
the four counts in the equality example as hypotheses.
-/

namespace SharpRatio
open Finset

variable {K I J : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype I] [Fintype J]

/-- A probability table with specified row and column laws. -/
structure Coupling (q : I → K) (p : J → K) where
  mass : I → J → K
  nonneg : ∀ i j, 0 ≤ mass i j
  total : ∑ i, ∑ j, mass i j = 1
  row : ∀ i, ∑ j, mass i j = q i
  col : ∀ j, ∑ i, mass i j = p j

variable {q : I → K} {p : J → K}

/-- Comparison is only required on pairs of positive joint mass. -/
theorem mean_compare (π : Coupling q p) (L : I → K) (U : J → K)
    (compare : ∀ i j, 0 < π.mass i j → L i ≤ U j) :
    ∑ i, q i * L i ≤ ∑ j, p j * U j := by
  calc
    ∑ i, q i * L i = ∑ i, ∑ j, π.mass i j * L i := by
      simp only [← sum_mul, π.row]
    _ ≤ ∑ i, ∑ j, π.mass i j * U j := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      rcases (π.nonneg i j).eq_or_lt with h | h
      · simp [← h]
      · exact mul_le_mul_of_nonneg_left (compare i j h) h.le
    _ = ∑ j, p j * U j := by
      rw [sum_comm]
      simp only [← sum_mul, π.col]

/-- The first sharp bound at the displayed indices. The two restoration
identities already include the respective numbers k and k+1 of slots. -/
theorem sharp_first (π : Coupling q p) (L : I → K) (U : J → K)
    (compare : ∀ i j, 0 < π.mass i j → L i ≤ U j)
    (F : ℕ → ℕ → K) (nonneg : ∀ r t, 0 ≤ F r t) (k ℓ : ℕ) (hk : 0 < k)
    (restoreQ : F (k+1) (ℓ+1) * (∑ i, q i * L i) = (k : K) * F k (ℓ+1))
    (restoreP : F (k+2) ℓ * (∑ j, p j * U j) = ((k : K) + 1) * F (k+1) ℓ) :
    F (k+2) ℓ * F k (ℓ+1) ≤
      ((k : K) + 1) / k * F (k+1) ℓ * F (k+1) (ℓ+1) := by
  have h : (0 : K) < k := Nat.cast_pos.mpr hk
  apply (mul_le_mul_iff_right₀ h).mp
  calc
    (k : K) * (F (k+2) ℓ * F k (ℓ+1))
        = F (k+2) ℓ * ((k : K) * F k (ℓ+1)) := by ring
    _ = F (k+2) ℓ * (F (k+1) (ℓ+1) * (∑ i, q i * L i)) := by rw [restoreQ]
    _ ≤ F (k+2) ℓ * (F (k+1) (ℓ+1) * (∑ j, p j * U j)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mean_compare π L U compare) (nonneg _ _)) (nonneg _ _)
    _ = (F (k+2) ℓ * (∑ j, p j * U j)) * F (k+1) (ℓ+1) := by ring
    _ = (k : K) * (((k : K) + 1) / k * F (k+1) ℓ * F (k+1) (ℓ+1)) := by
      rw [restoreP, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ h.ne']

/-- The parametric equality example, conditional on its four table entries. -/
theorem equality_table (F : ℕ → ℕ → K) (k ℓ : ℕ) (hk : 0 < k)
    (hA : F (k+2) ℓ = (k : K) + 1) (hB : F k (ℓ+1) = (ℓ : K))
    (hC : F (k+1) ℓ = (k : K)) (hD : F (k+1) (ℓ+1) = (ℓ : K)) :
    F (k+2) ℓ * F k (ℓ+1) =
      ((k : K) + 1) / k * F (k+1) ℓ * F (k+1) (ℓ+1) := by
  have h : (0 : K) < k := Nat.cast_pos.mpr hk
  rw [hA, hB, hC, hD, div_mul_cancel₀ _ h.ne']

/-- On these counts the multipliers that work form exactly the closed ray
starting at (k+1)/k. -/
theorem multiplier_iff (F : ℕ → ℕ → K) (k ℓ : ℕ) (hk : 0 < k) (hℓ : 0 < ℓ)
    (hA : F (k+2) ℓ = (k : K) + 1) (hB : F k (ℓ+1) = (ℓ : K))
    (hC : F (k+1) ℓ = (k : K)) (hD : F (k+1) (ℓ+1) = (ℓ : K)) (c : K) :
    F (k+2) ℓ * F k (ℓ+1) ≤ c * F (k+1) ℓ * F (k+1) (ℓ+1) ↔
      ((k : K) + 1) / k ≤ c := by
  have hk' : (0 : K) < k := Nat.cast_pos.mpr hk
  have hℓ' : (0 : K) < ℓ := Nat.cast_pos.mpr hℓ
  rw [equality_table F k ℓ hk hA hB hC hD, hC, hD,
    mul_le_mul_iff_left₀ hℓ', mul_le_mul_iff_left₀ hk']


end SharpRatio
