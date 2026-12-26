module

public import Interval

@[expose] public section

/-! Finite weight closure for the adjacent coupling and the sharp bounds. -/
namespace SharpPoset
open Finset
open scoped Classical
noncomputable section
variable {P K : Type} [PartialOrder P] [Fintype P]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {x y z : P} {i j : ℕ} {w : ℤ → K}

namespace Tilt

def test (x y z : P) (i j : ℕ) (A : Finset (Word P)) (c : K) (a : Word P) :=
  if a ∈ A ∧ gaps x y z i j a then c else 0

omit [IsStrictOrderedRing K] in
theorem test_nn (x y z : P) (i j : ℕ) (A : Finset (Word P)) {c : K} (hc : 0 ≤ c) :
    ∀ a, 0 ≤ test x y z i j A c a := by
  intro a
  unfold test
  split <;> first | exact hc | exact le_rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem test_total (x y z : P) (i j : ℕ) (A : Finset (Word P)) (c : K) (w : ℤ → K) :
    total (test x y z i j A c) (fun a => (rank a x : ℤ)-1) w =
      c * ∑ a ∈ A, weight x y z w i j a := by
  rw [total,mul_sum,← sum_subset (subset_univ A)]
  · apply sum_congr rfl
    intro a ha
    by_cases h : gaps x y z i j a <;> simp [test,weight,ha,h]
  intro a _ hn
  simp [test,hn]

theorem interval_hall (nn : ∀ a, 0 ≤ w a) (lc : LogConcave w) (support : IntervalSupport w)
    (h : ∀ g : ℤ → K, (∀ a, 0 < g a) → LogConcave g → RawHall x y z g i j) :
    RawHall x y z w i j := by
  intro A
  have cmp (g : ℤ → K) (hg : ∀ a, 0 < g a) (lg : LogConcave g) := h g hg lg A
  have key := interval_order (test x y z (i+1) j (family y A) 1)
    (test x y z i (j+1) univ 1) (test x y z i (j+1) (neighbors y A) 1)
    (test x y z (i+1) j univ 1) (fun a => (rank a x : ℤ)-1)
    (test_nn _ _ _ _ _ _ zero_le_one) (test_nn _ _ _ _ _ _ zero_le_one)
    (test_nn _ _ _ _ _ _ zero_le_one) (test_nn _ _ _ _ _ _ zero_le_one)
    (by simpa only [test_total,one_mul,table] using cmp) nn lc support
  simpa only [test_total,one_mul,table] using key

theorem interval_first (nn : ∀ a, 0 ≤ w a) (lc : LogConcave w) (support : IntervalSupport w)
    (h : ∀ g : ℤ → K, (∀ a, 0 < g a) → LogConcave g → First (table x y z g) i j) :
    First (table x y z w) i j := by
  have c : 0 ≤ ((i : K)+1)/i := by positivity
  have key := interval_order (test x y z (i+2) j univ 1)
    (test x y z i (j+1) univ 1) (test x y z (i+1) j univ (((i : K)+1)/i))
    (test x y z (i+1) (j+1) univ 1) (fun a => (rank a x : ℤ)-1)
    (test_nn _ _ _ _ _ _ zero_le_one) (test_nn _ _ _ _ _ _ zero_le_one)
    (test_nn _ _ _ _ _ _ c) (test_nn _ _ _ _ _ _ zero_le_one)
    (by simpa only [test_total,one_mul,First,table] using h) nn lc support
  simpa only [test_total,one_mul,First,table] using key

end Tilt


theorem regular_interval_hall (reg : Regular x y z i j) (hi : 0 < i) (hj : 0 < j)
    (nn : ∀ a, 0 ≤ w a) (lc : LogConcave w) (support : IntervalSupport w) :
    RawHall x y z w i j := by
  apply Tilt.interval_hall nn lc support
  intro g pos lg
  exact raw_of_edge (fun a => (pos a).le) (regular_coupling reg hi hj pos lg)

theorem regular_interval_edge (reg : Regular x y z i j) (hi : 0 < i) (hj : 0 < j)
    (nn : ∀ a, 0 ≤ w a) (lc : LogConcave w) (support : IntervalSupport w) :
    Restore.EdgeAt x y z w i j :=
  edge_of_raw nn (regular_interval_hall reg hi hj nn lc support)

theorem regular_interval_first (reg : Regular x y z (i+1) j) (hi : 0 < i) (hj : 0 < j)
    (nn : ∀ a, 0 ≤ w a) (lc : LogConcave w) (support : IntervalSupport w) :
    First (table x y z w) i j :=
  Tilt.interval_first nn lc support (fun _ => regular_first_bound reg hi hj)

theorem regular_interval_second (reg : Regular x y z i (j+1)) (hi : 0 < i) (hj : 0 < j)
    (nn : ∀ a, 0 ≤ w a) (lc : LogConcave w) (support : IntervalSupport w) :
    Second (suffixTable x y z w) i j :=
  (second_iff_dual_first x y z w i j).mpr
    (regular_interval_first (dual_regular reg) hj hi nn lc support)

end
end SharpPoset
