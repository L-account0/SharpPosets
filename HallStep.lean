module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The covariance argument for one Hall inequality in Section 4.

Take A to be the indicator of the chosen family on the P side and N that of
its neighborhood on the Q side. X and Y are the respective feature indicators.
The conclusion assumes at least one feature is nonconstant under P. The
deterministic case, the construction of the features, the conditional
couplings and the passage from Hall inequalities to transport are outside
this file. All sums are finite over an arbitrary linearly ordered field.
-/

namespace HallStep
open Finset

variable {K S T I : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Fintype S] [Fintype T] [Fintype I]

structure Law (S K : Type*) [Fintype S] [Field K] [LinearOrder K] where
  mass : S → K
  nonneg : ∀ s, 0 ≤ mass s
  total : ∑ s, mass s = 1

def Law.mean (P : Law S K) (f : S → K) : K := ∑ s, P.mass s * f s

def Law.cov (P : Law S K) (A X : S → K) : K :=
  P.mean (fun s => A s * X s) - P.mean A * P.mean X

omit [IsStrictOrderedRing K] in
/-- If the sum of the features is constant on the support, the covariances sum to zero. -/
theorem sum_cov_zero (P : Law S K) (A : S → K) (X : I → S → K) (k : K)
    (hsum : ∀ s, 0 < P.mass s → ∑ i, X i s = k) :
    ∑ i, P.cov A (X i) = 0 := by
  have factor (f : S → K) :
      (∑ i, P.mean (fun s => f s * X i s)) = P.mean f * k := by
    unfold Law.mean
    rw [sum_comm, sum_mul]
    refine sum_congr rfl fun s _ => ?_
    rw [← mul_sum, ← mul_sum]
    rcases (P.nonneg s).eq_or_lt with h | h
    · simp [← h]
    · rw [hsum s h, mul_assoc]
  have ex : (∑ i, P.mean (X i)) = k := by
    simpa only [one_mul, Law.mean, mul_one, P.total] using factor (fun _ => 1)
  unfold Law.cov
  rw [sum_sub_distrib, ← mul_sum, ex, factor A, sub_self]

/-- Write a,b for the two event probabilities, p,q for the probabilities
of feature value one, and u,v for the two joint probabilities with value one.
The two branch inequalities have denominators cleared, so that a missing
Q branch contributes a trivial inequality. -/
theorem strict_cov_of_failure {a b p q u v : K} (hfail : b < a)
    (hp : 0 < p) (hp' : p < 1) (horder : q ≤ p)
    (hone : u * q ≤ v * p)
    (hzero : (a - u) * (1 - q) ≤ (b - v) * (1 - p)) :
    0 < u - a * p := by
  have key : p * (1 - p) * (a - b) ≤ (p - q) * (u - a * p) := by
    have h1 := mul_le_mul_of_nonneg_left hone (sub_nonneg.mpr hp'.le)
    have h0 := mul_le_mul_of_nonneg_left hzero hp.le
    linarith only [h1, h0]
  have pos := lt_of_lt_of_le
    (mul_pos (mul_pos hp (sub_pos.mpr hp')) (sub_pos.mpr hfail)) key
  exact pos_of_mul_pos_right pos (sub_nonneg.mpr horder)

/-- A feature with probability zero or one contributes zero covariance. -/
theorem endpoint_cov (P : Law S K) (A X : S → K)
    (hx : ∀ s, 0 ≤ X s ∧ X s ≤ 1)
    (h : ¬ (0 < P.mean X ∧ P.mean X < 1)) : P.cov A X = 0 := by
  have constant : ∀ s, 0 < P.mass s → X s = P.mean X := by
    intro s hs
    have lo := fun t => mul_nonneg (P.nonneg t) (hx t).1
    have hi := fun t => mul_nonneg (P.nonneg t) (sub_nonneg.mpr (hx t).2)
    have E : 0 ≤ P.mean X := sum_nonneg fun t _ => lo t
    have F : (∑ t, P.mass t * (1 - X t)) = 1 - P.mean X := by
      simp only [mul_sub, mul_one, sum_sub_distrib, P.total, Law.mean]
    have G : 0 ≤ 1 - P.mean X := F ▸ sum_nonneg (fun t _ => hi t)
    by_cases ep : 0 < P.mean X
    · have hx1 : X s = 1 := by
        by_contra ne
        have H := sum_pos' (s := univ) (fun t _ => hi t)
          ⟨s, mem_univ s, mul_pos hs (sub_pos.mpr (lt_of_le_of_ne (hx s).2 ne))⟩
        rw [F] at H
        exact h ⟨ep, sub_pos.mp H⟩
      linarith [show 1 ≤ P.mean X from le_of_not_gt (fun g => h ⟨ep, g⟩)]
    · have hx0 : X s = 0 := by
        by_contra ne
        exact ep (sum_pos' (fun t _ => lo t)
          ⟨s, mem_univ s, mul_pos hs (lt_of_le_of_ne (hx s).1 (Ne.symm ne))⟩)
      linarith
  unfold Law.cov
  apply sub_eq_zero.mpr
  unfold Law.mean
  rw [sum_mul]
  refine sum_congr rfl fun s _ => ?_
  rcases (P.nonneg s).eq_or_lt with h0 | h0
  · simp [← h0]
  · change P.mass s * (A s * X s) = P.mass s * A s * P.mean X
    rw [constant s h0, mul_assoc]

/-- The conditional bounds imply the Hall inequality for this pair of events
provided that some feature has P probability strictly between zero and one.
For binary features the inputs are exactly the two branch bounds multiplied
by the probabilities of their conditioning events. -/
theorem hall_of_branches (P : Law S K) (Q : Law T K)
    (A : S → K) (N : T → K) (X : I → S → K) (Y : I → T → K) (k : K)
    (hx : ∀ i s, 0 ≤ X i s ∧ X i s ≤ 1)
    (hsum : ∀ s, 0 < P.mass s → ∑ i, X i s = k)
    (varies : ∃ i, 0 < P.mean (X i) ∧ P.mean (X i) < 1)
    (horder : ∀ i, Q.mean (Y i) ≤ P.mean (X i))
    (hone : ∀ i, P.mean (fun s => A s * X i s) * Q.mean (Y i) ≤
      Q.mean (fun t => N t * Y i t) * P.mean (X i))
    (hzero : ∀ i, (P.mean A - P.mean (fun s => A s * X i s)) * (1 - Q.mean (Y i)) ≤
      (Q.mean N - Q.mean (fun t => N t * Y i t)) * (1 - P.mean (X i))) :
    P.mean A ≤ Q.mean N := by
  by_contra! hfail
  have strict (i : I) (h : 0 < P.mean (X i) ∧ P.mean (X i) < 1) :
      0 < P.cov A (X i) :=
    strict_cov_of_failure hfail h.1 h.2 (horder i) (hone i) (hzero i)
  have nn (i : I) : 0 ≤ P.cov A (X i) := by
    by_cases h : 0 < P.mean (X i) ∧ P.mean (X i) < 1
    · exact (strict i h).le
    · exact (endpoint_cov P A (X i) (hx i) h).ge
  obtain ⟨i, hi⟩ := varies
  have pos : 0 < ∑ j, P.cov A (X j) :=
    sum_pos' (fun j _ => nn j) ⟨i, mem_univ i, strict i hi⟩
  exact (sum_cov_zero P A X k hsum).not_gt pos


end HallStep
