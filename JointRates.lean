module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

/-!
# Projecting the split jumps of the exchange chain

This file checks the continuous-time rate calculation in Lemma 3. Each
proposal label may include the mark and both endpoints. Rejected proposals
return the current state. The split flag selects two unilateral jumps at the
same rate instead of one simultaneous jump. The two projected generators
are independent of that flag, even if its value depends on the state.

The identities are algebraic over any ring, including real scalars. They
require neither normalization nor positivity. The stationarity implication
assumes the joint stationarity equation and the proposal marginals on the
support of the joint mass. Existence and uniqueness of stationary laws and
the construction of the proposal marginals are outside this calculation.
-/

namespace SharpCrossProducts.JointRates

variable {X Y I J R : Type*} [Ring R]

/-- One joint proposal from (x,y), targeting (u,v) with rate r.
If separated, each unilateral target receives the entire rate. -/
def contribution (separate : Bool) (r : R) (x : X) (y : Y) (u : X) (v : Y)
    (F : X → Y → R) : R :=
  if separate then
    r * (F u y - F x y) + r * (F x v - F x y)
  else
    r * (F u v - F x y)

theorem contribution_left (s : Bool) (r : R) (x : X) (y : Y) (u : X) (v : Y)
    (f : X → R) :
    contribution s r x y u v (fun z _ => f z) = r * (f u - f x) := by
  cases s <;> simp [contribution]

theorem contribution_right (s : Bool) (r : R) (x : X) (y : Y) (u : X) (v : Y)
    (g : Y → R) :
    contribution s r x y u v (fun _ z => g z) = r * (g v - g y) := by
  cases s <;> simp [contribution]

variable [Fintype I] [Fintype J]

/-- The state-dependent one-coordinate generator. -/
def generator (step : X → I → X) (rate : X → I → R) (f : X → R) (x : X) : R :=
  ∑ i, rate x i * (f (step x i) - f x)

/-- The coupled generator. On unsupported states its values may be arbitrary. -/
def joint (L : X → I → X) (U : Y → J → Y)
    (mass : X → Y → I → J → R) (split : X → Y → I → J → Bool)
    (F : X → Y → R) (x : X) (y : Y) : R :=
  ∑ i, ∑ j, contribution (split x y i j) (mass x y i j) x y (L x i) (U y j) F

variable (L : X → I → X) (U : Y → J → Y)
    (mass : X → Y → I → J → R) (split : X → Y → I → J → Bool)
    (p : X → I → R) (q : Y → J → R)

theorem project_left (x : X) (y : Y)
    (row : ∀ i, ∑ j, mass x y i j = p x i) (f : X → R) :
    joint L U mass split (fun z _ => f z) x y = generator L p f x := by
  simp only [joint, contribution_left, ← Finset.sum_mul, row, generator]

theorem project_right (x : X) (y : Y)
    (col : ∀ j, ∑ i, mass x y i j = q y j) (g : Y → R) :
    joint L U mass split (fun _ z => g z) x y = generator U q g y := by
  unfold joint
  rw [Finset.sum_comm]
  simp only [contribution_right, ← Finset.sum_mul, col, generator]

variable [Fintype X] [Fintype Y]

/-- Stationarity passes to both marginals. Only state pairs carrying
nonzero mass need to satisfy the row and column conditions. -/
theorem stationary_marginals (π : X → Y → R)
    (row : ∀ x y, π x y ≠ 0 → ∀ i, ∑ j, mass x y i j = p x i)
    (col : ∀ x y, π x y ≠ 0 → ∀ j, ∑ i, mass x y i j = q y j)
    (stationary : ∀ F : X → Y → R, ∑ x, ∑ y, π x y * joint L U mass split F x y = 0) :
    (∀ f : X → R, ∑ x, (∑ y, π x y) * generator L p f x = 0) ∧
    (∀ g : Y → R, ∑ y, (∑ x, π x y) * generator U q g y = 0) := by
  constructor
  · intro f
    rw [← stationary (fun x _ => f x)]
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases h : π x y = 0
    · simp [h]
    rw [project_left L U mass split p x y (row x y h)]
  · intro g
    rw [← stationary (fun _ y => g y), Finset.sum_comm]
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    by_cases h : π x y = 0
    · simp [h]
    rw [project_right L U mass split q x y (col x y h)]


end SharpCrossProducts.JointRates
