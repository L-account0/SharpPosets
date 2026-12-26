module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The first padding limit in Section 6

For fixed m we estimate the normalized number of exterior shuffles.
The estimate is uniform in both exposed lengths and in an additional
bounded multiplier. Counts of the remaining placements and the weight
of the word can be included in that multiplier.
-/

namespace SharpCrossProducts.ShortChains

def shuffles (N h : ℕ) := (N+h).choose h

theorem mono (N : ℕ) {h m : ℕ} (hm : h ≤ m) : shuffles N h ≤ shuffles N m := by
  unfold shuffles
  rw [← Nat.choose_symm_add, ← Nat.choose_symm_add]
  exact Nat.choose_le_choose N (Nat.add_le_add_left hm N)

/-- A missing letter bounds the relative count at that end by m/(N+1). -/
theorem one_end (N : ℕ) {h m : ℕ} (hm : h < m) :
    (N+1) * shuffles N h ≤ m * shuffles N m := by
  calc
    _ ≤ (N+h+1) * shuffles N h := Nat.mul_le_mul_right _ (by omega)
    _ = (h+1) * shuffles N (h+1) := by
      unfold shuffles
      rw [Nat.add_one_mul_choose_eq, ← Nat.add_assoc N h 1, Nat.mul_comm]
    _ ≤ m * shuffles N m := Nat.mul_le_mul hm (mono N hm)

theorem two_ends (N : ℕ) {h k m : ℕ} (hh : h ≤ m) (hk : k ≤ m)
    (loss : h ≠ m ∨ k ≠ m) :
    (N+1) * (shuffles N h * shuffles N k) ≤ m * (shuffles N m)^2 := by
  rw [sq, ← mul_assoc m]
  rcases loss with hl | kl
  · rw [← mul_assoc]
    exact Nat.mul_le_mul (one_end N (lt_of_le_of_ne hh hl)) (mono N hk)
  · rw [mul_comm (shuffles N h), ← mul_assoc]
    exact Nat.mul_le_mul (one_end N (lt_of_le_of_ne hk kl)) (mono N hh)

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def ratio (N m h k : ℕ) : R :=
  ((shuffles N h * shuffles N k : ℕ) : R) / (((shuffles N m)^2 : ℕ) : R)

theorem retained (N m : ℕ) : ratio N m m m = (1 : R) := by
  have hp : 0 < shuffles N m := Nat.choose_pos (by omega)
  unfold ratio
  rw [sq, div_self (by positivity)]

theorem ratio_bound (N : ℕ) {m h k : ℕ} (hh : h ≤ m) (hk : k ≤ m)
    (loss : h ≠ m ∨ k ≠ m) : |ratio N m h k| ≤ (m : R) / (N+1) := by
  have hp : 0 < shuffles N m := Nat.choose_pos (by omega)
  unfold ratio
  rw [abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity), mul_comm]
  exact_mod_cast two_ends N hh hk loss

/-- The threshold is independent of h, k, and the bounded multiplier w. -/
theorem uniform_limit [Archimedean R] (m : ℕ) {K ε : R} (hK : 0 ≤ K) (he : 0 < ε) :
    ∃ n : ℕ, ∀ N : ℕ, n ≤ N → ∀ h k : ℕ, h ≤ m → k ≤ m → (h ≠ m ∨ k ≠ m) →
      ∀ w : R, |w| ≤ K → |w * ratio N m h k| < ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (K * m / ε)
  refine ⟨n, ?_⟩
  intro N hN h k hh hk loss w hw
  rw [abs_mul]
  calc
    _ ≤ K * ((m : R) / (N+1)) :=
      mul_le_mul hw (ratio_bound N hh hk loss) (abs_nonneg _) hK
    _ < ε := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity), mul_comm ε]
      apply (div_lt_iff₀ he).mp
      exact hn.trans ((Nat.cast_le.mpr hN).trans_lt (lt_add_one _))


end SharpCrossProducts.ShortChains
