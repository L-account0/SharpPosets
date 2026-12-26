module

public import Solution
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section

/-! Factorial normalization in Section 2. The extra factor depends
only on the sum of the gap indices and can include the simplex slack. -/
namespace SharpPoset
noncomputable section
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def array (F : ℕ → ℕ → K) (u : ℕ → K) (a b : ℕ) :=
  F (a+1) (b+1) / ((a.factorial : K) * b.factorial * u (a+b))

theorem array_first (F : ℕ → ℕ → K) (u : ℕ → K) (hu : ∀ n, 0 < u n)
    (k l : ℕ) (hk : 0 < k) (hl : 0 < l) :
    array F u (k+1) (l-1) * array F u (k-1) l ≤
    array F u k (l-1) * array F u k l ↔ First F k l := by
  have fk : (k.factorial : K) = k * ((k-1).factorial : K) := by
    exact_mod_cast (show k.factorial = k * (k-1).factorial by
      conv => lhs; rw [← Nat.sub_add_cancel hk,Nat.factorial_succ]
      rw [Nat.sub_add_cancel hk])
  have a : (0 : K) < (k-1).factorial := by exact_mod_cast Nat.factorial_pos _
  have b : (0 : K) < (l-1).factorial := by exact_mod_cast Nat.factorial_pos _
  have c : (0 : K) < l.factorial := by exact_mod_cast Nat.factorial_pos _
  have d := hu (k+l)
  have e := hu (k+(l-1))
  unfold array First
  rw [Nat.sub_add_cancel hl,Nat.sub_add_cancel hk,show k+1+(l-1) = k+l by omega,
    show k-1+l = k+(l-1) by omega,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,
    Nat.cast_one,fk]
  field_simp

theorem array_second (F : ℕ → ℕ → K) (u : ℕ → K) (hu : ∀ n, 0 < u n)
    (k l : ℕ) (hk : 0 < k) (hl : 0 < l) :
    array F u (k-1) (l+1) * array F u k (l-1) ≤
    array F u (k-1) l * array F u k l ↔ Second F k l := by
  have flip (a b : ℕ) : array F u a b = array (fun i j => F j i) u b a := by
    unfold array
    rw [add_comm b a,mul_comm (b.factorial : K)]
  simp only [flip]
  exact array_first _ u hu l k hl hk

end
end SharpPoset
