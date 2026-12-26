module

public import Solution

@[expose] public section

namespace SharpPoset
open Finset Cone
open scoped Classical
noncomputable section
variable {K P : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K]
  [PartialOrder P] [Fintype P] {w : ℤ → K} (x y z : P)

theorem diagonal_coupling (hw : ∀ a, 0 ≤ w a) (lc : LogConcave w) (supp : IntervalSupport w)
    (r n d : ℕ) (hr : 0 < r) (hd : r+n < d)
    (pos : ∀ i, i ≤ n → 0 < table x y z w (r+i) (d-(r+i))) :
    ∃ Ω : Type, ∃ _ : Fintype Ω, ∃ m : Ω → K, ∃ X : Ω → ℕ → Word P,
      (∀ a, 0 ≤ m a) ∧ (∑ a, m a = 1) ∧
      (∀ i, i ≤ n → ∀ g : Word P → K, ∑ a, m a * g (X a i) =
        ∑ b, law x y z w (r+i) (d-(r+i)) b * g b) ∧
      (∀ a, 0 < m a → ∀ i j, i ≤ j → j ≤ n →
        cut y (X a i) ⊆ cut y (X a j) ∧
        (cut y (X a j) \ cut y (X a i)).card ≤ j-i ∧
        rank (X a j) x ≤ rank (X a i) x ∧ rank (X a i) y ≤ rank (X a j) y ∧
        rank (X a j) z ≤ rank (X a i) z) := by
  exact along_diagonal x y z w hw (paper x y z hw lc supp).1 r n d hr hd pos

def absolute (K : Type) [Field K] (y z : P) (r s : ℕ) : K :=
  ∑ f : Word P, if rank f y = r ∧ rank f z = s then 1 else 0

theorem least_mark (K : Type) [Field K] (i j : ℕ) :
    suffixTable (tip (none : Option P)) (old none y) (old none z) (fun _ => (1 : K)) i j =
    absolute K y z i (i+j) := by
  unfold suffixTable absolute
  rw [← bottom.sum_comp]
  apply sum_congr rfl
  intro f _
  have zero : pos (bottom f) (tip none) = 0 := at_tip none f ⟨0,by simp [bound]⟩
  simp only [gaps,rank_pos,bottom_pos,zero]
  split_ifs <;> first | rfl | omega

theorem absolute_bound (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Archimedean K] (r b : ℕ) (hr : 2 ≤ r) (hb : 0 < b) :
    (b : K) * (absolute K y z (r-1) (r+b+1) * absolute K y z r (r+b)) ≤
      ((b : K)+1) * (absolute K y z (r-1) (r+b) * absolute K y z r (r+b+1)) := by
  have eq := (paper (tip (none : Option P)) (old none y) (old none z)
    (w := fun _ => (1 : K)) (fun _ => zero_le_one)
    (by simp [LogConcave]) (by simp [IntervalSupport])).2.2 (r-1) b (by omega) hb
  simp only [Second,least_mark,show r-1+1 = r by omega,
    show r-1+(b+2) = r+b+1 by omega,show r-1+(b+1) = r+b by omega,
    show r+(b+1) = r+b+1 by omega] at eq
  rw [mul_assoc,div_mul_eq_mul_div] at eq
  rw [mul_comm (b : K)]
  exact (le_div_iff₀ (by positivity : (0 : K) < b)).mp eq

end
end SharpPoset
