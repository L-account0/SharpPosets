module

public import ShuffleBounds

@[expose] public section

/-! Passage to exact gaps over an Archimedean ordered field. -/
namespace SharpPoset.Shuffles
open Finset SharpCrossProducts.ShuffleLimit
open scoped Classical
noncomputable section
variable {P K : Type} [PartialOrder P] [Fintype P]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def Lim (f : ℕ → K) (a : K) :=
  ∀ ε : K, 0 < ε → ∃ N : ℕ, ∀ H : ℕ, N ≤ H → |f H - a| < ε

namespace Lim
variable {f g : ℕ → K} {a b : K}

theorem const (a : K) : Lim (fun _ => a) a :=
  fun _ h => ⟨0,fun _ _ => by simpa using h⟩

theorem add (u : Lim f a) (v : Lim g b) : Lim (fun n => f n + g n) (a+b) := by
  intro ε he
  obtain ⟨i,p⟩ := u _ (half_pos he)
  obtain ⟨j,q⟩ := v _ (half_pos he)
  refine ⟨max i j,fun n h => ?_⟩
  rw [show f n + g n - (a+b) = f n - a + (g n - b) by ring]
  exact (abs_add_le _ _).trans_lt ((add_lt_add (p n (le_trans (le_max_left ..) h))
    (q n (le_trans (le_max_right ..) h))).trans_eq (add_halves ε))

theorem mul (u : Lim f a) (v : Lim g b) : Lim (fun n => f n * g n) (a*b) := by
  intro ε he
  obtain ⟨i,p⟩ := u _ (div_pos (half_pos he) (show 0 < |b|+1 by positivity))
  obtain ⟨j,q⟩ := v _ (div_pos (half_pos he) (show 0 < |a|+1 by positivity))
  obtain ⟨k,s⟩ := v 1 one_pos
  refine ⟨max i (max j k),fun n h => ?_⟩
  have m := (lt_div_iff₀ (show 0 < |b|+1 by positivity)).mp (p n (by omega))
  have l := (lt_div_iff₀ (show 0 < |a|+1 by positivity)).mp (q n (by omega))
  have bg : |g n| ≤ |b|+1 := by
    calc
      _ = |g n - b + b| := by rw [sub_add_cancel]
      _ ≤ |g n - b| + |b| := abs_add_le _ _
      _ ≤ _ := by linarith [s n (by omega)]
  rw [show f n * g n - a*b = (f n-a)*g n + (g n-b)*a by ring]
  apply lt_of_le_of_lt (abs_add_le _ _)
  rw [abs_mul,abs_mul,← add_halves ε]
  exact add_lt_add ((mul_le_mul_of_nonneg_left bg (abs_nonneg _)).trans_lt m)
    ((mul_le_mul_of_nonneg_left (show |a| ≤ |a|+1 by linarith) (abs_nonneg _)).trans_lt l)

theorem compare (u : Lim f a) (v : Lim g b) (h : ∀ n, 0 < n → f n ≤ g n) : a ≤ b := by
  by_contra! gt
  obtain ⟨i,p⟩ := u _ (half_pos (sub_pos.mpr gt))
  obtain ⟨j,q⟩ := v _ (half_pos (sub_pos.mpr gt))
  let n := i+j+1
  linarith [(abs_lt.mp (p n (by unfold n; omega))).1,
    (abs_lt.mp (q n (by unfold n; omega))).2,h n (by unfold n; omega)]

theorem sum {S : Type} (s : Finset S) (F : S → ℕ → K) (v : S → K)
    (h : ∀ a, Lim (F a) (v a)) : Lim (fun n => ∑ a ∈ s, F a n) (∑ a ∈ s, v a) := by
  induction s using Finset.induction_on with
  | empty => simpa using const (0 : K)
  | @insert a s ha ih => simp only [sum_insert ha]; exact (h a).add ih
end Lim

variable [Archimedean K]

theorem exact_gaps (x y z : P) (w : ℤ → K) (r t : ℕ) (A : Finset P → Prop) :
    Lim (fun H => scaled x y z w H r t A) (cell x y z w r t A) := by
  simp only [scaled,counts,div_eq_mul_inv,Finset.sum_mul,cell]
  simp only [← div_eq_mul_inv]
  apply Lim.sum
  intro f
  simp only [term,weight,gaps,rank_pos]
  by_cases ha : A (earlier f y)
  · simp only [ha,ite_true,true_and]
    by_cases ok : pos f x + r ≤ pos f y ∧ pos f y + t ≤ pos f z
    · rw [ite_eq_left ok]
      let d := (pos f y-pos f x-r)+(pos f z-pos f y-t)
      have bound := pos_bound f z
      have ex : Fintype.card P - 1 - r - t = pos f x + suffix f z + d := by
        unfold suffix d
        omega
      have eq : (1 + pos f y = 1 + pos f x + r ∧ 1 + pos f z = 1 + pos f y + t) ↔ d = 0 := by
        unfold d
        omega
      rw [ite_congr (propext eq) (fun h => congrArg w (by omega : ((1 + pos f x : ℕ) : ℤ)-1 =
        (pos f y : ℤ)-r)) (fun _ => rfl)]
      intro ε he
      obtain ⟨N,p⟩ := weighted_limit (pos f x) (suffix f z) d (w ((pos f y : ℤ)-r)) he
      refine ⟨N,fun H h => ?_⟩
      dsimp only [denom]
      rw [ex,mul_comm _ (w _),mul_div_assoc]
      exact p H h
    have ne : ¬(1 + pos f y = 1 + pos f x + r ∧ 1 + pos f z = 1 + pos f y + t) := by omega
    simp only [ite_eq_right ok,ite_eq_right ne,mul_zero,zero_div]
    exact Lim.const _
  simp only [ha,false_and,ite_false,mul_zero,zero_div]
  exact Lim.const _

end
end SharpPoset.Shuffles
