module

public import Solution
public import Optimal

@[expose] public section

/-! Section 2. A strict violation of either unscaled comparison requires five words. -/
namespace SharpPoset
open Finset
open scoped Classical
noncomputable section
variable {P : Type} [PartialOrder P] [Fintype P] (x y z : P)

private theorem count_sum (i j : ℕ) :
    count x y z i j = ∑ f : Word P, if gaps x y z i j f then 1 else 0 := by
  unfold count GapWords
  rw [Fintype.card_subtype]
  simp

private theorem minimal {a b c d n : ℕ} (h : c*d < a*b)
    (pos : c*d ≠ 0) (bound : a+b+c+d ≤ n) : 5 ≤ n := by
  have ha := Nat.pos_of_mul_pos_right (lt_of_le_of_lt (Nat.zero_le _) h)
  have hb := Nat.pos_of_mul_pos_left (lt_of_le_of_lt (Nat.zero_le _) h)
  have hc := Nat.pos_of_mul_pos_right (Nat.pos_of_ne_zero pos)
  have hd := Nat.pos_of_mul_pos_left (Nat.pos_of_ne_zero pos)
  by_contra! hn
  rw [show a = 1 by omega,show b = 1 by omega] at h
  omega

theorem five_needed (i j : ℕ) (hi : 0 < i) (hj : 0 < j)
    (fail :
      count x y z (i+1) j * count x y z (i+1) (j+1) < count x y z (i+2) j * count x y z i (j+1) ∨
      count x y z i (j+1) * count x y z (i+1) (j+1) < count x y z i (j+2) * count x y z (i+1) j) :
    5 ≤ Fintype.card (Word P) := by
  obtain ⟨_,p,q⟩ := paper x y z (w := fun _ => (1 : ℚ)) (fun _ => zero_le_one)
    (by simp [LogConcave]) (by simp [IntervalSupport])
  have un (a b : ℕ) : suffixTable x y z (fun _ => (1 : ℚ)) a b =
      (count x y z a b : ℚ) := unit_table _ _ _ _ _
  have l := p i j hi hj
  have r := q i j hi hj
  simp only [First,Second,unit_table,un,mul_assoc] at l r
  rcases fail with h|h <;> apply minimal h
  · intro he
    rw [← Nat.cast_mul,← Nat.cast_mul,he,Nat.cast_zero,mul_zero] at l
    have : count x y z (i+2) j * count x y z i (j+1) ≤ 0 := by exact_mod_cast l
    omega
  · simp only [count_sum,← sum_add_distrib]
    apply le_trans _ (show (∑ _ : Word P, (1 : ℕ)) ≤ Fintype.card (Word P) by simp)
    apply sum_le_sum
    intro f _
    unfold gaps
    split_ifs <;> omega
  · intro he
    rw [← Nat.cast_mul,← Nat.cast_mul,he,Nat.cast_zero,mul_zero] at r
    have : count x y z i (j+2) * count x y z (i+1) j ≤ 0 := by exact_mod_cast r
    omega
  · simp only [count_sum,← sum_add_distrib]
    apply le_trans _ (show (∑ _ : Word P, (1 : ℕ)) ≤ Fintype.card (Word P) by simp)
    apply sum_le_sum
    intro f _
    unfold gaps
    split_ifs <;> omega

end
end SharpPoset
