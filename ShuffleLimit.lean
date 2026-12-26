module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exterior shuffles for one old word

The two exterior lengths are a and b. The excess d is the total
gap surplus above the two thresholds. The limit is stated in epsilon
form over any linearly ordered field, and along the natural numbers
in an Archimedean field. The weight of a fixed old word is constant
in the padding parameter and is included in the final theorem.
-/

namespace SharpCrossProducts.ShuffleLimit

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Uniform bound on the error multiplied by the padding parameter. -/
def NearOne (f : R → R) : Prop :=
  ∃ K : R, 0 ≤ K ∧ ∀ H : R, 1 ≤ H → |f H - 1| * H ≤ K

theorem NearOne.mul {f g : R → R} (hf : NearOne f) (hg : NearOne g) :
    NearOne (fun H => f H * g H) := by
  obtain ⟨A,hA,fa⟩ := hf
  obtain ⟨B,hB,gb⟩ := hg
  refine ⟨A * (B+1) + B, by positivity, ?_⟩
  intro H h
  have h0 : 0 ≤ H := by linarith
  have hb : |g H - 1| ≤ B := (le_mul_of_one_le_right (abs_nonneg _) h).trans (gb H h)
  have bg : |g H| ≤ B + 1 := by
    calc
      _ = |g H - 1 + 1| := by rw [sub_add_cancel]
      _ ≤ |g H - 1| + |(1 : R)| := abs_add_le _ _
      _ ≤ B + 1 := by rw [abs_one]; exact add_le_add_left hb _
  calc
    _ = |(f H - 1) * g H + (g H - 1)| * H := by ring_nf
    _ ≤ (|(f H - 1) * g H| + |g H - 1|) * H :=
      mul_le_mul_of_nonneg_right (abs_add_le _ _) h0
    _ = |f H - 1| * H * |g H| + |g H - 1| * H := by rw [abs_mul]; ring
    _ ≤ A * (B + 1) + B :=
      add_le_add (mul_le_mul (fa H h) bg (abs_nonneg _) hA) (gb H h)

def factor (s : ℕ) (H : R) : R := (H + H^2 + s) / (H * (H + s))

theorem factor_bound (s : ℕ) : NearOne (factor s : R → R) := by
  refine ⟨(s : R) + 1, by positivity, ?_⟩
  intro H h
  have h0 : 0 < H := by linarith
  have hr : (factor s H - 1) * H = 1 - H * s / (H + s) := by
    unfold factor
    field_simp
    ring
  rw [← abs_of_pos h0, ← abs_mul, abs_of_pos h0, hr]
  have lo : 0 ≤ H * (s : R) / (H + s) := by positivity
  have hi : H * (s : R) / (H + s) ≤ s := by
    rw [div_le_iff₀ (by positivity : 0 < H + (s : R))]
    nlinarith [sq_nonneg (s : R)]
  have : (0 : R) ≤ s := by positivity
  exact abs_le.mpr ⟨by linarith, by linarith⟩

def side : ℕ → R → R
  | 0, _ => 1
  | a+1, H => side a H * factor (a+1) H

theorem side_bound (a : ℕ) : NearOne (side a : R → R) := by
  induction a with
  | zero => exact ⟨0, le_rfl, fun H _ => by simp [side]⟩
  | succ a ih => exact ih.mul (factor_bound (a+1))

def normalized (a b d : ℕ) (H : R) := side a H * side b H / H^d

theorem word_limit (a b d : ℕ) {ε : R} (he : 0 < ε) :
    ∃ M : R, ∀ H : R, M < H →
      |normalized a b d H - (if d = 0 then 1 else 0)| < ε := by
  obtain ⟨K,hK,f⟩ := (side_bound (R := R) a).mul (side_bound b)
  refine ⟨max 1 ((K+1)/ε), ?_⟩
  intro H ht
  obtain ⟨h,h'⟩ := max_lt_iff.mp ht
  have h0 : 0 < H := by linarith
  have hbound : K + 1 < ε * H := by
    rw [div_lt_iff₀ he] at h'
    rwa [mul_comm]
  have hf := f H h.le
  change |side a H * side b H - 1| * H ≤ K at hf
  unfold normalized
  cases d with
  | zero =>
    simp only [pow_zero, div_one, ite_true]
    exact (mul_lt_mul_iff_left₀ h0).mp (by linarith)
  | succ d =>
    simp only [Nat.succ_ne_zero, ite_false, sub_zero, abs_div, abs_of_pos (pow_pos h0 _)]
    rw [div_lt_iff₀ (pow_pos h0 _)]
    have hab := (le_mul_of_one_le_right (abs_nonneg _) h.le).trans hf
    have hb : H ≤ H^(d+1) := by
      rw [pow_succ]
      exact le_mul_of_one_le_left h0.le (one_le_pow₀ h.le)
    calc
      _ = |side a H * side b H - 1 + 1| := by rw [sub_add_cancel]
      _ ≤ |side a H * side b H - 1| + |(1 : R)| := abs_add_le _ _
      _ ≤ K+1 := by rw [abs_one]; exact add_le_add_left hab _
      _ < ε * H := hbound
      _ ≤ ε * H^(d+1) := mul_le_mul_of_nonneg_left hb he.le

def lifts (H a : ℕ) := (H + H^2 + a).choose (H^2)

theorem side_identity {H : ℕ} (hH : 0 < H) (a : ℕ) :
    (lifts H a : R) = side a (H : R) * (lifts H 0 : R) * (H : R)^a := by
  have h : (0 : R) < H := by positivity
  induction a with
  | zero => simp [side]
  | succ a ih =>
    have hstep : lifts H a * (H + H^2 + a + 1) = lifts H (a+1) * (H + (a+1)) := by
      unfold lifts
      rw [← Nat.add_assoc (H + H^2) a 1, Nat.choose_mul_succ_eq]
      congr 1
      omega
    have eq := congrArg (fun n : ℕ => (n : R)) hstep
    push_cast at eq
    rw [ih] at eq
    rw [side, factor]
    push_cast
    field_simp
    linear_combination -(H : R) * eq

def normalizedCount (a b d H : ℕ) : R :=
  ((lifts H a : R) * lifts H b) / ((lifts H 0 : R)^2 * (H : R)^(a+b+d))

theorem normalized_eq {H : ℕ} (hH : 0 < H) (a b d : ℕ) :
    normalizedCount a b d H = normalized a b d (H : R) := by
  have h : (0 : R) < H := by positivity
  have hc : 0 < lifts H 0 := Nat.choose_pos (by omega)
  have h' : (0 : R) < lifts H 0 := by positivity
  unfold normalizedCount normalized
  rw [side_identity hH a, side_identity hH b, pow_add, pow_add]
  field_simp

theorem shuffle_limit [Archimedean R] (a b d : ℕ) {ε : R} (he : 0 < ε) :
    ∃ N : ℕ, ∀ H : ℕ, N ≤ H →
      |normalizedCount a b d H - (if d = 0 then 1 else 0)| < ε := by
  obtain ⟨M,hm⟩ := word_limit a b d he
  obtain ⟨N,hN⟩ := exists_nat_gt M
  refine ⟨N + 1, ?_⟩
  intro H hH
  rw [normalized_eq (by omega : 0 < H)]
  exact hm H (hN.trans_le (Nat.cast_le.mpr (by omega)))

/-- A fixed word contributes its weight exactly at zero excess in the limit. -/
theorem weighted_limit [Archimedean R] (a b d : ℕ) (w : R) {ε : R} (he : 0 < ε) :
    ∃ N : ℕ, ∀ H : ℕ, N ≤ H →
      |w * normalizedCount a b d H - (if d = 0 then w else 0)| < ε := by
  have hw : 0 < |w| + 1 := by positivity
  obtain ⟨N,hN⟩ := shuffle_limit a b d (div_pos he hw)
  refine ⟨N, ?_⟩
  intro H hH
  have eq : (if d = 0 then w else 0) = w * (if d = 0 then 1 else 0) := by
    split <;> simp
  rw [eq, ← mul_sub, abs_mul, mul_comm]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    (abs_nonneg _)) ((lt_div_iff₀ hw).mp (hN H hH))


end SharpCrossProducts.ShuffleLimit
