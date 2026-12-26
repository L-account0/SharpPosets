module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Diagonal
open Finset
variable {K S : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype S]

structure Edge (p q : S → K) (R : S → S → Prop) where
  mass : S → S → K
  nn : ∀ x y, 0 ≤ mass x y
  row : ∀ x, ∑ y, mass x y = p x
  col : ∀ y, ∑ x, mass x y = q y
  legal : ∀ x y, 0 < mass x y → R x y

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem splitSum {Ω : Type} [Fintype Ω] (f : Ω × S → K) :
    ∑ a, f a = ∑ x, ∑ y, f (x,y) := Finset.sum_product ..

/-- The sample space records the whole history. Marginals are tested against
arbitrary functions, including indicators of single words. -/
theorem glue (p : ℕ → S → K) (R : ℕ → S → S → Prop)
    (nn : ∀ x, 0 ≤ p 0 x) (total : ∑ x, p 0 x = 1)
    (n : ℕ) (edges : ∀ i, i < n → Edge (p i) (p (i+1)) (R i)) :
    ∃ Ω : Type, ∃ _ : Fintype Ω, ∃ w : Ω → K, ∃ X : Ω → ℕ → S,
      (∀ a, 0 ≤ w a) ∧ (∑ a, w a = 1) ∧
      (∀ i, i ≤ n → ∀ f : S → K, ∑ a, w a * f (X a i) = ∑ x, p i x * f x) ∧
      (∀ a, 0 < w a → ∀ i, i < n → R i (X a i) (X a (i+1))) := by
  induction n with
  | zero =>
    exact ⟨S, inferInstance, p 0, fun x _ => x, nn, total,
      fun i hi f => by obtain rfl := Nat.eq_zero_of_le_zero hi; rfl,
      fun _ _ _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | succ n ih =>
    obtain ⟨Ω, inst, w, X, hw, ht, hm, hs⟩ := ih (fun i h => edges i (by omega))
    let e := edges n (by omega)
    let D := fun x y => e.mass x y / p n x
    have bound (x y) : e.mass x y ≤ p n x := by
      rw [← e.row]
      exact single_le_sum (fun j _ => e.nn x j) (mem_univ y)
    have hn (x) : 0 ≤ p n x := e.row x ▸ sum_nonneg (fun y _ => e.nn x y)
    have hd (x y) : 0 ≤ D x y := div_nonneg (e.nn x y) (hn x)
    have cancel (x y) : p n x * D x y = e.mass x y := by
      rcases (hn x).eq_or_lt with h | h
      · have hz := le_antisymm ((bound x y).trans h.ge) (e.nn x y)
        rw [← h, zero_mul, hz]
      · exact mul_div_cancel₀ _ h.ne'
    have pos (a) (ha : 0 < w a) : 0 < p n (X a n) := by
      classical
      have h := hm n le_rfl (fun x => if x = X a n then 1 else 0)
      simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] at h
      rw [← h]
      exact sum_pos' (fun b _ => by split <;> simp [hw])
        ⟨a, mem_univ _, by simp [ha]⟩
    let W := fun a : Ω × S => w a.1 * D (X a.1 n) a.2
    let Y := fun (a : Ω × S) (i : ℕ) => if i ≤ n then X a.1 i else a.2
    have old (a) : ∑ y, W (a,y) = w a := by
      change ∑ y, w a * D (X a n) y = _
      rw [← mul_sum]
      rcases (hw a).eq_or_lt with h | h
      · rw [← h, zero_mul]
      simp only [D, div_eq_mul_inv, ← sum_mul, e.row, mul_inv_cancel₀ (pos a h).ne', mul_one]
    refine ⟨Ω × S, inferInstance, W, Y, fun a => mul_nonneg (hw _) (hd _ _),
      by rw [splitSum]; simp only [old, ht], ?_, ?_⟩
    · intro i hi f
      rw [splitSum]
      by_cases h : i ≤ n
      · simp only [Y, ite_eq_left h, ← sum_mul, old, hm i h f]
      obtain rfl : i = n+1 := by omega
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      simp only [Y, ite_eq_right h, ← sum_mul]
      have hc := hm n le_rfl (fun x => D x y)
      simp only [cancel, e.col] at hc
      rw [show ∑ a, W (a,y) = p (n+1) y from hc]
    · rintro ⟨a,y⟩ ha i hi
      have hw' := pos_of_mul_pos_left ha (hd _ _)
      by_cases h : i < n
      · simpa only [Y, ite_eq_left h.le, ite_eq_left (show i+1 ≤ n from h)] using hs a hw' i h
      obtain rfl : i = n := by omega
      simp only [Y, le_refl, ite_true, Nat.not_succ_le_self, ite_false]
      apply e.legal
      rw [← cancel]
      exact mul_pos (pos a hw') (pos_of_mul_pos_right ha (hw a))

variable {A : Type} [DecidableEq A]

/-- Accumulate the one-letter gains on any interval of a sampled path. -/
theorem segment (T : ℕ → Finset A) (n : ℕ)
    (step : ∀ i, i < n → T i ⊆ T (i+1) ∧ (T (i+1) \ T i).card ≤ 1)
    (i j : ℕ) (h : i ≤ j) (hj : j ≤ n) :
    T i ⊆ T j ∧ (T j \ T i).card ≤ j-i := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    obtain ⟨c,d⟩ := step j hj
    have e := Subset.trans a c
    refine ⟨e, ?_⟩
    rw [card_sdiff_of_subset e]
    rw [card_sdiff_of_subset a] at b
    rw [card_sdiff_of_subset c] at d
    omega

/-- At gap r+i and fixed outer distance d, the rank identities give all
three monotonicities on every subinterval. -/
theorem ranks (T : ℕ → Finset A) (x y z : ℕ → ℕ) (r d pred n : ℕ)
    (step : ∀ i, i < n → T i ⊆ T (i+1) ∧ (T (i+1) \ T i).card ≤ 1)
    (marks : ∀ i, i ≤ n → y i = 1 + pred + (T i).card ∧
      y i = x i + (r+i) ∧ z i = x i + d)
    (i j : ℕ) (h : i ≤ j) (hj : j ≤ n) :
    x j ≤ x i ∧ y i ≤ y j ∧ z j ≤ z i := by
  obtain ⟨a,b⟩ := segment T n step i j h hj
  rw [card_sdiff_of_subset a] at b
  have := card_le_card a
  have hi := marks i (h.trans hj)
  have hj' := marks j hj
  omega

/-- Section 1, conditional on the adjacent couplings of Theorem 1. Index
zero represents gap r. Rank identities are needed only on positive atoms. -/
theorem diagonal (p : ℕ → S → K) (T : S → Finset A) (x y z : S → ℕ)
    (r d pred n : ℕ) (nn : ∀ a, 0 ≤ p 0 a) (total : ∑ a, p 0 a = 1)
    (marks : ∀ i, i ≤ n → ∀ a, 0 < p i a → y a = 1 + pred + (T a).card ∧
      y a = x a + (r+i) ∧ z a = x a + d)
    (edges : ∀ i, i < n → Edge (p i) (p (i+1))
      (fun a b => T a ⊆ T b ∧ (T b \ T a).card ≤ 1)) :
    ∃ Ω : Type, ∃ _ : Fintype Ω, ∃ w : Ω → K, ∃ X : Ω → ℕ → S,
      (∀ a, 0 ≤ w a) ∧ (∑ a, w a = 1) ∧
      (∀ i, i ≤ n → ∀ f : S → K, ∑ a, w a * f (X a i) = ∑ b, p i b * f b) ∧
      (∀ a, 0 < w a → ∀ i j, i ≤ j → j ≤ n →
        T (X a i) ⊆ T (X a j) ∧ (T (X a j) \ T (X a i)).card ≤ j-i ∧
        x (X a j) ≤ x (X a i) ∧ y (X a i) ≤ y (X a j) ∧ z (X a j) ≤ z (X a i)) := by
  classical
  obtain ⟨Ω, inst, w, X, hw, ht, hm, hs⟩ :=
    glue p (fun _ a b => T a ⊆ T b ∧ (T b \ T a).card ≤ 1) nn total n edges
  refine ⟨Ω, inst, w, X, hw, ht, hm, ?_⟩
  intro a ha i j hij hj
  obtain ⟨sub,card⟩ := segment (T ∘ X a) n (hs a ha) i j hij hj
  refine ⟨sub, card, ranks (T ∘ X a) (x ∘ X a) (y ∘ X a) (z ∘ X a)
    r d pred n (hs a ha) ?_ i j hij hj⟩
  intro k hk
  apply marks k hk (X a k)
  have h := hm k hk (fun b => if b = X a k then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] at h
  rw [← h]
  exact sum_pos' (fun b _ => by split <;> simp [hw])
    ⟨a, mem_univ _, by simp [ha]⟩

end Diagonal

/-! Section 1 in the word model. Each extension is represented once by its
injective labelling in Fin |P|. Count earlier letters to use one-based ranks. -/
namespace SharpPoset
open Finset
open scoped Classical
noncomputable section
variable {P K : Type} [PartialOrder P] [Fintype P]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def Word (P : Type) [PartialOrder P] [Fintype P] :=
  {f : P → Fin (Fintype.card P) // Function.Injective f ∧ StrictMono f}

instance : Fintype (Word P) := by unfold Word; infer_instance

def earlier (f : Word P) (y : P) : Finset P := univ.filter fun a => f.val a < f.val y
def rank (f : Word P) (y : P) := 1 + (earlier f y).card
def preds (y : P) : Finset P := univ.filter fun a => a < y
def cut (y : P) (f : Word P) := earlier f y \ preds y

theorem mem_cut (f : Word P) (a y : P) :
    a ∈ cut y f ↔ ¬ a ≤ y ∧ ¬ y ≤ a ∧ f.val a < f.val y := by
  simp only [cut, mem_sdiff, earlier, preds, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h, hn⟩
    have ne : a ≠ y := fun e => h.ne (congrArg f.val e)
    exact ⟨fun l => hn (lt_of_le_of_ne l ne),
      fun l => h.not_ge (f.property.2 (lt_of_le_of_ne l ne.symm)).le, h⟩
  · exact fun h => ⟨h.2.2, fun l => h.1 l.le⟩

theorem rank_cut (f : Word P) (y : P) :
    rank f y = 1 + (preds y).card + (cut y f).card := by
  have sub : preds y ⊆ earlier f y := by
    intro a ha
    exact mem_filter.mpr ⟨mem_univ _, f.property.2 (mem_filter.mp ha).2⟩
  unfold rank cut
  rw [card_sdiff_of_subset sub]
  have := card_le_card sub
  omega

variable (x y z : P) (w : ℤ → K)

def gaps (i j : ℕ) (f : Word P) : Prop :=
  rank f y = rank f x + i ∧ rank f z = rank f y + j

def weight (i j : ℕ) (f : Word P) : K :=
  if gaps x y z i j f then w ((rank f x : ℤ) - 1) else 0

def table (i j : ℕ) := ∑ f, weight x y z w i j f
def law (i j : ℕ) (f : Word P) := weight x y z w i j f / table x y z w i j

omit [IsStrictOrderedRing K] in
theorem normalized (i j : ℕ) (h : 0 < table x y z w i j) :
    ∑ f, law x y z w i j f = 1 := by
  simp only [law, div_eq_mul_inv, ← sum_mul]
  exact mul_inv_cancel₀ h.ne'

omit [IsStrictOrderedRing K] in
theorem support (i j : ℕ) (f : Word P) (h : 0 < law x y z w i j f) :
    gaps x y z i j f := by
  by_contra hn
  simp [law, weight, hn] at h

def move (a b : Word P) := cut y a ⊆ cut y b ∧ (cut y b \ cut y a).card ≤ 1

/-- Theorem 1 as a proposition. The weight and the poset are fixed. -/
def Adjacent : Prop :=
  ∀ i j : ℕ, 0 < i → 0 < j →
    0 < table x y z w i (j+1) → 0 < table x y z w (i+1) j →
    Nonempty (Diagonal.Edge (law x y z w i (j+1)) (law x y z w (i+1) j) (move y))

theorem along_diagonal (hw : ∀ a, 0 ≤ w a) (adj : Adjacent x y z w)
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
  refine Diagonal.diagonal (fun i => law x y z w (r+i) (d-(r+i))) (cut y)
    (fun a => rank a x) (fun a => rank a y) (fun a => rank a z)
    r d (preds y).card n ?_ (normalized _ _ _ _ _ _ (pos 0 (by omega))) ?_ ?_
  · intro a
    apply div_nonneg _ (pos 0 (by omega)).le
    unfold weight
    split
    · exact hw _
    · exact le_rfl
  · intro i hi a ha
    obtain ⟨h₁,h₂⟩ := support x y z w (r+i) (d-(r+i)) a ha
    exact ⟨rank_cut a y, h₁, by omega⟩
  · intro i hi
    apply Classical.choice
    have eq : d-(r+i) = d-(r+(i+1))+1 := by omega
    have h := pos i hi.le
    rw [eq] at h ⊢
    exact adj (r+i) (d-(r+(i+1))) (by omega) (by omega) h (pos (i+1) hi)


def membership (p : Word P → K) (c : P) :=
  ∑ a, p a * (if c ∈ cut y a then 1 else 0)

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem total_membership (p : Word P → K) :
    ∑ c, membership y p c = ∑ a, p a * ((cut y a).card : K) := by
  unfold membership
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_sum, ← sum_filter]
  have eq : univ.filter (fun c => c ∈ cut y a) = cut y a := by ext; simp
  simp [eq]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem gain (a b : Word P) (h : move y a b) :
    (if cut y a = cut y b then (0 : K) else 1) =
      ((cut y b).card : K) - (cut y a).card := by
  obtain ⟨sub, bound⟩ := h
  split
  · next eq => simp [eq]
  · next ne =>
      have lt := card_lt_card (show cut y a ⊂ cut y b from
        ⟨sub, fun rev => ne (Subset.antisymm sub rev)⟩)
      rw [card_sdiff_of_subset sub] at bound
      rw [show (cut y b).card = (cut y a).card + 1 by omega, Nat.cast_add, Nat.cast_one]
      ring

omit [IsStrictOrderedRing K] in
/-- The change probability is determined by the two marginals alone.
Comparable letters contribute zero by mem_cut. -/
theorem change_probability {p q : Word P → K} (e : Diagonal.Edge p q (move y)) :
    (∑ a, ∑ b, e.mass a b * (if cut y a = cut y b then 0 else 1)) =
      ∑ c, (membership y q c - membership y p c) := by
  rw [sum_sub_distrib, total_membership, total_membership]
  calc
    _ = ∑ a, ∑ b, (e.mass a b * ((cut y b).card : K) -
        e.mass a b * ((cut y a).card : K)) := by
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      rcases (e.nn a b).eq_or_lt with h | h
      · simp [← h]
      · rw [gain y a b (e.legal a b h), mul_sub]
    _ = _ := by
      simp only [sum_sub_distrib]
      rw [sum_comm (f := fun a b => e.mass a b * ((cut y b).card : K))]
      simp only [← sum_mul, e.row, e.col]

end
end SharpPoset

namespace SharpPoset
open Finset
open scoped Classical
noncomputable section
variable {P K : Type} [PartialOrder P] [Fintype P] [Field K]

def reverseWord (f : Word P) : Word Pᵒᵈ :=
  ⟨fun a => (f.val a).rev,
    fun _ _ h => f.property.1 (Fin.rev_injective h),
    fun _ _ h => Fin.rev_lt_rev.mpr (f.property.2 h)⟩

theorem reverse_twice (f : Word P) : reverseWord (reverseWord f) = f := by
  apply Subtype.ext
  funext a
  exact Fin.rev_rev _

def reversal : Word P ≃ Word Pᵒᵈ :=
  ⟨reverseWord, reverseWord, reverse_twice, reverse_twice⟩

theorem rank_reverse (f : Word P) (a : P) :
    rank (reverseWord f) (OrderDual.toDual a) + rank f a = Fintype.card P + 1 := by
  let s := earlier f a
  have ha : a ∉ s := by simp [s, earlier]
  let t := (univ : Finset P).filter (fun c => (f.val c).rev < (f.val a).rev)
  have eq : t =
      (univ : Finset P) \ insert a s := by
    ext b
    change b ∈ (univ : Finset P).filter (fun c => (f.val c).rev < (f.val a).rev) ↔ _
    simp only [mem_filter, mem_univ, true_and, Fin.rev_lt_rev, mem_sdiff,
      mem_insert, s, earlier]
    constructor
    · intro h
      rintro (e|l)
      · exact h.ne (congrArg f.val e.symm)
      · exact h.not_ge l.le
    · intro h
      exact lt_of_not_ge fun l => h (l.eq_or_lt.imp_left (fun e => f.property.1 e))
  change 1 + t.card + (1 + s.card) = _
  rw [eq, card_sdiff_of_subset (subset_univ _), card_insert_of_notMem ha, card_univ]
  have bound := card_le_card (subset_univ (insert a s))
  rw [card_insert_of_notMem ha, card_univ] at bound
  omega

variable (x y z : P) (w : ℤ → K)
open OrderDual

def suffixTable (i j : ℕ) : K :=
  ∑ f : Word P, if gaps x y z i j f then w ((Fintype.card P : ℤ) - rank f z) else 0

theorem suffix_eq_dual (i j : ℕ) :
    suffixTable x y z w i j = table (toDual z) (toDual y) (toDual x) w j i := by
  apply Fintype.sum_equiv reversal
  intro f
  have hx := rank_reverse f x
  have hy := rank_reverse f y
  have hz := rank_reverse f z
  have he : gaps x y z i j f ↔
      gaps (toDual z) (toDual y) (toDual x) j i (reverseWord f) := by
    unfold gaps
    omega
  unfold weight
  change _ = if gaps (toDual z) (toDual y) (toDual x) j i (reverseWord f)
    then w ((rank (reverseWord f) (toDual z) : ℤ) - 1) else 0
  rw [he, show (Fintype.card P : ℤ) - rank f z =
    (rank (reverseWord f) (toDual z) : ℤ) - 1 by omega]

variable [LinearOrder K]

def First (F : ℕ → ℕ → K) (k l : ℕ) : Prop :=
  F (k+2) l * F k (l+1) ≤ ((k : K)+1) / k * F (k+1) l * F (k+1) (l+1)

def Second (F : ℕ → ℕ → K) (k l : ℕ) : Prop :=
  F k (l+2) * F (k+1) l ≤ ((l : K)+1) / l * F k (l+1) * F (k+1) (l+1)

theorem second_iff_dual_first (k l : ℕ) :
    Second (suffixTable x y z w) k l ↔
      First (table (toDual z) (toDual y) (toDual x) w) l k := by
  simp only [Second, First, suffix_eq_dual]

end
end SharpPoset

namespace SharpPoset
open Finset
open scoped Classical
variable {P K : Type} [PartialOrder P] [Fintype P] [Field K]
    (x y z : P) (w : ℤ → K)

theorem gaps_fit (i j : ℕ) (f : Word P) (h : gaps x y z i j f) :
    i + j + 1 ≤ Fintype.card P := by
  have lo : 1 ≤ rank f x := Nat.le_add_right _ _
  have hi : 1 ≤ rank (reverseWord f) (OrderDual.toDual z) := Nat.le_add_right _ _
  have := rank_reverse f z
  unfold gaps at h
  omega

theorem table_zero (i j : ℕ) (h : Fintype.card P ≤ i+j) :
    table x y z w i j = 0 := by
  apply sum_eq_zero
  intro f _
  exact ite_eq_right (fun hg => by have := gaps_fit x y z i j f hg; omega)

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem table_nonneg (hw : ∀ a, 0 ≤ w a) (i j : ℕ) : 0 ≤ table x y z w i j := by
  apply sum_nonneg
  intro f _
  unfold weight
  split
  · apply hw
  · exact le_rfl

theorem first_small (hw : ∀ a, 0 ≤ w a) (k l : ℕ) (h : Fintype.card P < k+l+3) :
    First (table x y z w) k l := by
  unfold First
  rw [table_zero x y z w (k+2) l (by omega), zero_mul]
  have hk : (0 : K) ≤ k := Nat.cast_nonneg _
  exact mul_nonneg (mul_nonneg (div_nonneg (add_nonneg hk zero_le_one) hk)
    (table_nonneg _ _ _ _ hw _ _)) (table_nonneg _ _ _ _ hw _ _)

theorem second_small (hw : ∀ a, 0 ≤ w a) (k l : ℕ) (h : Fintype.card P < k+l+3) :
    Second (suffixTable x y z w) k l := by
  rw [second_iff_dual_first]
  apply first_small _ _ _ _ hw
  exact show Fintype.card P < l+k+3 by omega

end SharpPoset
