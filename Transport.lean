module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Weighted Hall transport for Section 4, by eliminating one edge at a time.
The maximum deficit after deleting the edge is the amount to put on it.
Uncrossing with a maximizing cut bounds the loss on every other cut. -/
namespace Transport
open Finset
open scoped Classical
variable {S T K : Type} [Fintype S] [Fintype T]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def Closed (E : Finset (S × T)) (A : Finset S) (B : Finset T) :=
  ∀ x ∈ A, ∀ y, (x,y) ∈ E → y ∈ B

def Hall (E : Finset (S × T)) (p : S → K) (q : T → K) :=
  ∀ A B, Closed E A B → ∑ x ∈ A, p x ≤ ∑ y ∈ B, q y

noncomputable def debit {U : Type} (p : U → K) (a : U) (d : K) (x : U) :=
  p x - if x = a then d else 0

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem debit_sum {U : Type} (p : U → K) (a : U) (d : K) (A : Finset U) :
    ∑ x ∈ A, debit p a d x = ∑ x ∈ A, p x - if a ∈ A then d else 0 := by
  simp only [debit, sum_sub_distrib, sum_ite_eq']

omit [Fintype S] [Fintype T] in
private theorem restore {E : Finset (S × T)} {a : S} {b : T} {A : Finset S} {B : Finset T}
    (h : Closed E A B) (hab : a ∈ A → b ∈ B) : Closed (insert (a,b) E) A B := by
  intro x hx y he
  rcases mem_insert.mp he with he | he
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact hab hx
  · exact h x hx y he

private theorem eliminate {E : Finset (S × T)} {a : S} {b : T} {p : S → K} {q : T → K}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y) (hall : Hall (insert (a,b) E) p q) :
    ∃ d : K, 0 ≤ d ∧ d ≤ p a ∧ d ≤ q b ∧ Hall E (debit p a d) (debit q b d) := by
  let cuts := univ.filter fun c : Finset S × Finset T => Closed E c.1 c.2
  let gap := fun c : Finset S × Finset T => (∑ x ∈ c.1, p x) - ∑ y ∈ c.2, q y
  have zero : Closed E ∅ ∅ := fun _ h => False.elim (notMem_empty _ h)
  obtain ⟨⟨A,B⟩, hc, maxGap⟩ := exists_max_image cuts gap
    ⟨(∅,∅), mem_filter.mpr ⟨mem_univ _, zero⟩⟩
  have cl : Closed E A B := (mem_filter.mp hc).2
  let d := (∑ x ∈ A, p x) - ∑ y ∈ B, q y
  have bound (U V) (h : Closed E U V) :
      (∑ x ∈ U, p x) - ∑ y ∈ V, q y ≤ d :=
    maxGap (U,V) (mem_filter.mpr ⟨mem_univ _, h⟩)
  have nn : 0 ≤ d := by simpa using bound _ _ zero
  have ha : d ≤ p a := by
    by_cases h : a ∈ A
    · have c : Closed E (A.erase a) B :=
        fun x hx => cl x (mem_of_mem_erase hx)
      have le := hall _ _ (restore c (fun h' => False.elim (notMem_erase _ _ h')))
      unfold d
      linarith only [le, sum_erase_add A p h]
    · exact (sub_nonpos.mpr (hall _ _ (restore cl (fun h' => (h h').elim)))).trans (hp a)
  have hb : d ≤ q b := by
    by_cases h : b ∈ B
    · exact (sub_nonpos.mpr (hall _ _ (restore cl (fun _ => h)))).trans (hq b)
    · have c : Closed E A (insert b B) :=
        fun x hx y he => mem_insert_of_mem (cl x hx y he)
      have le := hall _ _ (restore c (fun _ => mem_insert_self _ _))
      rw [sum_insert h] at le
      unfold d
      linarith only [le]
  refine ⟨d, nn, ha, hb, ?_⟩
  intro U V h
  rw [debit_sum, debit_sum]
  by_cases hu : a ∈ U
  · rw [ite_eq_left hu]
    by_cases hv : b ∈ V
    · rw [ite_eq_left hv]
      linarith only [hall _ _ (restore h (fun _ => hv))]
    · rw [ite_eq_right hv]
      linarith only [bound U V h]
  rw [ite_eq_right hu]
  by_cases hv : b ∈ V
  · rw [ite_eq_left hv]
    have cup : Closed E (A ∪ U) (B ∪ V) := by
      intro x hx y he
      exact mem_union.mpr ((mem_union.mp hx).imp (fun h' => cl x h' y he)
        (fun h' => h x h' y he))
    have cap : Closed E (A ∩ U) (B ∩ V) := by
      intro x hx y he
      obtain ⟨h₁,h₂⟩ := mem_inter.mp hx
      exact mem_inter.mpr ⟨cl x h₁ y he, h x h₂ y he⟩
    have le₁ := hall _ _ (restore cup (fun _ => mem_union.mpr (.inr hv)))
    have le₂ := hall _ _ (restore cap (fun h' => (hu (mem_inter.mp h').2).elim))
    unfold d
    linarith only [le₁, le₂, sum_union_inter (s₁ := A) (s₂ := U) (f := p),
      sum_union_inter (s₁ := B) (s₂ := V) (f := q)]
  · rw [ite_eq_right hv, sub_zero, sub_zero]
    exact hall _ _ (restore h (fun h' => (hu h').elim))

omit [Fintype S] in
private theorem debit_nn (p : S → K) (a : S) (d : K)
    (hp : ∀ x, 0 ≤ p x) (hd : d ≤ p a) (x : S) : 0 ≤ debit p a d x := by
  unfold debit
  split
  · next e => subst x; exact sub_nonneg.mpr hd
  · simpa using hp x

/-- Weighted Hall sufficiency for arbitrary nonnegative finite measures
of equal total mass, including zero measures. -/
theorem transport (E : Finset (S × T)) (p : S → K) (q : T → K)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y)
    (total : ∑ x, p x = ∑ y, q y) (hall : Hall E p q) :
    ∃ m : S → T → K, (∀ x y, 0 ≤ m x y) ∧ (∀ x, ∑ y, m x y = p x) ∧
      (∀ y, ∑ x, m x y = q y) ∧ (∀ x y, 0 < m x y → (x,y) ∈ E) := by
  induction E using Finset.induction_on generalizing p q with
  | empty =>
    have h := hall univ ∅ (fun _ _ _ h' => (notMem_empty _ h').elim)
    rw [sum_empty] at h
    refine ⟨fun _ _ => 0, fun _ _ => le_rfl, ?_, ?_, fun _ _ h' => (lt_irrefl _ h').elim⟩
    · intro x
      rw [sum_const_zero]
      exact le_antisymm (hp x) ((single_le_sum (fun i _ => hp i) (mem_univ x)).trans h)
    · intro y
      rw [sum_const_zero]
      rw [total] at h
      exact le_antisymm (hq y) ((single_le_sum (fun i _ => hq i) (mem_univ y)).trans h)
  | insert e E _ ih =>
    obtain ⟨a,b⟩ := e
    obtain ⟨d, nn, ha, hb, cl⟩ := eliminate hp hq hall
    have eq : ∑ x, debit p a d x = ∑ y, debit q b d y := by
      simp only [debit_sum, mem_univ, ite_true, total]
    obtain ⟨m, hm, row, col, legal⟩ :=
      ih _ _ (debit_nn _ _ _ hp ha) (debit_nn _ _ _ hq hb) eq cl
    refine ⟨fun x y => m x y + if x = a ∧ y = b then d else 0, ?_, ?_, ?_, ?_⟩
    · intro x y
      exact add_nonneg (hm x y) (by split <;> simp [nn])
    · intro x
      rw [sum_add_distrib, row]
      by_cases h : x = a <;> simp [h, debit]
    · intro y
      rw [sum_add_distrib, col]
      by_cases h : y = b <;> simp [h, debit]
    · intro x y h
      change 0 < m x y + (if x = a ∧ y = b then d else 0) at h
      split at h
      · next eq => exact mem_insert.mpr (.inl (Prod.ext eq.1 eq.2))
      · rw [add_zero] at h
        exact mem_insert_of_mem (legal _ _ h)

end Transport
