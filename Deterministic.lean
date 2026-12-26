module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Card

@[expose] public section

/-! The deterministic case of the Hall argument in Section 4.

P and Q are cut maps on finite sample spaces with respective weights p and q.
The suffix lengths b and d have natural values. Member and suffix probability
comparisons are hypotheses, as are the two size identities. No poset or
transport construction is assumed in the argument below.
-/

namespace DeterministicHall
open Finset
open scoped Classical

variable {K S T α : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Fintype S] [Fintype T] [DecidableEq α]

noncomputable def mass (p : S → K) (U : S → Prop) : K :=
  ∑ s, if U s then p s else 0

/-- A positive witness on the smaller side forces one on the larger side. -/
private theorem witness {p : S → K} {q : T → K} {U : S → Prop} {V : T → Prop}
    (hq : ∀ t, 0 ≤ q t) (h : mass q V ≤ mass p U)
    {t : T} (ht : 0 < q t) (hv : V t) : ∃ s, 0 < p s ∧ U s := by
  have pos : 0 < mass q V := by
    unfold mass
    refine sum_pos' (fun u _ => ?_) ⟨t, mem_univ t, ?_⟩
    · split
      · exact hq u
      · exact le_rfl
    · simpa only [ite_eq_left hv] using ht
  by_contra hn
  apply (pos.trans_le h).not_ge
  unfold mass
  refine sum_nonpos fun s _ => ?_
  split
  · rename_i hu
    exact le_of_not_gt fun hs => hn ⟨s, hs, hu⟩
  · exact le_rfl

def allowed (I J : Finset α) : Prop := I ⊆ J ∧ (J \ I).card ≤ 1

/-- Each supported Q cut can be obtained from J by at most one deletion.
For membership use the event that a specified letter belongs to the cut.
For the suffix use the upper tail at the actual Q suffix length. -/
theorem support {p : S → K} {q : T → K} (hq : ∀ t, 0 ≤ q t)
    (P : S → Finset α) (Q : T → Finset α) (b : S → ℕ) (d : T → ℕ)
    (J : Finset α) (k : ℕ)
    (fixed : ∀ s, 0 < p s → P s = J)
    (member : ∀ a : α, mass q (fun t => a ∈ Q t) ≤ mass p (fun s => a ∈ P s))
    (tail : ∀ h, mass q (fun t => h ≤ d t) ≤ mass p (fun s => h ≤ b s))
    (sizeP : ∀ s, 0 < p s → (P s).card + b s = k + 1)
    (sizeQ : ∀ t, 0 < q t → (Q t).card + d t = k) :
    ∀ t, 0 < q t → allowed (Q t) J := by
  intro t ht
  have sub : Q t ⊆ J := by
    intro a ha
    obtain ⟨s, hs, hmem⟩ := witness hq (member a) ht ha
    rw [← fixed s hs]
    exact hmem
  refine ⟨sub, ?_⟩
  obtain ⟨s, hs, htail⟩ := witness hq (tail (d t)) ht (le_refl _)
  have hp := sizeP s hs
  rw [fixed s hs] at hp
  have hqsize := sizeQ t ht
  rw [card_sdiff_of_subset sub]
  omega

/-- The support conclusion gives the Hall bound for every family A when
the nonnegative weights have equal total mass. -/
theorem hall {p : S → K} {q : T → K} (hp : ∀ s, 0 ≤ p s) (hq : ∀ t, 0 ≤ q t)
    (totals : ∑ s, p s = ∑ t, q t)
    (P : S → Finset α) (Q : T → Finset α) (J : Finset α)
    (fixed : ∀ s, 0 < p s → P s = J)
    (cover : ∀ t, 0 < q t → allowed (Q t) J) (A : Finset α → Prop) :
    mass p (fun s => A (P s)) ≤ mass q (fun t => ∃ L, A L ∧ allowed (Q t) L) := by
  unfold mass
  by_cases h : A J
  · refine le_trans (b := ∑ s, p s) (sum_le_sum fun s _ => ?_) ?_
    · split
      · exact le_rfl
      · exact hp s
    · rw [totals]
      refine sum_le_sum fun t _ => ?_
      split
      · exact le_rfl
      · rename_i hn
        exact le_of_not_gt fun ht => hn ⟨J, h, cover t ht⟩
  · refine le_trans (b := 0) (sum_nonpos fun s _ => ?_) (sum_nonneg fun t _ => ?_)
    · split
      · rename_i ha
        exact le_of_not_gt fun hs => h (fixed s hs ▸ ha)
      · exact le_rfl
    · split
      · exact hq t
      · exact le_rfl


end DeterministicHall
