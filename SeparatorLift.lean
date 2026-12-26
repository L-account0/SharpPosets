module

public import Separator
public import BlockWords

@[expose] public section

/-! Transport the simultaneous prefix coupling through a separator encoding. -/
namespace SharpPoset.Separator
open Finset Multi
open scoped Classical
noncomputable section
variable {P Q M K : Type} [PartialOrder P] [Fintype P] [PartialOrder Q] [Fintype Q]
  [Fintype M] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem sum_encoded {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] (S : Finset A)
    (e : ↥S ≃ B) (p : B → K) :
    (∑ a : A, if h : a ∈ S then p (e ⟨a,h⟩) else 0) = ∑ b, p b := by
  let F (a : A) := if h : a ∈ S then p (e ⟨a,h⟩) else 0
  change ∑ a, F a = _
  rw [← sum_subset (subset_univ S) (fun a _ ha => by simp [F,ha]),
    sum_subtype S (p := fun a => a ∈ S) (fun _ => Iff.rfl) F]
  exact Fintype.sum_equiv e _ _ (fun a => by simp [F,a.property])

variable {y : P} {x z : Without y} {i j r : ℕ}

def Gain (hj : 0 < j) (a b : Projected x z i j) :=
  beforeSlot a ⊆ beforeSlot b ∧
  insert (letter hj a).val (beforeSlot a) ⊆ insert (letter hj b).val (beforeSlot b)

set_option maxHeartbeats 600000 in
theorem lift_pair (hj : 0 < j)
    (hr : 0 < ((fibre x z i j r).card : K)) (hs : 0 < ((fibre x z i j (r+1)).card : K))
    (w : M → Q) (p : M → ℕ) (inj : Function.Injective p) (ord : Ordered w p)
    (loose : SharpPoset.Commute.Loose (Set.range w)) (spaced : ∀ k l, p k + 1 ≠ p l)
    (e : ↥(fibre x z i j r) ≃ Ranked w p)
    (d : ↥(fibre x z i j (r+1)) ≃ Ranked w (fun m => p m + 1))
    (readBack : ∀ a b, (∀ m, earlier (e a).val (w m) ⊆ earlier (d b).val (w m)) →
      Gain hj a.val b.val) :
    Nonempty (Diagonal.Edge (uniform K hr).mass (uniform K hs).mass (Gain hj)) := by
  let S := fibre x z i j r
  let T := fibre x z i j (r+1)
  have ns : Nonempty ↥S := nonempty_coe_sort.mpr (card_pos.mp (Nat.cast_pos.mp hr))
  have nt : Nonempty ↥T := nonempty_coe_sort.mpr (card_pos.mp (Nat.cast_pos.mp hs))
  have := ns.map e
  have := nt.map d
  obtain ⟨μ,nn,row,col,nest⟩ := marked_shift K inj ord loose spaced
  let mass (a b : Projected x z i j) :=
    if ha : a ∈ S then if hb : b ∈ T then μ (e ⟨a,ha⟩) (d ⟨b,hb⟩) else 0 else 0
  refine ⟨⟨mass,?_,?_,?_,?_⟩⟩
  · intro a b
    unfold mass
    split_ifs <;> first | exact nn _ _ | exact le_rfl
  · intro a
    by_cases ha : a ∈ S
    · simp only [mass,dite_eq_left ha]
      refine (sum_encoded T d (μ (e ⟨a,ha⟩))).trans ?_
      rw [row,← Fintype.card_congr e,Fintype.card_coe]
      simp only [uniform,show a ∈ fibre x z i j r from ha,ite_true]
    simp only [mass,dite_eq_right ha,sum_const_zero]
    simp only [uniform,show a ∉ fibre x z i j r from ha,ite_false]
  · intro b
    by_cases hb : b ∈ T
    · simp only [mass,dite_eq_left hb]
      refine (sum_encoded S e (fun a => μ a (d ⟨b,hb⟩))).trans ?_
      rw [col,← Fintype.card_congr d,Fintype.card_coe]
      simp only [uniform,show b ∈ fibre x z i j (r+1) from hb,ite_true]
    simp only [mass,dite_eq_right hb,dite_eq_ite,ite_self,sum_const_zero]
    simp only [uniform,show b ∉ fibre x z i j (r+1) from hb,ite_false]
  intro a b pos
  unfold mass at pos
  split_ifs at pos with ha hb
  · exact readBack ⟨a,ha⟩ ⟨b,hb⟩ (nest _ _ pos)
  all_goals exact (lt_irrefl _ pos).elim

end
end SharpPoset.Separator
