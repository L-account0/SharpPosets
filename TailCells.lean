module

public import AuxMarks
public import Room

@[expose] public section

namespace SharpPoset
open Finset Extended Padding
open scoped Classical
noncomputable section
variable {P K : Type} [PartialOrder P] [Fintype P] [Field K] {x y z : P}

def tails (x y z : P) (w : ℤ → K) (r t : ℕ) (A : Finset P → Prop) :=
  ∑ f : Word P, if A (earlier f y) ∧ pos f x + r ≤ pos f y ∧ pos f y + t ≤ pos f z
    then w ((pos f y : ℤ) - r) else 0

namespace Extended
variable (h : x < y) (l : old h y < old h z)

theorem marks_regular : Regular (old l (fresh h)) (old l (old h y)) (fresh l) 0 0 := by
  refine ⟨?_,?_,Nat.zero_le _,Nat.zero_le _⟩
  · intro a
    cases a with
    | none =>
      have le : fresh h ≤ old h y := (show y ≤ y from le_rfl)
      exact iff_of_true (((between l).lower (lift l (fresh h))).mpr le) (show old h y ≤ old h y from le_rfl)
    | some b =>
      change old l (fresh h) < old l b ↔ old h y ≤ b
      rw [old_lt]
      cases b with
      | none =>
        change fresh h < fresh h ↔ y ≤ x
        exact iff_of_false (lt_irrefl _) (h.not_ge)
      | some c => exact (between h).upper (lift h c)
  intro a
  cases a with
  | none =>
    change fresh l < fresh l ↔ old h z ≤ old h y
    exact iff_of_false (lt_irrefl _) (l.not_ge)
  | some b => exact (between l).lower (lift l b)

private theorem select_slot {n : ℕ} (p : Fin n → Prop) (v : K) (q : Prop) [Decidable q]
    (uniq : ∀ i j, p i → p j → i = j) (exists_iff : (∃ i, p i) ↔ q) :
    (∑ i, if p i then v else 0) = if q then v else 0 := by
  by_cases ok : q
  · obtain ⟨i,hi⟩ := exists_iff.mpr ok
    rw [ite_eq_left ok,sum_eq_single i,ite_eq_left hi]
    · exact fun j _ ne => ite_eq_right (fun hj => ne (uniq _ _ hj hi))
    · simp
  rw [ite_eq_right ok]
  exact sum_eq_zero fun i _ => ite_eq_right (fun hi => ok (exists_iff.mp ⟨i,hi⟩))

theorem right_cell {a : P} (ay : a < y) (yz : y < z) (w : ℤ → K)
    (r t : ℕ) (ht : 0 < t) (A : Finset P → Prop) :
    cell (old yz a) (old yz y) (fresh yz) w r t (A ∘ restrictSet (old yz)) =
      ∑ f : Word P, if A (earlier f y) ∧ pos f y = pos f a + r ∧ pos f y+t ≤ pos f z
        then w (pos f a) else 0 := by
  unfold cell
  rw [sum_slots]
  apply sum_congr rfl
  intro f _
  have := pos_lt f ay
  refine Eq.trans ?_ (select_slot (n := pos f z - pos f y)
    (fun i => A (earlier f y) ∧ pos f y = pos f a + r ∧ 1+i.val = t)
    (w (pos f a)) (A (earlier f y) ∧ pos f y = pos f a + r ∧ pos f y + t ≤ pos f z) (by intros; apply Fin.ext; omega) ?_)
  · apply sum_congr rfl
    intro i _
    simp only [Function.comp_apply,earlier_map,weight,gaps,rank_pos,at_old,at_fresh,bump,
      ite_eq_left (show pos f a < pos f y + 1 + i.val by omega),
      ite_eq_left (show pos f y < pos f y + 1 + i.val by omega)]
    by_cases ha : A (earlier f y)
    · simp only [ha, true_and, ite_true]
      split_ifs <;> first | rfl | (congr 1; omega)
    · simp [ha]
  constructor
  · rintro ⟨i,ha,e,d⟩
    exact ⟨ha,e,by omega⟩
  · rintro ⟨ha,e,d⟩
    exact ⟨⟨t-1,by omega⟩,ha,e,by simp; omega⟩

theorem tail_cell (yz : y < z) (w : ℤ → K) (r t : ℕ) (hr : 0 < r) (ht : 0 < t)
    (A : Finset P → Prop) :
    cell (old l (fresh h)) (old l (old h y)) (fresh l) (translate w 1) r t
      ((A ∘ restrictSet (old h)) ∘ restrictSet (old l)) = tails x y z w r t A := by
  have ay : fresh h < old h y := ((between h).upper (lift h y)).mpr le_rfl
  rw [right_cell ay l _ _ _ ht (A ∘ restrictSet (old h)),sum_slots]
  unfold tails
  apply sum_congr rfl
  intro f _
  have := pos_lt f yz
  refine Eq.trans ?_ (select_slot (n := pos f y - pos f x)
    (fun i => A (earlier f y) ∧ pos f y = pos f x + i.val + r ∧ pos f y+t ≤ pos f z)
    (w ((pos f y : ℤ)-r)) (A (earlier f y) ∧ pos f x+r ≤ pos f y ∧ pos f y+t ≤ pos f z)
    (by intros; apply Fin.ext; omega) ?_)
  · apply sum_congr rfl
    intro i _
    simp only [Function.comp_apply,earlier_map,at_old,at_fresh,bump,translate,
      ite_eq_right (show ¬pos f y < pos f x + 1 + i.val by omega),
      ite_eq_right (show ¬pos f z < pos f x + 1 + i.val by omega)]
    by_cases ha : A (earlier f y)
    · simp only [ha, true_and]
      split_ifs <;> first | rfl | (congr 1; omega)
    · simp [ha]
  constructor
  · rintro ⟨i,ha,e,d⟩
    exact ⟨ha,by omega,d⟩
  · rintro ⟨ha,e,d⟩
    exact ⟨⟨pos f y-pos f x-r,by omega⟩,ha,by simp; omega,d⟩

end Extended

variable [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K]

def Bounds (T : ℕ → ℕ → (Finset P → Prop) → K) :=
  ∀ i j, 0 < i → 0 < j →
    (∀ A B, Compatible A B →
      T (i+1) j A * T i (j+1) (fun _ => True) ≤
      T i (j+1) B * T (i+1) j (fun _ => True)) ∧
    First (fun r t => T r t (fun _ => True)) i j

theorem tail_bounds (xy : x < y) (yz : y < z) (w : ℤ → K)
    (hw : ∀ a, 0 < w a) (lc : LogConcave w) : Bounds (tails x y z w) := by
  let l := (old_lt xy y z).mpr yz
  let F := table (old l (fresh xy)) (old l (old xy y)) (fresh l) (translate w 1)
  have total (r t : ℕ) (hr : 0 < r) (ht : 0 < t) :
      F r t = tails x y z w r t (fun _ => True) := by
    rw [← tail_cell xy l yz w r t hr ht]
    simp [F,cell,table,Function.comp_def]
  intro i j hi hj
  obtain ⟨hall,first⟩ := special (w := translate w 1) (marks_regular xy l) (fun a => hw (a-1))
    (translate_lc w 1 lc) i j hi hj
  constructor
  · intro A B compat
    have test := hall _ _ ((compat.restrict (old_inj xy)).restrict (old_inj l))
    rw [tail_cell xy l yz w _ _ (by omega) hj,tail_cell xy l yz w _ _ hi (by omega)] at test
    rw [← total i (j+1) hi (by omega),← total (i+1) j (by omega) hj]
    exact test
  simp only [First]
  rw [← total (i+2) j (by omega) hj,← total i (j+1) hi (by omega),
      ← total (i+1) j (by omega) hj,← total (i+1) (j+1) (by omega) (by omega)]
  exact first

end
end SharpPoset
