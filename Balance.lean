module

public import Shift

@[expose] public section

/-! Section 3. Detailed balance for the product of the block word counts.
Levels include singleton marks and possibly empty blocks. -/
namespace SharpPoset.Multi
open Finset Nesting Chain
open scoped Classical
noncomputable section
variable {P M K : Type} [PartialOrder P] [Fintype P] [Fintype M]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {w : M → P} {r : M → ℕ} {m : M} {a b c : P} {s : State w r}

abbrev Index (M : Type) [Fintype M] := Fin (2 * Fintype.card M + 1)

omit [Fintype P] in
theorem bound (s : State w r) (a : P) : level s a < 2 * Fintype.card M + 1 := by
  apply Nat.lt_succ_of_le
  calc
    _ ≤ ∑ _ : M, 2 := sum_le_sum fun _ _ => by unfold side; split_ifs <;> decide
    _ = _ := by simp [mul_comm]

def idx (s : State w r) (a : P) : Index M := ⟨level s a,bound s a⟩

def groupAt (s : State w r) (i : Index M) := univ.filter fun c => idx s c = i

omit [Fintype P] in
theorem same_idx (inj : Function.Injective r) :
    idx s a = idx s b ↔ ∀ n, side (w n) (s.val n) a = side (w n) (s.val n) b := by
  constructor
  · intro eq n
    have e : level s a = level s b := congrArg Fin.val eq
    exact le_antisymm (le_of_not_gt fun lt => e.not_gt (level_lt s inj n lt))
      (le_of_not_gt fun lt => e.symm.not_gt (level_lt s inj n lt))
  intro h
  exact Fin.ext (sum_congr rfl fun n _ => h n)

omit [Fintype P] in
theorem left_side (inj : Function.Injective r) (ha : a ∈ left s m) (n : M) :
    side (w n) (s.val n) a = if r n < r m then 2 else 0 := by
  obtain ⟨am,out⟩ := mem_filter.mp ha
  by_cases l : r n < r m
  · have h := out n l
    simp only [mem_insert,not_or] at h
    simp [side,h.1,h.2,l]
  rw [ite_eq_right l]
  by_cases e : n = m
  · subst n; simp [side,am]
  have lt : r m < r n := lt_of_le_of_ne (le_of_not_gt l) (fun h => e (inj h.symm))
  simp [side,s.property.chain m n lt (mem_insert_of_mem am)]

theorem right_side (inj : Function.Injective r) (hb : b ∈ right s m) (n : M) :
    side (w n) (s.val n) b = if r m < r n then 0 else 2 := by
  obtain ⟨up,ne,out⟩ := (Single.tail_mem _).mp hb
  by_cases l : r m < r n
  · simp [side,l,(mem_filter.mp up).2 n l]
  rw [ite_eq_right l]
  rcases (le_of_not_gt l).eq_or_lt with e|lt
  · rw [inj e]; simp [side,ne,out]
  have no : b ∉ insert (w n) (s.val n) := fun h => out (s.property.chain n m lt h)
  simp only [mem_insert,not_or] at no
  simp [side,no.1,no.2]

theorem left_group (inj : Function.Injective r) (ha : a ∈ left s m) :
    groupAt s (idx s a) = left s m := by
  ext d
  rw [groupAt,mem_filter,and_iff_right (mem_univ _),same_idx inj]
  constructor
  · intro h
    have eq (n : M) := (h n).trans (left_side inj ha n)
    have dm := eq m
    simp only [side,lt_self_iff_false,ite_false] at dm
    refine mem_filter.mpr ⟨by split_ifs at dm; grind,?_⟩
    intro n lt
    have dn := eq n
    rw [ite_eq_left lt] at dn
    simp only [side] at dn
    simp only [mem_insert]
    split_ifs at dn <;> grind
  intro hd n
  rw [left_side inj hd,left_side inj ha]

theorem right_group (inj : Function.Injective r) (hb : b ∈ right s m) :
    groupAt s (idx s b) = right s m := by
  ext d
  rw [groupAt,mem_filter,and_iff_right (mem_univ _),same_idx inj]
  constructor
  · intro h
    have eq (n : M) := (h n).trans (right_side inj hb n)
    have dm := eq m
    simp only [side,lt_self_iff_false,ite_false] at dm
    refine (Single.tail_mem _).mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_,?_⟩
    · intro n lt
      have dn := eq n
      rw [ite_eq_left lt] at dn
      unfold side at dn
      split_ifs at dn; grind
    · split_ifs at dm <;> grind
    · split_ifs at dm <;> grind
  intro hd n
  rw [right_side inj hd,right_side inj hb]


variable (inj : Function.Injective r) (h : Move s m a b)
include inj h

theorem distinct : idx s a ≠ idx s b := by
  intro e
  have eq := (same_idx inj).mp e m
  have hb : b ∈ right s m := Single.tail_hit h.swap
  rw [left_side inj h.fromLeft,right_side inj hb] at eq
  simp at eq

theorem cross_left : idx (moved s h) b = idx s a := by
  apply Fin.ext
  apply sum_congr rfl
  intro n _
  exact (left_side inj (reverse s h).fromLeft n).trans (left_side inj h.fromLeft n).symm

theorem cross_right : idx (moved s h) a = idx s b := by
  have ha : a ∈ right (moved s h) m := Single.tail_hit (reverse s h).swap
  have hb : b ∈ right s m := Single.tail_hit h.swap
  exact Fin.ext (sum_congr rfl fun n _ =>
    (right_side inj ha n).trans (right_side inj hb n).symm)

omit inj in
theorem fixed_idx (ca : c ≠ a) (cb : c ≠ b) : idx (moved s h) c = idx s c := by
  apply Fin.ext
  apply sum_congr rfl
  intro n _
  by_cases e : n = m
  · subst n
    rw [moved_here]
    simp [Single.replace,side,ca,cb]
  rw [moved_away _ _ e]

theorem stable (i : Index M) (ia : i ≠ idx s a) (ib : i ≠ idx s b) :
    groupAt (moved s h) i = groupAt s i := by
  ext d
  simp only [groupAt,mem_filter,mem_univ,true_and]
  by_cases da : d = a
  · subst d; rw [cross_right inj h]; simp [ia.symm,ib.symm]
  by_cases db : d = b
  · subst d; rw [cross_left inj h]; simp [ia.symm,ib.symm]
  rw [fixed_idx h da db]

theorem erase_left : (left (moved s h) m).erase b = (left s m).erase a := by
  rw [← left_group inj (reverse s h).fromLeft,← left_group inj h.fromLeft,cross_left inj h]
  ext d
  simp only [mem_erase,groupAt,mem_filter,mem_univ,true_and]
  have ne := distinct inj h
  by_cases da : d = a
  · subst d; rw [cross_right inj h]; simp [ne.symm]
  by_cases db : d = b
  · subst d; simp [ne.symm]
  rw [fixed_idx h da db]
  simp [da,db]

omit inj in
theorem erase_right : (right (moved s h) m).erase a = (right s m).erase b := by
  rw [right,ceiling_eq,moved_here]
  exact (Single.cores h.swap).2.1

omit inj in
theorem intensity_ratio :
    intensity (blocks K w r) s (m,some a,some b) =
      ((Single.count ((left s m).erase a) : K) / Single.count (left s m)) *
      ((Single.count ((right s m).erase b) : K) / Single.count (right s m)) := by
  have ha := h.fromLeft
  have hb : b ∈ right s m := Single.tail_hit h.swap
  have l : Single.Allowed (⟨a,ha⟩ : ↥(left s m)) false :=
    fun d => h.swap.last.2 _ (mem_filter.mp d.property).1
  have u : Single.Allowed (⟨b,hb⟩ : ↥(right s m)) true := by
    intro d lt
    have t := (Single.tail_mem _).mp d.property
    exact (h.swap.first.2.2 d.val lt).elim t.2.2 t.2.1
  change Single.lawOn K (left s m) false (some a) * Single.lawOn K (right s m) true (some b) = _
  simp only [Single.lawOn,dite_eq_left ha,dite_eq_left hb,Single.ratio ha l,Single.ratio hb u]


omit inj h

def weight (K : Type) [Field K] (s : State w r) :=
  ∏ i : Index M, (Single.count (groupAt s i) : K)

theorem weight_pos (s : State w r) : 0 < weight K s :=
  by
    unfold weight
    induction (univ : Finset (Index M)) using Finset.induction_on with
    | empty => simp
    | @insert i u hi ih => rw [prod_insert hi]; exact mul_pos (Single.count_pos _) ih

include inj h in
theorem flow :
    weight K s * intensity (blocks K w r) s (m,some a,some b) =
      (∏ i ∈ (univ.erase (idx s a)).erase (idx s b), (Single.count (groupAt s i) : K)) *
      ((Single.count ((left s m).erase a) : K) * Single.count ((right s m).erase b)) := by
  have hb : b ∈ right s m := Single.tail_hit h.swap
  have mem : idx s b ∈ univ.erase (idx s a) :=
    mem_erase.mpr ⟨(distinct inj h).symm,mem_univ _⟩
  rw [weight,← prod_erase_mul _ _ (mem_univ (idx s a)),← prod_erase_mul _ _ mem,
    left_group inj h.fromLeft,right_group inj hb,intensity_ratio h]
  rw [mul_assoc _ _ (Single.count (left s m) : K),mul_comm (Single.count (right s m) : K),
    mul_assoc,mul_mul_mul_comm (Single.count (left s m) : K),
    mul_div_cancel₀ _ (Single.count_pos _).ne',mul_div_cancel₀ _ (Single.count_pos _).ne']

include inj h in
theorem flow_equal :
    weight K s * intensity (blocks K w r) s (m,some a,some b) =
    weight K (moved s h) * intensity (blocks K w r) (moved s h) (m,some b,some a) := by
  rw [flow inj h,flow inj (reverse s h),erase_left inj h,erase_right h,
    cross_left inj h,cross_right inj h]
  apply congrArg (· * _)
  apply prod_congr rfl
  intro i hi
  obtain ⟨ib,ha⟩ := mem_erase.mp hi
  rw [stable inj h i (mem_erase.mp ha).1 ib]

def flipPair (M P : Type) : Proposal M P ≃ Proposal M P :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)

include inj in
theorem back (s t : State w r) (ne : s ≠ t) (i : Proposal M P)
    (e : t = step s i) :
    s = step t (flipPair M P i) ∧
    weight K s * intensity (blocks K w r) s i =
      weight K t * intensity (blocks K w r) t (flipPair M P i) := by
  rcases i with ⟨m,_|a,_|b⟩ <;> try exact (ne e.symm).elim
  by_cases ok : Move s m a b
  · have te : t = moved s ok := by simpa only [step,dite_eq_left ok,moved] using e
    rw [te]
    refine ⟨?_,flow_equal inj ok⟩
    change s = step (moved s ok) (m,some b,some a)
    simp only [step,dite_eq_left (reverse s ok)]
    exact (undo s ok).symm
  exact (ne (by simpa only [step,dite_eq_right ok] using e.symm)).elim

include inj in
theorem balance (s t : State w r) :
    weight K s * rates step (intensity (blocks K w r)) s t =
    weight K t * rates step (intensity (blocks K w r)) t s := by
  by_cases ne : s = t
  · subst t; rfl
  unfold rates
  rw [mul_sum,mul_sum]
  apply Fintype.sum_equiv (flipPair M P)
  intro i
  unfold jump
  by_cases e : t = step s i
  · obtain ⟨rev,eq⟩ := back (K := K) inj s t ne i e
    rw [ite_eq_left e,ite_eq_left rev,eq]
  have hn : s ≠ step t (flipPair M P i) :=
    fun rev => e (back (K := K) inj t s (Ne.symm ne) _ rev).1
  rw [ite_eq_right e,ite_eq_right hn,mul_zero,mul_zero]


def law (K : Type) [Field K] (s : State w r) :=
  weight K s / ∑ t : State w r, weight K t

variable {f g : Word P}

include inj in
theorem equilibrium (base : Fits w r f) (loose : SharpPoset.Commute.Loose (Set.range w))
    (spaced : ∀ i j, r i + 1 ≠ r j) :
    Equilibrium step (intensity (blocks K w r)) (law K) := by
  let _ : Nonempty (State w r) := ⟨⟨_,state_of base⟩⟩
  have pos : 0 < ∑ t : State w r, weight K t :=
    sum_pos (fun _ _ => weight_pos _) univ_nonempty
  refine equilibrium_of_balance inj base loose spaced _ (fun s => div_pos (weight_pos s) pos) ?_ ?_
  · simp only [law,div_eq_mul_inv,← sum_mul]
    exact mul_inv_cancel₀ pos.ne'
  intro s t
  rw [law,law,div_mul_eq_mul_div,div_mul_eq_mul_div,balance inj]

include inj in
theorem block_laws (ord : Ordered w r) (base : Fits w r f)
    (later : Fits w (fun m => r m + 1) g)
    (loose : SharpPoset.Commute.Loose (Set.range w))
    (spaced : ∀ i j, r i + 1 ≠ r j) :
    ∃ π : State w r → State w (fun m => r m + 1) → K,
      (∀ x y, 0 ≤ π x y) ∧ (∀ x, ∑ y, π x y = law K x) ∧
      (∀ y, ∑ x, π x y = law K y) ∧
      (∀ x y, 0 < π x y → ∀ m, x.val m ⊆ y.val m) := by
  apply couple inj ord _ _ (equilibrium inj base loose spaced)
  apply equilibrium (shift_inj inj 1) later loose
  intro i j e
  exact spaced i j (Nat.add_right_cancel e)

end
end SharpPoset.Multi
