module

public import Coupling

@[expose] public section

/-! Section 4, ordering the exterior ranks. The two classes have the same
outer distance, so the rank of z indexes exactly the same slices as the
prefix length. Keep a common event through successive conditionings. -/
namespace SharpPoset
open Finset HallStep
open scoped Classical
noncomputable section
variable {P K : Type} [PartialOrder P] [Fintype P]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

inductive Mask (y z : P) : (Word P → Prop) → Prop where
  | all : Mask y z (fun _ => True)
  | yes {A} (prev : Mask y z A) (u : ↥(indices P)) :
      Mask y z (fun a => A a ∧ u.val ∈ features y z a)
  | no {A} (prev : Mask y z A) (u : ↥(indices P)) :
      Mask y z (fun a => A a ∧ u.val ∉ features y z a)

def masked (p : Word P → K) (A : Word P → Prop) (a : Word P) :=
  if A a then p a else 0

theorem common_mask {y z : P} {p₀ q₀ p q : Law (Word P) K}
    (h : Reach y z p₀ q₀ p q) :
    ∃ A, Mask y z A ∧ ∃ c d : K, 0 < c ∧ 0 < d ∧
      (∀ a, p.mass a = c * masked p₀.mass A a) ∧
      (∀ a, q.mass a = d * masked q₀.mass A a) := by
  induction h with
  | base =>
    exact ⟨_, .all, 1, 1, zero_lt_one, zero_lt_one,
      fun a => by simp [masked], fun a => by simp [masked]⟩
  | @step p q prev u X tested hx hp hq ih =>
    obtain ⟨A, hm, c, d, hc, hd, ep, eq⟩ := ih
    have step (B : Word P → Prop) (hb : Mask y z (fun a => A a ∧ B a))
        (ind : ∀ a, X a = if B a then 1 else 0) :
        ∃ M, Mask y z M ∧ ∃ e f : K, 0 < e ∧ 0 < f ∧
          (∀ a, (restrictLaw p X hx hp).mass a = e * masked p₀.mass M a) ∧
          (∀ a, (restrictLaw q X hx hq).mass a = f * masked q₀.mass M a) := by
      refine ⟨_, hb, c / p.mean X, d / q.mean X, div_pos hc hp, div_pos hd hq, ?_, ?_⟩
      · intro a
        change p.mass a * X a / p.mean X = _
        rw [ep, ind]
        by_cases ha : A a <;> by_cases hba : B a <;> simp [masked, ha, hba]; ring
      · intro a
        change q.mass a * X a / q.mean X = _
        rw [eq, ind]
        by_cases ha : A a <;> by_cases hba : B a <;> simp [masked, ha, hba]; ring
    rcases tested with rfl | rfl
    · exact step _ (.yes hm u) (fun a => by simp [test, flag])
    · exact step _ (.no hm u) (fun a => by
        by_cases hu : u.val ∈ features y z a <;> simp [test, flag, hu])

def slice (z : P) (p : Word P → K) (r : ℕ) :=
  ∑ a, if rank a z = r then p a else 0

def Anchor (z : P) (p q : Word P → K) :=
  ∀ r s : ℕ, r < s → slice z q r * slice z p s ≤ slice z p r * slice z q s

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem slice_factor (z : P) (p q : Word P → K) (r : ℕ) (c : K)
    (h : ∀ a, rank a z = r → p a = c * q a) :
    slice z p r = c * slice z q r := by
  unfold slice
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : rank a z = r
  · simp [ha, h a ha]
  simp [ha]

theorem anchor_scale (z : P) (p q p' q' : Word P → K)
    (h : Anchor z p q) (c d : K) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (w : ℕ → K) (hw : ∀ r, 0 ≤ w r)
    (ep : ∀ r, slice z p' r = c * w r * slice z p r)
    (eq : ∀ r, slice z q' r = d * w r * slice z q r) :
    Anchor z p' q' := by
  intro r s hrs
  rw [eq, ep, ep, eq]
  have le := mul_le_mul_of_nonneg_left (h r s hrs)
    (mul_nonneg (mul_nonneg hc hd) (mul_nonneg (hw r) (hw s)))
  linarith only [le]

theorem rank_bound (z : P) (a : Word P) : rank a z ≤ Fintype.card P := by
  have := rank_reverse a z
  have h : 1 ≤ rank (reverseWord a) (OrderDual.toDual z) := Nat.le_add_right _ _
  omega

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem by_rank (z : P) (p : Word P → K) (f : ℕ → K) :
    ∑ a, p a * f (rank a z) =
      ∑ r ∈ range (Fintype.card P + 1), slice z p r * f r := by
  simp only [slice, sum_mul]
  rw [sum_comm (s := range _)]
  refine sum_congr rfl fun a _ => ?_
  simp [ite_mul, mem_range, Nat.lt_succ_of_le (rank_bound z a)]

/-- Cross-multiply the two sides of a threshold and use normalization.
The argument does not divide by a slice count. -/
theorem anchor_tail (z : P) (p q : Law (Word P) K) (h : Anchor z p.mass q.mass) (t : ℕ) :
    q.mean (fun a => if t < Fintype.card P - rank a z then 1 else 0) ≤
    p.mean (fun a => if t < Fintype.card P - rank a z then 1 else 0) := by
  let U := range (Fintype.card P + 1)
  let G := fun r => t < Fintype.card P - r
  let A := U.filter G
  let B := U.filter (fun r => ¬ G r)
  have total (l : Law (Word P) K) :
      ∑ r ∈ B, slice z l.mass r = 1 - ∑ r ∈ A, slice z l.mass r := by
    have eq := by_rank z l.mass (fun _ => 1)
    simp only [mul_one, l.total] at eq
    have both : ∑ r ∈ A, slice z l.mass r + ∑ r ∈ B, slice z l.mass r = 1 :=
      (sum_filter_add_sum_filter_not U G _).trans eq.symm
    exact eq_sub_of_add_eq (by rw [add_comm]; exact both)
  have event (l : Law (Word P) K) :
      l.mean (fun a => if t < Fintype.card P - rank a z then 1 else 0) =
        ∑ r ∈ A, slice z l.mass r := by
    unfold Law.mean
    rw [by_rank z l.mass (fun r => if t < Fintype.card P - r then 1 else 0)]
    simp only [mul_ite, mul_zero, mul_one, ← sum_filter]
    rfl
  have pair : (∑ r ∈ A, slice z q.mass r) * (∑ s ∈ B, slice z p.mass s) ≤
      (∑ r ∈ A, slice z p.mass r) * (∑ s ∈ B, slice z q.mass s) := by
    rw [sum_mul, sum_mul]
    refine sum_le_sum fun r hr => ?_
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun s hs => h r s ?_
    have h₁ : t < Fintype.card P - r := (mem_filter.mp hr).2
    have h₂ : ¬ t < Fintype.card P - s := (mem_filter.mp hs).2
    omega
  rw [total, total] at pair
  rw [event, event]
  linarith only [pair]

def countAt (x y z : P) (i j : ℕ) (A : Word P → Prop) (a : Word P) : K :=
  if A a ∧ gaps x y z i j a then 1 else 0

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem law_slice (x y z : P) (w : ℤ → K) (i j : ℕ) (A : Word P → Prop)
    (c : K) (p : Word P → K) (ep : ∀ a, p a = c * masked (law x y z w i j) A a)
    (r : ℕ) :
    slice z p r = (c / table x y z w i j) * w ((r : ℤ) - (i+j : ℕ) - 1) *
      slice z (countAt x y z i j A) r := by
  apply slice_factor
  intro a ha
  rw [ep]
  by_cases hm : A a
  · by_cases hg : gaps x y z i j a
    · have e : (rank a x : ℤ) - 1 = (r : ℤ) - (i+j : ℕ) - 1 := by
        unfold gaps at hg
        omega
      simp [masked, law, weight, countAt, hm, hg, e]
      ring
    simp [masked, law, weight, countAt, hm, hg]
  simp [masked, countAt, hm]

theorem reached_anchor (x y z : P) (w : ℤ → K) (hw : ∀ a, 0 ≤ w a) (i j : ℕ)
    (hq : 0 < table x y z w i (j+1)) (hp : 0 < table x y z w (i+1) j)
    (anchor : ∀ A, Mask y z A → Anchor z (countAt (K := K) x y z (i+1) j A)
      (countAt x y z i (j+1) A))
    (p q : Law (Word P) K)
    (reach : Reach y z (wordLaw x y z w hw (i+1) j hp) (wordLaw x y z w hw i (j+1) hq) p q) :
    Anchor z p.mass q.mass := by
  obtain ⟨A, hm, c, d, hc, hd, ep, eq⟩ := common_mask reach
  refine anchor_scale z _ _ _ _ (anchor A hm) _ _ (div_nonneg hc.le hp.le)
    (div_nonneg hd.le hq.le) (fun r => w ((r : ℤ) - (i+(j+1) : ℕ) - 1))
    (fun _ => hw _) ?_ (law_slice x y z w i (j+1) A d q.mass eq)
  intro r
  have e := law_slice x y z w (i+1) j A c p.mass ep r
  rw [show i+1+j = i+(j+1) by omega] at e
  exact e

inductive CutMask (y : P) : (Word P → Prop) → Prop where
  | all : CutMask y (fun _ => True)
  | yes {A} (prev : CutMask y A) (c : P) : CutMask y (fun a => A a ∧ c ∈ cut y a)
  | no {A} (prev : CutMask y A) (c : P) : CutMask y (fun a => A a ∧ c ∉ cut y a)

theorem split_mask {y z : P} {A : Word P → Prop} (h : Mask y z A) :
    ∃ B, CutMask y B ∧ ∃ D : ℕ → Prop, ∀ a, A a ↔ B a ∧ D (rank a z) := by
  induction h with
  | all => exact ⟨_, .all, fun _ => True, fun _ => by simp⟩
  | yes _ u ih =>
    obtain ⟨B,hB,D,e⟩ := ih
    obtain ⟨c|t,_⟩ := u
    · exact ⟨_, .yes hB c, D, fun a => by simp [e, features, and_assoc, and_left_comm, and_comm]⟩
    · exact ⟨_, hB, fun r => D r ∧ t < Fintype.card P - r,
        fun a => by simp [e, features, and_assoc]⟩
  | no _ u ih =>
    obtain ⟨B,hB,D,e⟩ := ih
    obtain ⟨c|t,_⟩ := u
    · exact ⟨_, .no hB c, D, fun a => by simp [e, features, and_assoc, and_left_comm, and_comm]⟩
    · exact ⟨_, hB, fun r => D r ∧ ¬ t < Fintype.card P - r,
        fun a => by simp [e, features, and_assoc]⟩

theorem mask_anchor (x y z : P) (i j : ℕ)
    (anchor : ∀ B, CutMask y B → Anchor z (countAt (K := K) x y z (i+1) j B)
      (countAt x y z i (j+1) B)) (A : Word P → Prop) (h : Mask y z A) :
    Anchor z (countAt (K := K) x y z (i+1) j A) (countAt x y z i (j+1) A) := by
  obtain ⟨B,hB,D,e⟩ := split_mask h
  have eval (k l r : ℕ) :
      slice z (countAt (K := K) x y z k l A) r =
        1 * (if D r then 1 else 0) * slice z (countAt x y z k l B) r := by
    apply slice_factor
    intro a ha
    by_cases hr : D r <;> simp [countAt, e, ha, hr]
  exact anchor_scale z _ _ _ _ (anchor B hB) 1 1 zero_le_one zero_le_one
    (fun r => if D r then 1 else 0) (fun r => by split <;> simp) (eval _ _) (eval _ _)

def letter (y c : P) (a : Word P) : K := if c ∈ cut y a then 1 else 0

theorem adjacent_of_anchor_and_membership (x y z : P) (w : ℤ → K) (hw : ∀ a, 0 ≤ w a)
    (anchor : ∀ i j : ℕ, 0 < i → 0 < j → ∀ B, CutMask y B →
      Anchor z (countAt (K := K) x y z (i+1) j B) (countAt x y z i (j+1) B))
    (member : ∀ i j : ℕ, 0 < i → 0 < j →
      ∀ (hq : 0 < table x y z w i (j+1)) (hp : 0 < table x y z w (i+1) j),
      ∀ p q, Reach y z (wordLaw x y z w hw (i+1) j hp)
        (wordLaw x y z w hw i (j+1) hq) p q →
      ∀ c, q.mean (letter y c) ≤ p.mean (letter y c)) :
    Adjacent x y z w := by
  apply adjacent_of_comparisons x y z w hw
  rintro i j hi hj hq hp p q reach ⟨c|t,_⟩
  · simpa [Law.mean, letter, test, flag, features] using member i j hi hj hq hp p q reach c
  · have h := reached_anchor x y z w hw i j hq hp
      (mask_anchor x y z i j (anchor i j hi hj)) p q reach
    simpa [Law.mean, test, flag, features] using anchor_tail z p q h t


variable {S : Type} [Fintype S]

private theorem mean_increase (p q : Law S K) (f : S → K) {R : S → S → Prop}
    (e : Diagonal.Edge p.mass q.mass R) (inc : ∀ a b, R a b → f a ≤ f b) :
    p.mean f ≤ q.mean f := by
  calc
    _ = ∑ a, ∑ b, e.mass a b * f a := by simp only [← sum_mul, e.row, Law.mean]
    _ ≤ ∑ a, ∑ b, e.mass a b * f b := by
      refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
      rcases (e.nn a b).eq_or_lt with hz | pos
      · simp [← hz]
      exact mul_le_mul_of_nonneg_left (inc a b (e.legal a b pos)) pos.le
    _ = _ := by rw [sum_comm]; simp only [← sum_mul, e.col, Law.mean]

/-- The distinguished slot changes from a letter that is not a successor
to a letter that is not a predecessor. A projected word allows Q exactly
when its slot is not a predecessor and P when it is not a successor. -/
def SlotStep (pred succ : P → Prop) (a b : P) :=
  a = b ∨ (¬ succ a ∧ ¬ pred b)

def canPlace (blocked : P → Prop) (v : S → P) (a : S) : K :=
  if blocked (v a) then 0 else 1

omit [PartialOrder P] [Fintype P] in
theorem slot_order (pred succ : P → Prop) (v : S → P) (p q : Law S K)
    (e : Diagonal.Edge p.mass q.mass (fun a b => SlotStep pred succ (v a) (v b))) :
    p.mean (canPlace pred v) ≤ q.mean (canPlace pred v) ∧
    q.mean (canPlace succ v) ≤ p.mean (canPlace succ v) := by
  constructor
  · apply mean_increase p q _ e
    intro a b h
    rcases h with eq | ⟨_,hb⟩
    · simp [canPlace, eq]
    · unfold canPlace
      rw [ite_eq_right hb]
      split <;> simp
  · let rev : Diagonal.Edge q.mass p.mass (fun b a => SlotStep pred succ (v a) (v b)) :=
      ⟨fun b a => e.mass a b, fun b a => e.nn a b, e.col, e.row, fun b a => e.legal a b⟩
    apply mean_increase q p _ rev
    intro b a h
    rcases h with eq | ⟨ha,_⟩
    · simp [canPlace, eq]
    · unfold canPlace
      rw [ite_eq_right ha]
      split <;> simp

/-- Local separator couplings imply the anchor across arbitrary distances.
Projected laws are only required on the positive support of M. -/
theorem anchor_of_slots (z : P) (p q : Word P → K) (M : ℕ → K)
    (pred succ : P → Prop) (v : S → P) (L : ∀ r, 0 < M r → Law S K)
    (nn : ∀ r, 0 ≤ M r)
    (interval : ∀ r s t, 0 < M r → 0 < M s → r ≤ t → t ≤ s → 0 < M t)
    (absent : ∀ r, M r = 0 → slice z p r = 0 ∧ slice z q r = 0)
    (counts : ∀ r (hr : 0 < M r),
      slice z p r = M r * (L r hr).mean (canPlace succ v) ∧
      slice z q r = M r * (L r hr).mean (canPlace pred v))
    (step : ∀ r (hr : 0 < M r) (hs : 0 < M (r+1)),
      Nonempty (Diagonal.Edge (L r hr).mass (L (r+1) hs).mass
        (fun a b => SlotStep pred succ (v a) (v b)))) :
    Anchor z p q := by
  intro r s hrs
  rcases (nn r).eq_or_lt with h | hr
  · obtain ⟨a,b⟩ := absent r h.symm
    simp [a,b]
  rcases (nn s).eq_or_lt with h | hs
  · obtain ⟨a,b⟩ := absent s h.symm
    simp [a,b]
  have mono (t : ℕ) (lo : r ≤ t) (hi : t ≤ s) (ht : 0 < M t) :
      (L r hr).mean (canPlace pred v) ≤ (L t ht).mean (canPlace pred v) ∧
      (L t ht).mean (canPlace succ v) ≤ (L r hr).mean (canPlace succ v) := by
    induction t, lo using Nat.le_induction with
    | base => exact ⟨le_rfl,le_rfl⟩
    | succ t h ih =>
      have hts := Nat.le_of_succ_le hi
      have pos := interval r s t hr hs h hts
      obtain ⟨a,b⟩ := ih hts pos
      obtain ⟨e⟩ := step t pos ht
      obtain ⟨c,d⟩ := slot_order pred succ v _ _ e
      exact ⟨a.trans c, d.trans b⟩
  have nonneg (l : Law S K) (u : P → Prop) : 0 ≤ l.mean (canPlace u v) := by
    apply sum_nonneg
    intro a _
    apply mul_nonneg (l.nonneg a)
    unfold canPlace
    split <;> simp
  obtain ⟨a,b⟩ := mono s hrs.le le_rfl hs
  have key := mul_le_mul_of_nonneg_left
    (mul_le_mul a b (nonneg _ _) (nonneg _ _)) (mul_nonneg hr.le hs.le)
  rw [(counts r hr).2, (counts s hs).1, (counts r hr).1, (counts s hs).2]
  linarith only [key]

omit [PartialOrder P] [Fintype P] in
/-- L and U are the old letters before the two separators. Every
predecessor must be before the right separator and every successor
after the left one. -/
theorem slot_of_nesting (pred succ : P → Prop) (a b : P)
    (L L' : Finset P) (h : L ⊆ L') (upper : insert a L ⊆ insert b L')
    (fresh : b ∉ L') (left : ∀ c ∈ L', ¬ succ c)
    (right : ∀ c, pred c → c ∈ insert a L) : SlotStep pred succ a b := by
  by_cases eq : a = b
  · exact .inl eq
  right
  constructor
  · exact left a ((mem_insert.mp (upper (mem_insert_self _ _))).resolve_left eq)
  · intro hb
    exact fresh (h ((mem_insert.mp (right b hb)).resolve_left (Ne.symm eq)))

end
end SharpPoset
