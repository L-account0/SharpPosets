module

public import Diagonal
public import Transport
public import HallStep

@[expose] public section

/-! Section 4. Pass from inequalities for families of cuts to word laws.
Apply transport directly on words, saturating each tested family by its cuts. -/
namespace SharpPoset
open Finset
open scoped Classical
variable {P K : Type} [PartialOrder P] [Fintype P]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def Allowed (I J : Finset P) := I ⊆ J ∧ (J \ I).card ≤ 1

noncomputable def family (y : P) (A : Finset (Finset P)) :=
  univ.filter fun a : Word P => cut y a ∈ A

noncomputable def neighbors (y : P) (A : Finset (Finset P)) :=
  univ.filter fun b : Word P => ∃ J ∈ A, Allowed (cut y b) J

def CutHall (y : P) (p q : Word P → K) :=
  ∀ A, ∑ a ∈ family y A, p a ≤ ∑ b ∈ neighbors y A, q b

theorem edge_of_cutHall (y : P) (p q : Word P → K)
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ b, 0 ≤ q b)
    (total : ∑ a, p a = ∑ b, q b) (hall : CutHall y p q) :
    Nonempty (Diagonal.Edge q p (move y)) := by
  let E := univ.filter fun e : Word P × Word P => move y e.2 e.1
  have h : Transport.Hall E p q := by
    intro U V closed
    let A := U.image (cut y)
    have left : U ⊆ family y A := fun a ha =>
      mem_filter.mpr ⟨mem_univ _, mem_image_of_mem _ ha⟩
    have right : neighbors y A ⊆ V := by
      intro b hb
      obtain ⟨J,hJ,hbJ⟩ := (mem_filter.mp hb).2
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hJ
      exact closed a ha b (mem_filter.mpr ⟨mem_univ _, hbJ⟩)
    exact (sum_le_sum_of_subset_of_nonneg left (fun a _ _ => hp a)).trans
      ((hall A).trans (sum_le_sum_of_subset_of_nonneg right (fun b _ _ => hq b)))
  obtain ⟨m, nn, row, col, legal⟩ := Transport.transport E p q hp hq total h
  exact ⟨⟨fun b a => m a b, fun b a => nn a b, col, row,
    fun b a hab => (mem_filter.mp (legal a b hab)).2⟩⟩

theorem law_nn (x y z : P) (w : ℤ → K) (hw : ∀ a, 0 ≤ w a) (i j : ℕ) (a : Word P) :
    0 ≤ law x y z w i j a := by
  apply div_nonneg _ (table_nonneg _ _ _ _ hw i j)
  unfold weight
  split
  · apply hw
  · exact le_rfl

theorem adjacent_of_hall (x y z : P) (w : ℤ → K) (hw : ∀ a, 0 ≤ w a)
    (hall : ∀ i j : ℕ, 0 < i → 0 < j →
      0 < table x y z w i (j+1) → 0 < table x y z w (i+1) j →
      CutHall y (law x y z w (i+1) j) (law x y z w i (j+1))) :
    Adjacent x y z w := by
  intro i j hi hj hq hp
  exact edge_of_cutHall y _ _ (law_nn _ _ _ _ hw _ _) (law_nn _ _ _ _ hw _ _)
    ((normalized _ _ _ _ _ _ hp).trans (normalized _ _ _ _ _ _ hq).symm)
    (hall i j hi hj hq hp)


open HallStep
variable {S I : Type} [Fintype S] [Fintype I]

noncomputable def flag (A : Finset S) (a : S) : K := if a ∈ A then 1 else 0

omit [IsStrictOrderedRing K] in
private theorem flag_mean (p : Law S K) (A : Finset S) :
    p.mean (flag A) = ∑ a ∈ A, p.mass a := by
  unfold Law.mean flag
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
  rw [show univ.filter (fun a => a ∈ A) = A by ext; simp]

/-- A conditional coupling multiplied by the product of its two branch
probabilities. If either probability vanishes, the zero matrix suffices. -/
def Branch (R : S → S → Prop) (p q : Law S K) (X Y : S → K) :=
  Nonempty (Diagonal.Edge (fun a => p.mass a * X a * q.mean Y)
    (fun b => q.mass b * Y b * p.mean X) R)

private theorem branch_le {R : S → S → Prop} (p q : Law S K) (X Y : S → K)
    (h : Branch R p q X Y) (A B : Finset S)
    (closed : ∀ a b, R a b → a ∈ A → b ∈ B) :
    p.mean (fun a => flag A a * X a) * q.mean Y ≤
    q.mean (fun b => flag B b * Y b) * p.mean X := by
  obtain ⟨m⟩ := h
  calc
    _ = ∑ a, ∑ b, m.mass a b * flag A a := by
      simp only [← sum_mul, m.row, Law.mean]
      rw [sum_mul]
      refine sum_congr rfl fun a _ => ?_
      ring
    _ ≤ ∑ a, ∑ b, m.mass a b * flag B b := by
      refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
      rcases (m.nn a b).eq_or_lt with hz | pos
      · simp [← hz]
      apply mul_le_mul_of_nonneg_left _ pos.le
      by_cases ha : a ∈ A
      · simp [flag, ha, closed a b (m.legal a b pos) ha]
      · simp only [flag, ite_eq_right ha]
        split <;> simp
    _ = _ := by
      rw [sum_comm]
      simp only [← sum_mul, m.col, Law.mean]
      rw [sum_mul]
      refine sum_congr rfl fun b _ => ?_
      ring

omit [IsStrictOrderedRing K] in
private theorem complement (p : Law S K) (X : S → K) :
    p.mean (fun a => 1 - X a) = 1 - p.mean X := by
  simp only [Law.mean, mul_sub, mul_one, sum_sub_distrib, p.total]

omit [IsStrictOrderedRing K] in
private theorem restrict_complement (p : Law S K) (A X : S → K) :
    p.mean (fun a => A a * (1 - X a)) = p.mean A - p.mean (fun a => A a * X a) := by
  simp only [Law.mean, mul_sub, mul_one, sum_sub_distrib]

theorem edge_of_branches (y : P) (p q : Law (Word P) K)
    (X Y : I → Word P → K) (k : K)
    (hx : ∀ i s, 0 ≤ X i s ∧ X i s ≤ 1)
    (hsum : ∀ s, 0 < p.mass s → ∑ i, X i s = k)
    (varies : ∃ i, 0 < p.mean (X i) ∧ p.mean (X i) < 1)
    (order : ∀ i, q.mean (Y i) ≤ p.mean (X i))
    (one : ∀ i, Branch (fun a b => move y b a) p q (X i) (Y i))
    (zero : ∀ i, Branch (fun a b => move y b a) p q
      (fun a => 1 - X i a) (fun b => 1 - Y i b)) :
    Nonempty (Diagonal.Edge q.mass p.mass (move y)) := by
  apply edge_of_cutHall y _ _ p.nonneg q.nonneg (p.total.trans q.total.symm)
  intro A
  rw [← flag_mean p, ← flag_mean q]
  have closed : ∀ a b, move y b a → a ∈ family y A → b ∈ neighbors y A :=
    fun a b hab ha => mem_filter.mpr ⟨mem_univ _, cut y a, (mem_filter.mp ha).2, hab⟩
  refine hall_of_branches p q _ _ X Y k hx hsum varies order
    (fun i => branch_le p q _ _ (one i) _ _ closed) ?_
  intro i
  simpa only [restrict_complement, complement] using
    branch_le p q _ _ (zero i) _ _ closed


/-- Constant features need no recursive coupling, even if the other
marginal varies. Only strictly interior means enter the strict argument. -/
private theorem varying_edge (y : P) (p q : Law (Word P) K)
    (X : I → Word P → K) (k : K)
    (hx : ∀ i s, 0 ≤ X i s ∧ X i s ≤ 1)
    (hsum : ∀ s, 0 < p.mass s → ∑ i, X i s = k)
    (varies : ∃ i, 0 < p.mean (X i) ∧ p.mean (X i) < 1)
    (order : ∀ i, q.mean (X i) ≤ p.mean (X i))
    (branches : ∀ i, 0 < p.mean (X i) → p.mean (X i) < 1 →
      Branch (fun a b => move y b a) p q (X i) (X i) ∧
      Branch (fun a b => move y b a) p q (fun a => 1 - X i a) (fun a => 1 - X i a)) :
    Nonempty (Diagonal.Edge q.mass p.mass (move y)) := by
  apply edge_of_cutHall y _ _ p.nonneg q.nonneg (p.total.trans q.total.symm)
  intro A
  rw [← flag_mean p, ← flag_mean q]
  have closed : ∀ a b, move y b a → a ∈ family y A → b ∈ neighbors y A :=
    fun a b hab ha => mem_filter.mpr ⟨mem_univ _, cut y a, (mem_filter.mp ha).2, hab⟩
  by_contra! fail
  have strict (i : I) (h : 0 < p.mean (X i) ∧ p.mean (X i) < 1) :
      0 < p.cov (flag (family y A)) (X i) := by
    obtain ⟨one,zero⟩ := branches i h.1 h.2
    apply strict_cov_of_failure fail h.1 h.2 (order i)
      (branch_le p q _ _ one _ _ closed)
    simpa only [restrict_complement, complement] using branch_le p q _ _ zero _ _ closed
  have nn (i : I) : 0 ≤ p.cov (flag (family y A)) (X i) := by
    by_cases h : 0 < p.mean (X i) ∧ p.mean (X i) < 1
    · exact (strict i h).le
    exact (endpoint_cov p _ _ (hx i) h).ge
  obtain ⟨i, hi⟩ := varies
  exact (sum_cov_zero p _ X k hsum).not_gt
    (sum_pos' (fun j _ => nn j) ⟨i, mem_univ _, strict i hi⟩)

noncomputable def features (y z : P) (a : Word P) : Finset (P ⊕ ℕ) :=
  (cut y a).disjSum (range (Fintype.card P - rank a z))

noncomputable def indices (P : Type) [Fintype P] : Finset (P ⊕ ℕ) :=
  univ.disjSum (range (Fintype.card P))

noncomputable def test (y z : P) (i : ↥(indices P)) (a : Word P) : K :=
  flag (features y z a) i.val

private theorem bounded (y z : P) (a : Word P) : features y z a ⊆ indices P := by
  intro i hi
  cases i with
  | inl c => exact inl_mem_disjSum.mpr (mem_univ _)
  | inr h =>
    have := mem_range.mp (inr_mem_disjSum.mp hi)
    exact inr_mem_disjSum.mpr (mem_range.mpr (by omega))

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem sum_tests (y z : P) (a : Word P) :
    ∑ i, (test y z i a : K) = ((features y z a).card : K) := by
  unfold test
  rw [← sum_subtype (indices P) (p := fun i => i ∈ indices P) (fun _ => Iff.rfl)
    (fun i => (flag (features y z a) i : K))]
  unfold flag
  have h := sum_boole (R := K) (fun i => i ∈ features y z a) (indices P)
  have eq : (indices P).filter (fun i => i ∈ features y z a) = features y z a := by
    ext i
    exact mem_filter.trans ⟨And.right, fun h => ⟨bounded y z a h,h⟩⟩
  rw [eq] at h
  refine Eq.trans (sum_congr rfl ?_) h
  intro i _
  by_cases hi : i ∈ features y z a <;> simp [hi]

theorem feature_size (y z : P) (a : Word P) (j : ℕ) (h : rank a z = rank a y + j) :
    (features y z a).card + (preds y).card + 1 + j = Fintype.card P := by
  unfold features
  rw [card_disjSum, card_range]
  have h₁ := rank_cut a y
  have h₂ := rank_reverse a z
  have h₃ : 1 ≤ rank (reverseWord a) (OrderDual.toDual z) := Nat.le_add_right _ _
  omega

private theorem move_of_features (y z : P) (a b : Word P)
    (sub : features y z b ⊆ features y z a)
    (sz : (features y z a).card = (features y z b).card + 1) : move y b a := by
  have h : cut y b ⊆ cut y a :=
    fun _ hc => inl_mem_disjSum.mp (sub (inl_mem_disjSum.mpr hc))
  have le : Fintype.card P - rank b z ≤ Fintype.card P - rank a z := by
    by_contra! bad
    have := mem_range.mp (inr_mem_disjSum.mp (sub (inr_mem_disjSum.mpr (mem_range.mpr bad))))
    exact lt_irrefl _ this
  simp only [features, card_disjSum, card_range] at sz
  refine ⟨h, ?_⟩
  rw [card_sdiff_of_subset h]
  omega

private theorem test_bounds (y z : P) (i : ↥(indices P)) (a : Word P) :
    0 ≤ (test y z i a : K) ∧ (test y z i a : K) ≤ 1 := by
  unfold test flag
  split <;> simp

private theorem missing_varies (y z : P) (p q : Law (Word P) K)
    (order : ∀ i, q.mean (test y z i) ≤ p.mean (test y z i))
    (a b : Word P) (ha : 0 < p.mass a) (hb : 0 < q.mass b)
    (sub : ¬ features y z b ⊆ features y z a) :
    ∃ i, 0 < p.mean (test y z i) ∧ p.mean (test y z i) < 1 := by
  obtain ⟨u,hu,hv⟩ := not_subset.mp sub
  let i : ↥(indices P) := ⟨u, bounded y z b hu⟩
  refine ⟨i, lt_of_lt_of_le ?_ (order i), ?_⟩
  · unfold Law.mean
    exact sum_pos' (fun c _ => mul_nonneg (q.nonneg c) (test_bounds y z i c).1)
      ⟨b,mem_univ _, by simp [test, flag, i, hu, hb]⟩
  · apply sub_pos.mp
    rw [← complement]
    unfold Law.mean
    exact sum_pos' (fun c _ => mul_nonneg (p.nonneg c)
      (sub_nonneg.mpr (test_bounds y z i c).2))
      ⟨a,mem_univ _, by simp [test, flag, i, hv, ha]⟩

/-- The complete covariance and deterministic case split for the word laws.
In the deterministic case the independent product already has legal support. -/
theorem feature_coupling (y z : P) (p q : Law (Word P) K) (j : ℕ)
    (gp : ∀ a, 0 < p.mass a → rank a z = rank a y + j)
    (gq : ∀ b, 0 < q.mass b → rank b z = rank b y + (j+1))
    (order : ∀ i, q.mean (test y z i) ≤ p.mean (test y z i))
    (branches : ∀ i, 0 < p.mean (test y z i) → p.mean (test y z i) < 1 →
      Branch (fun a b => move y b a) p q (test y z i) (test y z i) ∧
      Branch (fun a b => move y b a) p q
        (fun a => 1 - test y z i a) (fun a => 1 - test y z i a)) :
    Nonempty (Diagonal.Edge q.mass p.mass (move y)) := by
  by_cases h : ∃ i, 0 < p.mean (test y z i) ∧ p.mean (test y z i) < 1
  · refine varying_edge y p q (test y z) ((Fintype.card P - ((preds y).card + 1 + j) : ℕ) : K)
      (test_bounds y z) ?_ h order branches
    intro a ha
    rw [sum_tests]
    have := feature_size y z a j (gp a ha)
    exact congrArg Nat.cast (by omega)
  refine ⟨⟨fun b a => q.mass b * p.mass a,
    fun b a => mul_nonneg (q.nonneg b) (p.nonneg a), ?_, ?_, ?_⟩⟩
  · intro b
    rw [← mul_sum, p.total, mul_one]
  · intro a
    rw [← sum_mul, q.total, one_mul]
  · intro b a pos
    have ha := pos_of_mul_pos_right pos (q.nonneg b)
    have hb := pos_of_mul_pos_left pos (p.nonneg a)
    apply move_of_features y z a b
    · exact by_contra fun hn => h (missing_varies y z p q order a b ha hb hn)
    have pa := feature_size y z a j (gp a ha)
    have qb := feature_size y z b (j+1) (gq b hb)
    omega


noncomputable def conditioned (p : Law S K) (X : S → K) (a : S) :=
  p.mass a * X a / p.mean X

/-- No recursive call is needed on a branch absent under q. -/
theorem scale_branch (R : S → S → Prop) (p q : Law S K) (X : S → K)
    (hx : ∀ a, 0 ≤ X a) (hp : 0 < p.mean X)
    (couple : 0 < q.mean X →
      Nonempty (Diagonal.Edge (conditioned q X) (conditioned p X) (fun b a => R a b))) :
    Branch R p q X X := by
  have nn : 0 ≤ q.mean X := sum_nonneg (fun b _ => mul_nonneg (q.nonneg b) (hx b))
  rcases nn.eq_or_lt with hq | hq
  · refine ⟨⟨fun _ _ => 0, fun _ _ => le_rfl, ?_, ?_, fun _ _ h => (lt_irrefl _ h).elim⟩⟩
    · intro a
      rw [sum_const_zero, ← hq, mul_zero]
    · intro b
      have h : q.mass b * X b ≤ q.mean X :=
        single_le_sum (fun i _ => mul_nonneg (q.nonneg i) (hx i)) (mem_univ b)
      have hz := le_antisymm (h.trans hq.ge) (mul_nonneg (q.nonneg b) (hx b))
      rw [sum_const_zero, hz, zero_mul]
  obtain ⟨e⟩ := couple hq
  refine ⟨⟨fun a b => p.mean X * q.mean X * e.mass b a,
    fun a b => mul_nonneg (mul_nonneg hp.le hq.le) (e.nn b a), ?_, ?_, ?_⟩⟩
  · intro a
    rw [← mul_sum, e.col, conditioned, mul_comm (p.mean X), mul_assoc,
      mul_div_cancel₀ _ hp.ne', mul_comm]
  · intro b
    rw [← mul_sum, e.row, conditioned, mul_assoc, mul_div_cancel₀ _ hq.ne', mul_comm]
  · intro a b h
    exact e.legal _ _ (pos_of_mul_pos_right h (mul_nonneg hp.le hq.le))

/-- Both inductions in Section 4 can supply ordinary normalized couplings.
Only tests varying under p and branches present under q are requested. -/
theorem coupling_step (y z : P) (p q : Law (Word P) K) (j : ℕ)
    (gp : ∀ a, 0 < p.mass a → rank a z = rank a y + j)
    (gq : ∀ b, 0 < q.mass b → rank b z = rank b y + (j+1))
    (order : ∀ i, q.mean (test y z i) ≤ p.mean (test y z i))
    (recur : ∀ i, 0 < p.mean (test y z i) → p.mean (test y z i) < 1 →
      ∀ X, (X = test y z i ∨ X = fun a => 1 - test y z i a) → 0 < q.mean X →
      Nonempty (Diagonal.Edge (conditioned q X) (conditioned p X) (move y))) :
    Nonempty (Diagonal.Edge q.mass p.mass (move y)) := by
  apply feature_coupling y z p q j gp gq order
  intro i hi lo
  constructor
  · exact scale_branch _ p q _ (fun a => (test_bounds _ _ _ a).1) hi
      (recur i hi lo _ (.inl rfl))
  · apply scale_branch _ p q _ (fun a => sub_nonneg.mpr (test_bounds _ _ _ a).2)
      _ (recur i hi lo _ (.inr rfl))
    rw [complement]
    exact sub_pos.mpr lo


noncomputable def atoms (p : Law S K) := univ.filter fun a => 0 < p.mass a

omit [IsStrictOrderedRing K] in
/-- A positive proper event strictly reduces the first support. -/
theorem fewer_atoms (p p' : Law S K) (X : S → K)
    (binary : ∀ a, X a = 0 ∨ X a = 1) (small : p.mean X < 1)
    (eq : p'.mass = conditioned p X) : (atoms p').card < (atoms p).card := by
  have keep (a) (h : a ∈ atoms p') : 0 < p.mass a ∧ X a = 1 := by
    have pos := (mem_filter.mp h).2
    rw [eq, conditioned] at pos
    constructor
    · exact (p.nonneg a).lt_of_ne (fun hz => by simp [← hz] at pos)
    · exact (binary a).resolve_left (fun hz => by simp [hz] at pos)
  refine card_lt_card ⟨fun a ha => mem_filter.mpr ⟨mem_univ _, (keep a ha).1⟩, ?_⟩
  intro sub
  apply small.ne
  exact Eq.trans (sum_congr rfl (fun a _ => by
    rcases (p.nonneg a).eq_or_lt with h | h
    · simp [← h]
    · rw [(keep a (sub (mem_filter.mpr ⟨mem_univ _,h⟩))).2, mul_one])) p.total

/-- A class of law pairs closed under simultaneous conditioning on the
varying tests needs only the marginal comparisons. Induct on support size. -/
theorem closed_family_coupling (y z : P) (j : ℕ)
    (C : Law (Word P) K → Law (Word P) K → Prop)
    (gapsP : ∀ p q, C p q → ∀ a, 0 < p.mass a → rank a z = rank a y + j)
    (gapsQ : ∀ p q, C p q → ∀ a, 0 < q.mass a → rank a z = rank a y + (j+1))
    (order : ∀ p q, C p q → ∀ i, q.mean (test y z i) ≤ p.mean (test y z i))
    (closed : ∀ p q, C p q → ∀ i, 0 < p.mean (test y z i) → p.mean (test y z i) < 1 →
      ∀ X, (X = test y z i ∨ X = fun a => 1 - test y z i a) → 0 < q.mean X →
      ∃ p' q', C p' q' ∧ p'.mass = conditioned p X ∧ q'.mass = conditioned q X)
    (p q : Law (Word P) K) (h : C p q) :
    Nonempty (Diagonal.Edge q.mass p.mass (move y)) := by
  induction n : (atoms p).card using Nat.strong_induction_on generalizing p q with
  | ind n ih =>
    apply coupling_step y z p q j (gapsP p q h) (gapsQ p q h) (order p q h)
    intro i hi lo X hx hq
    obtain ⟨p',q',hc,ep,eq⟩ := closed p q h i hi lo X hx hq
    have small : p.mean X < 1 := by
      rcases hx with rfl | rfl
      · exact lo
      · rw [complement]
        exact sub_lt_self _ hi
    have binary (a) : X a = 0 ∨ X a = 1 := by
      rcases hx with rfl | rfl <;> by_cases hm : i.val ∈ features y z a <;> simp [test, flag, hm]
    rw [← ep, ← eq]
    exact ih _ ((fewer_atoms p p' X binary small ep).trans_eq n) p' q' hc rfl


noncomputable def restrictLaw (p : Law S K) (X : S → K)
    (hx : ∀ a, 0 ≤ X a) (pos : 0 < p.mean X) : Law S K where
  mass := conditioned p X
  nonneg a := div_nonneg (mul_nonneg (p.nonneg a) (hx a)) pos.le
  total := by
    simp only [conditioned, div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ pos.ne'

noncomputable def wordLaw (x y z : P) (w : ℤ → K) (hw : ∀ a, 0 ≤ w a)
    (i j : ℕ) (pos : 0 < table x y z w i j) : Law (Word P) K :=
  ⟨law x y z w i j, law_nn x y z w hw i j, normalized _ _ _ _ _ _ pos⟩

/-- Both measures undergo the same sequence of cut membership or suffix
threshold tests, retaining the chosen value on both sides. -/
inductive Reach (y z : P) (p₀ q₀ : Law (Word P) K) :
    Law (Word P) K → Law (Word P) K → Prop where
  | base : Reach y z p₀ q₀ p₀ q₀
  | step {p q} (prev : Reach y z p₀ q₀ p q) (i : ↥(indices P)) (X : Word P → K)
      (tested : X = test y z i ∨ X = fun a => 1 - test y z i a)
      (hx : ∀ a, 0 ≤ X a) (hp : 0 < p.mean X) (hq : 0 < q.mean X) :
      Reach y z p₀ q₀ (restrictLaw p X hx hp) (restrictLaw q X hx hq)

omit [IsStrictOrderedRing K] in
private theorem old_atom (p : Law S K) (X : S → K) (a : S) (h : 0 < conditioned p X a) :
    0 < p.mass a := by
  exact (p.nonneg a).lt_of_ne fun e => by simp [conditioned, ← e] at h

private theorem reach_support {y z : P} {p₀ q₀ p q : Law (Word P) K}
    (h : Reach y z p₀ q₀ p q) :
    (∀ a, 0 < p.mass a → 0 < p₀.mass a) ∧ (∀ a, 0 < q.mass a → 0 < q₀.mass a) := by
  induction h with
  | base => exact ⟨fun _ h => h, fun _ h => h⟩
  | step _ _ X _ _ _ _ ih =>
    exact ⟨fun a ha => ih.1 a (old_atom _ X a ha), fun a ha => ih.2 a (old_atom _ X a ha)⟩

theorem edge_at_gaps (x y z : P) (w : ℤ → K) (hw : ∀ a, 0 ≤ w a)
    (i j : ℕ) (compare :
      ∀ (hq : 0 < table x y z w i (j+1)) (hp : 0 < table x y z w (i+1) j),
      ∀ p q, Reach y z (wordLaw x y z w hw (i+1) j hp)
        (wordLaw x y z w hw i (j+1) hq) p q →
      ∀ u, q.mean (test y z u) ≤ p.mean (test y z u)) :
    0 < table x y z w i (j+1) → 0 < table x y z w (i+1) j →
      Nonempty (Diagonal.Edge (law x y z w i (j+1)) (law x y z w (i+1) j) (move y)) := by
  intro hq hp
  let p₀ := wordLaw x y z w hw (i+1) j hp
  let q₀ := wordLaw x y z w hw i (j+1) hq
  refine closed_family_coupling y z j (Reach y z p₀ q₀) ?_ ?_
    (compare hq hp) ?_ p₀ q₀ .base
  · intro p q h a ha
    exact (support x y z w (i+1) j a ((reach_support h).1 a ha)).2
  · intro p q h a ha
    exact (support x y z w i (j+1) a ((reach_support h).2 a ha)).2
  · intro p q h u hu lu X hx pos
    have nn (a) : 0 ≤ X a := by
      rcases hx with rfl | rfl
      · exact (test_bounds y z u a).1
      · exact sub_nonneg.mpr (test_bounds y z u a).2
    have px : 0 < p.mean X := by
      rcases hx with rfl | rfl
      · exact hu
      · rw [complement]
        exact sub_pos.mpr lu
    exact ⟨_, _, Reach.step h u X hx nn px pos, rfl, rfl⟩

theorem adjacent_of_comparisons (x y z : P) (w : ℤ → K) (hw : ∀ a, 0 ≤ w a)
    (compare : ∀ i j : ℕ, 0 < i → 0 < j →
      ∀ (hq : 0 < table x y z w i (j+1)) (hp : 0 < table x y z w (i+1) j),
      ∀ p q, Reach y z (wordLaw x y z w hw (i+1) j hp)
        (wordLaw x y z w hw i (j+1) hq) p q →
      ∀ u, q.mean (test y z u) ≤ p.mean (test y z u)) :
    Adjacent x y z w := by
  intro i j hi hj hq hp
  exact edge_at_gaps x y z w hw i j (compare i j hi hj) hq hp

end SharpPoset
