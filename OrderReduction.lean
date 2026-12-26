module

public import WeightClosure

@[expose] public section

/-! At positive gaps one may impose the two mark comparisons.
Use full prefixes to retain letters newly forced below the middle mark. -/
namespace SharpPoset
open Finset
open scoped Classical
noncomputable section
variable {P K : Type} [PartialOrder P] [Fintype P]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {x y z u v : P} {i j : ℕ} {w : ℤ → K}

omit [PartialOrder P] [Fintype P] in
theorem Allowed.remove {A B : Finset P} (h : Allowed A B) (D : Finset P) :
    Allowed (A \ D) (B \ D) := by
  constructor
  · intro a ha
    exact mem_sdiff.mpr ⟨h.1 (mem_sdiff.mp ha).1,(mem_sdiff.mp ha).2⟩
  apply le_trans _ h.2
  apply card_le_card
  intro a ha
  simp only [mem_sdiff] at ha ⊢
  grind

theorem move_iff_prefix (y : P) (a b : Word P) :
    move y a b ↔ Allowed (earlier a y) (earlier b y) := by
  refine ⟨fun h => ?_,fun h => h.remove (preds y)⟩
  have pre (f : Word P) : preds y ⊆ earlier f y := fun _ ha =>
    mem_filter.mpr ⟨mem_univ _,f.property.2 (mem_filter.mp ha).2⟩
  constructor
  · intro c hc
    by_cases e : c ∈ preds y
    · exact pre b e
    exact (mem_sdiff.mp (h.1 (mem_sdiff.mpr ⟨hc,e⟩))).1
  apply le_trans _ h.2
  apply card_le_card
  intro c hc
  obtain ⟨hb,ha⟩ := mem_sdiff.mp hc
  exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hb,fun h => ha (pre a h)⟩,
    fun h => ha (mem_sdiff.mp h).1⟩

/-- Test functions on full prefixes. These also serve when auxiliary
letters must be forgotten after taking a limit. -/
def cell (x y z : P) (w : ℤ → K) (i j : ℕ) (A : Finset P → Prop) :=
  ∑ f : Word P, if A (earlier f y) then weight x y z w i j f else 0

def Compatible (A B : Finset P → Prop) :=
  ∀ I J, Allowed I J → A J → B I

def PrefixHall (x y z : P) (w : ℤ → K) (i j : ℕ) :=
  ∀ A B, Compatible A B →
    cell x y z w (i+1) j A * table x y z w i (j+1) ≤
    cell x y z w i (j+1) B * table x y z w (i+1) j

omit [IsStrictOrderedRing K] in
theorem raw_of_prefix (h : PrefixHall x y z w i j) : RawHall x y z w i j := by
  intro S
  let A (J : Finset P) := J \ preds y ∈ S
  let B (I : Finset P) := ∃ J ∈ S, Allowed (I \ preds y) J
  have test : Compatible A B := fun _ J le hj => ⟨J \ preds y,hj,le.remove _⟩
  have eq (D : Finset P → Prop) (k l : ℕ) (U : Finset (Word P))
      (hu : ∀ a, a ∈ U ↔ D (earlier a y)) :
      cell x y z w k l D = ∑ a ∈ U, weight x y z w k l a := by
    unfold cell
    rw [← sum_subset (subset_univ U)]
    · exact sum_congr rfl fun a ha => ite_eq_left ((hu a).mp ha)
    intro a _ ha
    exact ite_eq_right (fun h => ha ((hu a).mpr h))
  rw [← eq A _ _ (family y S) (fun a => mem_filter.trans (and_iff_right (mem_univ a))),
    ← eq B _ _ (neighbors y S) (fun a => mem_filter.trans (and_iff_right (mem_univ a)))]
  exact h A B test

theorem prefix_of_edge (nn : ∀ a, 0 ≤ w a) (h : Restore.EdgeAt x y z w i j) :
    PrefixHall x y z w i j := by
  intro A B compat
  have nonneg (k l : ℕ) (a : Word P) : 0 ≤ weight x y z w k l a := by
    unfold weight
    split
    · exact nn _
    exact le_rfl
  have zero (C : Finset P → Prop) (k l : ℕ) (e : 0 = table x y z w k l) :
      cell x y z w k l C = 0 := by
    rw [cell,← sum_filter]
    exact le_antisymm ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun a _ _ => nonneg k l a)).trans_eq e.symm) (sum_nonneg fun a _ => nonneg k l a)
  rcases (table_nonneg x y z w nn i (j+1)).eq_or_lt with e|hq
  · rw [zero _ _ _ e,← e,mul_zero,zero_mul]
  rcases (table_nonneg x y z w nn (i+1) j).eq_or_lt with e|hp
  · rw [zero _ _ _ e,← e,mul_zero,zero_mul]
  obtain ⟨edge⟩ := h hq hp
  apply (div_le_div_iff₀ hp hq).mp
  simp only [cell,div_eq_mul_inv,sum_mul,ite_mul,zero_mul]
  simp only [← div_eq_mul_inv]
  change (∑ a, if A (earlier a y) then law x y z w (i+1) j a else 0) ≤
    ∑ b, if B (earlier b y) then law x y z w i (j+1) b else 0
  have bring (p : Prop) [Decidable p] (F : Word P → K) :
      (if p then ∑ a, F a else 0) = ∑ a, if p then F a else 0 := by by_cases h : p <;> simp [h]
  simp only [← edge.col,← edge.row,bring]
  rw [sum_comm]
  apply sum_le_sum
  intro b _
  apply sum_le_sum
  intro a _
  split_ifs with ha hb
  · exact le_rfl
  · exact le_of_not_gt fun pos => hb (compat _ _ ((move_iff_prefix y b a).mp (edge.legal b a pos)) ha)
  · exact edge.nn _ _
  exact le_rfl


omit [PartialOrder P] [Fintype P] in
theorem Allowed.image {Q : Type} {I J : Finset Q} (h : Allowed I J) (f : Q → P) :
    Allowed (I.image f) (J.image f) := by
  refine ⟨image_subset_image h.1,?_⟩
  apply le_trans _ h.2
  apply le_trans _ (card_image_le (f := f))
  apply card_le_card
  intro c hc
  obtain ⟨hj,hi⟩ := mem_sdiff.mp hc
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hj
  exact mem_image.mpr ⟨d,mem_sdiff.mpr ⟨hd,fun h => hi (mem_image_of_mem _ h)⟩,rfl⟩

def Conclusions (x y z : P) (w : ℤ → K) :=
  ∀ i j, 0 < i → 0 < j → PrefixHall x y z w i j ∧ First (table x y z w) i j

def Required (x y z u v : P) :=
  ∀ (a : Word P) (i j : ℕ), 0 < i → 0 < j → gaps x y z i j a → pos a u < pos a v

namespace Forced
variable (h : ¬ v ≤ u)

theorem prefix_eq (a : Word (Forced h)) (y : P) :
    (earlier a (old h y)).image (old h).symm = earlier (forget h a) y := by
  ext c
  constructor
  · intro hc
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hc
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hd).2⟩
  intro hc
  exact mem_image.mpr ⟨old h c,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hc).2⟩,rfl⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem cell_eq (need : Required x y z u v) (w : ℤ → K) (hi : 0 < i) (hj : 0 < j)
    (A : Finset P → Prop) :
    cell (old h x) (old h y) (old h z) w i j (fun I => A (I.image (old h).symm)) =
      cell x y z w i j A := by
  unfold cell
  simp only [prefix_eq,← weight_eq]
  rw [sum_words h (fun a => if A (earlier a y) then weight x y z w i j a else 0)]
  apply sum_congr rfl
  intro a _
  by_cases lt : pos a u < pos a v
  · rw [ite_eq_left lt]
  have ng : ¬ gaps x y z i j a := fun hg => lt (need a i j hi hj hg)
  simp [lt,weight,ng]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem table_eq (need : Required x y z u v) (w : ℤ → K) (hi : 0 < i) (hj : 0 < j) :
    table (old h x) (old h y) (old h z) w i j = table x y z w i j := by
  simpa [cell,table] using cell_eq h need w hi hj (fun _ => True)


omit [IsStrictOrderedRing K] in
theorem pull (need : Required x y z u v)
    (result : Conclusions (old h x) (old h y) (old h z) w) : Conclusions x y z w := by
  intro i j hi hj
  obtain ⟨hall,bound⟩ := result i j hi hj
  have hp := Nat.succ_pos i
  have hq := Nat.succ_pos j
  constructor
  · intro A B compat
    have test := hall (fun I => A (I.image (old h).symm)) (fun I => B (I.image (old h).symm))
      (fun _ _ l => compat _ _ (l.image _))
    rwa [cell_eq h need w hp hj,cell_eq h need w hi hq,table_eq h need w hp hj,
      table_eq h need w hi hq] at test
  unfold First at bound ⊢
  rwa [table_eq h need w (Nat.succ_pos (i+1)) hj,table_eq h need w hi hq,
    table_eq h need w hp hj,table_eq h need w hp hq] at bound

end Forced

omit [IsStrictOrderedRing K] in
theorem impose (need : Required x y z u v)
    (result : ∀ h : ¬ v ≤ u,
      Conclusions (Forced.old h x) (Forced.old h y) (Forced.old h z) w) : Conclusions x y z w := by
  by_cases h : v ≤ u
  · have zero (k l : ℕ) (hk : 0 < k) (hl : 0 < l) (a : Word P) :
        weight x y z w k l a = 0 := by
      have ng : ¬ gaps x y z k l a := fun hg =>
        (need a k l hk hl hg).not_ge (a.property.2.monotone h)
      simp [weight,ng]
    have tz (k l : ℕ) (hk : 0 < k) (hl : 0 < l) :
        table x y z w k l = 0 := sum_eq_zero fun a _ => zero k l hk hl a
    intro k l hk hl
    constructor
    · intro A B _
      rw [tz k _ hk (Nat.succ_pos l),tz _ l (Nat.succ_pos k) hl,mul_zero,mul_zero]
    unfold First
    rw [tz _ l (Nat.succ_pos (k+1)) hl,tz _ l (Nat.succ_pos k) hl,zero_mul,mul_zero,zero_mul]
  exact Forced.pull h need (result h)

omit [IsStrictOrderedRing K] in
theorem ordered_suffices (w : ℤ → K)
    (result : ∀ (Q : Type) [PartialOrder Q] [Fintype Q] (a b c : Q), a < b → b < c →
      Conclusions a b c w) (x y z : P) : Conclusions x y z w := by
  have need (Q : Type) [PartialOrder Q] [Fintype Q] (a b c : Q) :
      Required a b c a b ∧ Required a b c b c := by
    constructor <;> intro f k l hk hl hg <;> simp only [gaps,rank_pos] at hg <;> omega
  apply impose (need P x y z).1
  intro h
  apply impose (need _ (Forced.old h x) (Forced.old h y) (Forced.old h z)).2
  intro h'
  exact result _ _ _ _ (Forced.strict h' (Forced.added h)) (Forced.added h')


/-- Remaining ordered, positive-weight assertion of Section 6. -/
def OrderedCase (K : Type) [Field K] [LinearOrder K] :=
  ∀ (Q : Type) [PartialOrder Q] [Fintype Q] (a b c : Q), a < b → b < c →
    ∀ g : ℤ → K, (∀ t, 0 < g t) → LogConcave g → Conclusions a b c g

theorem from_ordered (core : OrderedCase K) (x y z : P) (nn : ∀ a, 0 ≤ w a)
    (lc : LogConcave w) (supp : IntervalSupport w) :
    Adjacent x y z w ∧
    (∀ i j, 0 < i → 0 < j → First (table x y z w) i j) ∧
    (∀ i j, 0 < i → 0 < j → Second (suffixTable x y z w) i j) := by
  have positive (Q : Type) [PartialOrder Q] [Fintype Q] (a b c : Q)
      (g : ℤ → K) (hg : ∀ t, 0 < g t) (lg : LogConcave g) : Conclusions a b c g := by
    apply ordered_suffices
    intro R _ _ d e f de ef
    exact core R d e f de ef g hg lg
  have first (Q : Type) [PartialOrder Q] [Fintype Q] (a b c : Q)
      (i j : ℕ) (hi : 0 < i) (hj : 0 < j) : First (table a b c w) i j :=
    Tilt.interval_first nn lc supp (fun g hg lg => (positive Q a b c g hg lg i j hi hj).2)
  refine ⟨?_,first P x y z,?_⟩
  · intro i j hi hj
    apply edge_of_raw nn
    apply Tilt.interval_hall nn lc supp
    intro g hg lg
    exact raw_of_prefix (positive P x y z g hg lg i j hi hj).1
  intro i j hi hj
  exact (second_iff_dual_first x y z w i j).mpr (first _ _ _ _ j i hj hi)

end
end SharpPoset
