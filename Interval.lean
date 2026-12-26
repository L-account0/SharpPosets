module

public import RegularEdge

@[expose] public section

/-! Remove strict positivity in finite cross-product comparisons by
extending a finite positive window with geometric tails. -/
namespace SharpPoset
open Finset
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {w : ℤ → K}

def IntervalSupport (w : ℤ → K) :=
  ∀ a b c : ℤ, a ≤ b → b ≤ c → 0 < w a → 0 < w c → 0 < w b

namespace Tilt

def extend (w : ℤ → K) (l r : ℤ) (u v : K) (a : ℤ) :=
  if a < l then w l * u ^ (l-a).toNat
  else if r < a then w r * v ^ (a-r).toNat else w a

omit [IsStrictOrderedRing K] [LinearOrder K] in
theorem inside {l r a : ℤ} (u v : K) (h : l ≤ a) (k : a ≤ r) :
    extend w l r u v a = w a := by simp [extend,h.not_gt,k.not_gt]

omit [IsStrictOrderedRing K] [LinearOrder K] in
theorem at_left {l r a : ℤ} (u v : K) (h : a ≤ l) (k : l ≤ r) :
    extend w l r u v a = w l * u ^ (l-a).toNat := by
  rcases h.eq_or_lt with e|lt
  · subst a; simp [extend,k.not_gt]
  simp [extend,lt]

omit [IsStrictOrderedRing K] [LinearOrder K] in
theorem at_right {l r a : ℤ} (u v : K) (h : r ≤ a) (k : l ≤ r) :
    extend w l r u v a = w r * v ^ (a-r).toNat := by
  rcases h.eq_or_lt with e|lt
  · subst a; simp [extend,k.not_gt]
  simp [extend,lt,(k.trans h).not_gt]

omit [IsStrictOrderedRing K] [LinearOrder K] in
private theorem geometric (c t : K) (a b d : ℕ) (e : a+b = d+d) :
    c * t^a * (c * t^b) = (c * t^d)^2 := by
  rw [mul_mul_mul_comm,← pow_add,e,pow_add,pow_two,mul_mul_mul_comm c c]

omit [IsStrictOrderedRing K] in
theorem extend_lc {l r : ℤ} (lc : LogConcave w) (lr : l < r)
    (hl' : 0 < w (l+1)) (hr' : 0 < w (r-1)) :
    LogConcave (extend w l r (w l / w (l+1)) (w r / w (r-1))) := by
  intro a
  rcases lt_trichotomy a l with left|eq|gt
  · rw [at_left _ _ (by omega) lr.le,at_left _ _ (by omega) lr.le,at_left _ _ left.le lr.le]
    exact (geometric _ _ _ _ _ (by omega)).le
  · subst a
    rw [at_left _ _ (by omega) lr.le,inside _ _ (by omega) (by omega),inside _ _ le_rfl lr.le,
      show (l-(l-1)).toNat = 1 by omega,pow_one,mul_assoc,div_mul_cancel₀ _ hl'.ne',pow_two]
  rcases lt_trichotomy a r with mid|eq|right
  · rw [inside _ _ (by omega) (by omega),inside _ _ (by omega) (by omega),inside _ _ gt.le mid.le]
    exact lc a
  · subst a
    rw [inside _ _ (by omega) (by omega),at_right _ _ (by omega) lr.le,inside _ _ lr.le le_rfl,
      show (r+1-r).toNat = 1 by omega,pow_one,mul_comm (w (r-1)),mul_assoc,
      div_mul_cancel₀ _ hr'.ne',pow_two]
  rw [at_right _ _ (by omega) lr.le,at_right _ _ (by omega) lr.le,at_right _ _ right.le lr.le]
  exact (geometric _ _ _ _ _ (by omega)).le

theorem positive_window {l r : ℤ} (lc : LogConcave w) (lr : l ≤ r)
    (pos : ∀ a, l ≤ a → a ≤ r → 0 < w a) :
    ∃ g : ℤ → K, (∀ a, 0 < g a) ∧ LogConcave g ∧ ∀ a, l ≤ a → a ≤ r → g a = w a := by
  have hl := pos l le_rfl lr
  rcases lr.eq_or_lt with e|lt
  · exact ⟨fun _ => w l,fun _ => hl,fun _ => by simp [pow_two],
      fun a h k => congrArg w (by omega)⟩
  have hr := pos r lr le_rfl
  have hl' := pos (l+1) (by omega) (by omega)
  have hr' := pos (r-1) (by omega) (by omega)
  refine ⟨_,?_,extend_lc lc lt hl' hr',fun _ => inside _ _⟩
  intro a
  unfold extend
  split_ifs with h k
  · exact mul_pos hl (pow_pos (div_pos hl hl') _)
  · exact mul_pos hr (pow_pos (div_pos hr hr') _)
  exact pos a (by omega) (by omega)


theorem on_finite (S : Finset ℤ) (nn : ∀ a, 0 ≤ w a) (lc : LogConcave w)
    (support : IntervalSupport w) :
    ∃ g h : ℤ → K, (∀ a, 0 < g a) ∧ LogConcave g ∧ Truncation g h ∧
      ∀ a ∈ S, h a = w a := by
  let T := S.filter fun a => 0 < w a
  by_cases ne : T.Nonempty
  · let l := T.min' ne
    let r := T.max' ne
    have hl : l ∈ T := min'_mem _ _
    have hr : r ∈ T := max'_mem _ _
    have lr : l ≤ r := min'_le _ _ hr
    obtain ⟨g,pos,lg,eq⟩ := positive_window lc lr (fun a ha hb =>
      support l a r ha hb (mem_filter.mp hl).2 (mem_filter.mp hr).2)
    refine ⟨g,_,pos,lg,.cut (.cut .base _ (lower_convex l)) _ (upper_convex r),?_⟩
    intro a ha
    rw [at_zero,at_zero]
    by_cases h : 0 < w a
    · have mem : a ∈ T := mem_filter.mpr ⟨ha,h⟩
      have la : l ≤ a := min'_le _ _ mem
      have ar : a ≤ r := le_max' _ _ mem
      rw [ite_eq_left (by unfold upper; omega),ite_eq_left (by unfold lower; omega),eq a la ar]
    have zero := le_antisymm (le_of_not_gt h) (nn a)
    rw [zero]
    split_ifs with u v
    · unfold upper at u
      unfold lower at v
      exact (h (support l a r (by omega) (by omega)
        (mem_filter.mp hl).2 (mem_filter.mp hr).2)).elim
    all_goals rfl
  refine ⟨fun _ => 1,_,fun _ => one_pos,fun _ => by simp,
    .cut .base (fun _ => 1) (fun _ => le_rfl),?_⟩
  intro a ha
  rw [at_zero,ite_eq_right (by decide)]
  exact (nn a).antisymm (le_of_not_gt fun h => ne ⟨a,mem_filter.mpr ⟨ha,h⟩⟩)

variable {S : Type} [Fintype S]

theorem interval_order (a b c e : S → K) (f : S → ℤ)
    (ha : ∀ s, 0 ≤ a s) (hb : ∀ s, 0 ≤ b s) (hc : ∀ s, 0 ≤ c s) (he : ∀ s, 0 ≤ e s)
    (cmp : ∀ g : ℤ → K, (∀ z, 0 < g z) → LogConcave g →
      total a f g * total b f g ≤ total c f g * total e f g)
    (nn : ∀ z, 0 ≤ w z) (lc : LogConcave w) (support : IntervalSupport w) :
    total a f w * total b f w ≤ total c f w * total e f w := by
  obtain ⟨g,h,pos,lg,cut,eq⟩ := on_finite (univ.image f) nn lc support
  have same (u : S → K) : total u f w = total u f h := by
    apply sum_congr rfl
    intro s _
    rw [eq _ (mem_image_of_mem f (mem_univ s))]
  rw [same a,same b,same c,same e]
  exact trunc_order a b c e f ha hb hc he cmp pos lg cut

end Tilt

variable {P : Type} [PartialOrder P] [Fintype P] {x y z : P} {i j : ℕ}

/-- Hall inequalities without division by either total. -/
def RawHall (x y z : P) (w : ℤ → K) (i j : ℕ) :=
  ∀ A, (∑ a ∈ family y A, weight x y z w (i+1) j a) * table x y z w i (j+1) ≤
    (∑ b ∈ neighbors y A, weight x y z w i (j+1) b) * table x y z w (i+1) j

theorem raw_iff (hq : 0 < table x y z w i (j+1)) (hp : 0 < table x y z w (i+1) j) :
    RawHall x y z w i j ↔ CutHall y (law x y z w (i+1) j) (law x y z w i (j+1)) := by
  unfold RawHall CutHall law
  simp only [div_eq_mul_inv,← sum_mul]
  simp only [← div_eq_mul_inv,div_le_div_iff₀ hp hq]

theorem hall_of_edge {p q : Word P → K} (edge : Diagonal.Edge q p (move y)) :
    CutHall y p q := by
  intro A
  calc
    _ = ∑ a ∈ family y A, ∑ b, edge.mass b a :=
      sum_congr rfl fun a _ => (edge.col a).symm
    _ = ∑ b, ∑ a ∈ family y A, edge.mass b a := sum_comm
    _ = ∑ b ∈ neighbors y A, ∑ a ∈ family y A, edge.mass b a := by
      symm
      apply sum_subset (subset_univ _)
      intro b _ hn
      apply sum_eq_zero
      intro a ha
      refine (edge.nn b a).eq_or_lt.elim Eq.symm (fun h => ?_)
      exact (hn (mem_filter.mpr ⟨mem_univ _,cut y a,(mem_filter.mp ha).2,
        edge.legal b a h⟩)).elim
    _ ≤ _ := sum_le_sum fun b _ => (sum_le_sum_of_subset_of_nonneg
      (subset_univ _) (fun a _ _ => edge.nn b a)).trans_eq (edge.row b)

theorem edge_of_raw (nn : ∀ a, 0 ≤ w a) (h : RawHall x y z w i j) :
    Restore.EdgeAt x y z w i j := by
  intro hq hp
  exact edge_of_cutHall y _ _ (law_nn _ _ _ _ nn _ _) (law_nn _ _ _ _ nn _ _)
    ((normalized _ _ _ _ _ _ hp).trans (normalized _ _ _ _ _ _ hq).symm)
    ((raw_iff hq hp).mp h)

theorem raw_of_edge (nn : ∀ a, 0 ≤ w a) (h : Restore.EdgeAt x y z w i j) :
    RawHall x y z w i j := by
  have nonneg (u v : ℕ) (a : Word P) : 0 ≤ weight x y z w u v a := by
    unfold weight
    split
    · exact nn _
    exact le_rfl
  have zero (A : Finset (Word P)) (u v : ℕ) (e : 0 = table x y z w u v) :
      ∑ a ∈ A, weight x y z w u v a = 0 :=
    le_antisymm ((sum_le_sum_of_subset_of_nonneg (subset_univ A)
      (fun a _ _ => nonneg u v a)).trans_eq e.symm) (sum_nonneg fun a _ => nonneg u v a)
  rcases (table_nonneg x y z w nn i (j+1)).eq_or_lt with e|hq
  · intro A
    rw [zero _ _ _ e,← e,mul_zero,zero_mul]
  rcases (table_nonneg x y z w nn (i+1) j).eq_or_lt with e|hp
  · intro A
    rw [zero _ _ _ e,← e,mul_zero,zero_mul]
  obtain ⟨edge⟩ := h hq hp
  exact (raw_iff hq hp).mpr (hall_of_edge edge)

end
end SharpPoset
