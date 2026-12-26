module

public import Tilt

@[expose] public section

/-! Section 4. Remove cut restrictions by refining the order. -/
namespace SharpPoset.Tilt
open Finset HallStep Forced
open scoped Classical
noncomputable section
variable {P K : Type} [PartialOrder P] [Fintype P] [Field K] [LinearOrder K]
  [IsStrictOrderedRing K] {x y z u v : P} {i j : ℕ} {B : Word P → Prop} {w : ℤ → K}

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem bulk_sum (x y z : P) (i j : ℕ) (B : Word P → Prop) (F : Word P → K) (w : ℤ → K) :
    bulk x y z i j B F w = ∑ f, if B f then weight x y z w i j f * F f else 0 := by
  apply sum_congr rfl
  intro f _
  by_cases h : B f <;> by_cases g : gaps x y z i j f <;> simp [coeff,h,g,weight,mul_comm]

theorem base_mean (x y z : P) (i j : ℕ) (F : Word P → K) (hw : ∀ t, 0 ≤ w t)
    (p : 0 < table x y z w i j) :
    (wordLaw x y z w hw i j p).mean F =
      bulk x y z i j (fun _ => True) F w / table x y z w i j := by
  rw [bulk_sum,Law.mean,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro f _
  simp only [wordLaw,law,ite_true,div_eq_mul_inv]
  ring

theorem base_cross (reg : Regular x y z i j) (pi : 1 ≤ i) (pj : 1 ≤ j)
    (hw : ∀ t, 0 < w t) (lc : LogConcave w) (ih : Smaller y w i j) (c : P) :
    Cross x y z i j (fun _ => True) (letter y c) w := by
  have hp := weight_positive reg w hw (i+1) j (by omega) le_rfl pj (by omega)
  have hq := weight_positive reg w hw i (j+1) pi (by omega) (by omega) le_rfl
  have h := membership_step reg w hw lc pi pj ih hp hq c
  rw [freq,freq,base_mean,base_mean,div_le_div_iff₀ hq hp] at h
  have one (a b : ℕ) : bulk x y z a b (fun _ => True) (fun _ => (1 : K)) w =
      table x y z w a b := by simp [bulk_sum,table]
  rwa [Cross,one,one]

variable (h : ¬ v ≤ u)

theorem pulled (y c : P) :
    (∀ g, c ∈ cut y (forget h g)) ∨ (∀ g, c ∉ cut y (forget h g)) ∨
    (∀ g, c ∈ cut y (forget h g) ↔ old h c ∈ cut (old h y) g) := by
  by_cases f : Free y c
  · by_cases e : old h c ≤ old h y
    · left
      intro g
      have ne : c ≠ y := fun eq => f.1 eq.le
      exact (mem_cut _ _ _).mpr ⟨f.1,f.2,g.property.2 (lt_of_le_of_ne e
        ((old h).injective.ne ne))⟩
    by_cases r : old h y ≤ old h c
    · right; left
      intro g m
      have a : g.val (old h c) < g.val (old h y) := ((mem_cut _ _ _).mp m).2.2
      exact a.not_ge (g.property.2.monotone r)
    right; right
    intro g
    rw [mem_cut,mem_cut]
    exact ⟨fun m => ⟨e,r,m.2.2⟩,fun m => ⟨f.1,f.2,m.2.2⟩⟩
  exact Or.inr (Or.inl (fun _ m => f ((cut_ideal _ _).1 _ m)))

theorem pull_mask (mask : CutMask y B) (wit : ∃ g, B (forget h g)) :
    CutMask (old h y) (fun g => B (forget h g)) := by
  induction mask with
  | all => exact .all
  | yes _ c ih =>
    obtain ⟨g,hg,hc⟩ := wit
    have prev := ih ⟨g,hg⟩
    rcases pulled h y c with yes | no | eq
    · simpa only [yes,and_true] using prev
    · exact (no g hc).elim
    · simp only [eq]
      exact .yes prev _
  | no _ c ih =>
    obtain ⟨g,hg,hc⟩ := wit
    have prev := ih ⟨g,hg⟩
    rcases pulled h y c with yes | no | eq
    · exact (hc (yes g)).elim
    · simpa only [no,not_false_eq_true,and_true] using prev
    · simp only [eq]
      exact .no prev _

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem pull_bulk (x y z : P) (i j : ℕ) (B : Word P → Prop) (F : Word P → K) (w : ℤ → K) :
    bulk x y z i j (fun f => B f ∧ pos f u < pos f v) F w =
      bulk (old h x) (old h y) (old h z) i j (fun g => B (forget h g))
        (fun g => F (forget h g)) w := by
  have eq := sum_words h (fun f => if B f then weight x y z w i j f * F f else 0)
  simp only [weight_eq] at eq
  rw [bulk_sum,bulk_sum,eq]
  apply sum_congr rfl
  intro f _
  by_cases a : B f <;> simp [a]

omit [IsStrictOrderedRing K] in
theorem constant_cross (x y z : P) (i j : ℕ) (B : Word P → Prop) (k : K) (w : ℤ → K) :
    Cross x y z i j B (fun _ => k) w := by
  have eq (a b : ℕ) : bulk x y z a b B (fun _ => k) w =
      bulk x y z a b B (fun _ => 1) w * k := by
    rw [bulk_sum,bulk_sum,sum_mul]
    apply sum_congr rfl
    intro f _
    by_cases m : B f <;> simp [m]
  unfold Cross
  rw [eq,eq]
  exact le_of_eq (by ring)

omit [IsStrictOrderedRing K] in
theorem empty_cross (x y z : P) (i j : ℕ) (F : Word P → K) (w : ℤ → K)
    (no : ¬ ∃ f, B f) : Cross x y z i j B F w := by
  have hn : ∀ f, ¬ B f := fun f hf => no ⟨f,hf⟩
  simp [Cross,bulk_sum,hn]

def AllCuts (x y z : P) (i j : ℕ) (w : ℤ → K) :=
  ∀ B, CutMask y B → ∀ c, Cross x y z i j B (letter y c) w

include h in
omit [IsStrictOrderedRing K] in
theorem pull_cross (mask : CutMask y B)
    (ih : AllCuts (old h x) (old h y) (old h z) i j w) (c : P) :
    Cross x y z i j (fun f => B f ∧ pos f u < pos f v) (letter y c) w := by
  unfold Cross
  rw [pull_bulk h,pull_bulk h,pull_bulk h,pull_bulk h]
  let A := fun g => B (forget h g)
  let F := fun g => letter (K := K) y c (forget h g)
  change Cross (old h x) (old h y) (old h z) i j A F w
  by_cases wit : ∃ g, B (forget h g)
  · rcases pulled h y c with yes | no | eq
    · rw [show F = fun _ => 1 by funext g; simp [F,letter,yes]]
      exact constant_cross _ _ _ _ _ _ _ _
    · rw [show F = fun _ => 0 by funext g; simp [F,letter,no]]
      exact constant_cross _ _ _ _ _ _ _ _
    · rw [show F = letter (old h y) (old h c) by funext g; simp [F,letter,eq]]
      exact ih _ (pull_mask h mask wit) _
  exact empty_cross _ _ _ _ _ _ _ wit

theorem all_cuts (reg : Regular x y z i j) (pi : 1 ≤ i) (pj : 1 ≤ j)
    (hw : ∀ t, 0 < w t) (lc : LogConcave w) (ih : Smaller y w i j) :
    AllCuts x y z i j w := by
  induction n : widthAt y using Nat.strong_induction_on generalizing P with
  | ind n rec =>
    have next {Q : Type} [PartialOrder Q] [Fintype Q] {a b e : Q}
        (g : Regular a b e i j) (sm : widthAt b < widthAt y) : AllCuts a b e i j w := by
      exact rec _ (sm.trans_eq n) g (fun T _ _ r s t gr l => ih T r s t gr (l.trans sm)) rfl
    intro B mask c
    induction mask with
    | all => exact base_cross reg pi pj hw lc ih c
    | @yes A prev a _ =>
      by_cases f : Free y a
      · have eq (g : Word P) : a ∈ cut y g ↔ pos g a < pos g y := by
          rw [mem_cut]
          exact ⟨fun m => m.2.2,fun m => ⟨f.1,f.2,m⟩⟩
        simp only [eq]
        exact pull_cross f.2 prev (next (regular_before f.2 reg f)
          (Forced.smaller f.2 a f (fun m => m.1 (added f.2).le))) c
      apply empty_cross
      exact fun ⟨g,_,ha⟩ => f ((cut_ideal y g).1 _ ha)
    | @no A prev a prior =>
      by_cases f : Free y a
      · have eq (g : Word P) : a ∉ cut y g ↔ pos g y < pos g a := by
          have ne : pos g a ≠ pos g y := fun e => f.1 (pos_inj g e).le
          rw [mem_cut]
          exact ⟨fun no => lt_of_not_ge (fun le => no ⟨f.1,f.2,lt_of_le_of_ne le (fun e => ne (congrArg Fin.val e))⟩),
            fun l m => l.asymm m.2.2⟩
        simp only [eq]
        exact pull_cross f.1 prev (next (regular_after f.1 reg f)
          (Forced.smaller f.1 a f (fun m => m.2 (added f.1).le))) c
      have no (g : Word P) : a ∉ cut y g := fun m => f ((cut_ideal y g).1 _ m)
      simpa [no] using prior

def ExteriorInput (K : Type) [Field K] [LinearOrder K] (i j : ℕ) :=
  ∀ (Q : Type) [PartialOrder Q] [Fintype Q] (a b e : Q), Regular a b e i j →
    Anchor e (countAt (K := K) a b e (i+1) j (fun _ => True))
      (countAt a b e i (j+1) (fun _ => True))

def Ranks (K : Type) [Field K] [LinearOrder K] (x y z : P) (i j : ℕ) (B : Word P → Prop) :=
  Anchor z (countAt (K := K) x y z (i+1) j B) (countAt x y z i (j+1) B)

omit [IsStrictOrderedRing K] in
theorem empty_ranks (no : ¬ ∃ g, B g) : Ranks K x y z i j B := by
  have ne : ∀ g, ¬ B g := fun g m => no ⟨g,m⟩
  intro r s _
  simp [slice,countAt,ne]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem pull_slice (x y z : P) (i j r : ℕ) (B : Word P → Prop) :
    slice z (countAt (K := K) x y z i j (fun f => B f ∧ pos f u < pos f v)) r =
    slice (old h z) (countAt (old h x) (old h y) (old h z) i j (fun g => B (forget h g))) r := by
  have eq := sum_words h (fun f => if rank f z = r then countAt (K := K) x y z i j B f else 0)
  simp only [rank_eq,countAt,gaps] at eq
  refine Eq.trans ?_ (Eq.trans eq.symm ?_)
  case refine_2 =>
    apply sum_congr rfl
    intro g _
    unfold countAt gaps
    congr 2
  apply sum_congr rfl
  intro f _
  by_cases l : pos f u < pos f v <;> simp [l,countAt,gaps]
  congr 2

include h in
omit [IsStrictOrderedRing K] in
theorem pull_ranks (mask : CutMask y B)
    (ih : ∀ A, CutMask (old h y) A → Ranks K (old h x) (old h y) (old h z) i j A) :
    Ranks K x y z i j (fun f => B f ∧ pos f u < pos f v) := by
  intro r s lt
  simp only [pull_slice h]
  by_cases wit : ∃ g, B (forget h g)
  · exact ih _ (pull_mask h mask wit) r s lt
  exact empty_ranks (x := old h x) (y := old h y) (z := old h z) (i := i) (j := j)
    (B := fun g => B (forget h g)) wit r s lt

omit [IsStrictOrderedRing K] in
theorem all_ranks (reg : Regular x y z i j) (ext : ExteriorInput K i j) :
    ∀ B, CutMask y B → Ranks K x y z i j B := by
  induction n : widthAt y using Nat.strong_induction_on generalizing P with
  | ind n rec =>
    have next {Q : Type} [PartialOrder Q] [Fintype Q] {a b e : Q}
        (g : Regular a b e i j) (sm : widthAt b < widthAt y) :
        ∀ B, CutMask b B → Ranks K a b e i j B :=
      rec _ (sm.trans_eq n) g rfl
    intro B mask
    induction mask with
    | all => exact ext P x y z reg
    | @yes A prev a _ =>
      by_cases f : Free y a
      · have eq (g : Word P) : a ∈ cut y g ↔ pos g a < pos g y := by
          rw [mem_cut]
          exact ⟨fun m => m.2.2,fun m => ⟨f.1,f.2,m⟩⟩
        simp only [eq]
        exact pull_ranks f.2 prev (next (regular_before f.2 reg f)
          (Forced.smaller f.2 a f (fun m => m.1 (added f.2).le)))
      apply empty_ranks
      exact fun ⟨g,_,ha⟩ => f ((cut_ideal y g).1 _ ha)
    | @no A prev a prior =>
      by_cases f : Free y a
      · have eq (g : Word P) : a ∉ cut y g ↔ pos g y < pos g a := by
          have ne : pos g a ≠ pos g y := fun e => f.1 (pos_inj g e).le
          rw [mem_cut]
          exact ⟨fun no => lt_of_not_ge (fun le => no ⟨f.1,f.2,lt_of_le_of_ne le (fun e => ne (congrArg Fin.val e))⟩),
            fun l m => l.asymm m.2.2⟩
        simp only [eq]
        exact pull_ranks f.1 prev (next (regular_after f.1 reg f)
          (Forced.smaller f.1 a f (fun m => m.2 (added f.1).le)))
      have no (g : Word P) : a ∉ cut y g := fun m => f ((cut_ideal y g).1 _ m)
      simpa [no] using prior

theorem regular_edge (ext : ExteriorInput K i j) (pi : 1 ≤ i) (pj : 1 ≤ j)
    (reg : Regular x y z i j) (hw : ∀ a, 0 < w a) (lc : LogConcave w) :
    Restore.EdgeAt x y z w i j := by
  induction n : widthAt y using Nat.strong_induction_on generalizing P w with
  | ind n rec =>
    apply edge hw lc (all_ranks reg ext)
    intro c B mask g hg lg
    have ih : Smaller y g i j := by
      intro Q _ _ a b e r sm
      exact rec _ (sm.trans_eq n) r hg lg rfl
    exact all_cuts reg pi pj hg lg ih B mask c

end
end SharpPoset.Tilt
