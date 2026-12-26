module

public import Force

@[expose] public section

/-! Finite ordered-field approximation for the suffix tests in Section 4.
A geometric penalty preserves log-concavity and tends to the indicator
of the retained half-line. -/
namespace SharpPoset.Tilt
open Finset HallStep
open scoped Classical
noncomputable section
variable {K P : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [PartialOrder P] [Fintype P] {w : ℤ → K} {t : K}

def penalty (w : ℤ → K) (d : ℤ → ℕ) (t : K) := fun a => w a * t ^ d a

def Convex (d : ℤ → ℕ) := ∀ a, d a + d a ≤ d (a-1) + d (a+1)

theorem penalty_pos (hw : ∀ a, 0 < w a) (d : ℤ → ℕ) (ht : 0 < t) :
    ∀ a, 0 < penalty w d t a := fun _ => mul_pos (hw _) (pow_pos ht _)

theorem power_antitone (ht : 0 < t) (le : t ≤ 1) {i j : ℕ} (h : i ≤ j) :
    t ^ j ≤ t ^ i := by
  induction h with
  | refl => exact le_rfl
  | @step n _ ih =>
    rw [pow_succ]
    exact (mul_le_of_le_one_right (pow_pos ht n).le le).trans ih

theorem penalty_lc (lc : LogConcave w)
    {d : ℤ → ℕ} (hd : Convex d) (ht : 0 < t) (le : t ≤ 1) :
    LogConcave (penalty w d t) := by
  intro a
  unfold penalty
  rw [mul_mul_mul_comm,mul_pow,← pow_add,pow_two (t ^ d a),← pow_add]
  exact mul_le_mul (lc a) (power_antitone ht le (hd a)) (pow_pos ht _).le (sq_nonneg _)

def upper (k a : ℤ) := (a-k).toNat
def lower (k a : ℤ) := (k-a).toNat

theorem upper_convex (k : ℤ) : Convex (upper k) := by
  intro a
  unfold upper
  omega

theorem lower_convex (k : ℤ) : Convex (lower k) := by
  intro a
  unfold lower
  omega

/-- A bound valid for every sufficiently small positive field element
also holds with the error term removed. -/
theorem close {a b c : K} (hc : 0 ≤ c)
    (h : ∀ t : K, 0 < t → t ≤ 1 → a ≤ b + t * c) : a ≤ b := by
  by_contra! lt
  have pos : 0 < c+1 := by linarith
  let t := min 1 ((a-b)/(c+1))
  have tp : 0 < t := lt_min zero_lt_one (div_pos (sub_pos.mpr lt) pos)
  have tl : t ≤ 1 := min_le_left _ _
  have e : t * (c+1) ≤ a-b := (le_div_iff₀ pos).mp (min_le_right _ _)
  linarith [h t tp tl]

/-- A finite sum of nonnegative coefficients times powers of t. -/
def poly {S : Type} [Fintype S] (a : S → K) (d : S → ℕ) (t : K) :=
  ∑ s, a s * t ^ d s

variable {S T : Type} [Fintype S] [Fintype T]

theorem poly_lower (a : S → K) (d : S → ℕ) (ha : ∀ s, 0 ≤ a s) (ht : 0 < t) :
    poly a d 0 ≤ poly a d t := by
  apply sum_le_sum
  intro s _
  apply mul_le_mul_of_nonneg_left _ (ha s)
  by_cases e : d s = 0
  · simp [e]
  rw [zero_pow e]
  exact (pow_pos ht _).le

theorem poly_upper (a : S → K) (d : S → ℕ) (ha : ∀ s, 0 ≤ a s)
    (ht : 0 < t) (le : t ≤ 1) :
    poly a d t ≤ poly a d 0 + t * ∑ s, a s := by
  rw [poly,poly,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro s _
  by_cases e : d s = 0
  · simp only [e,pow_zero,mul_one]
    exact le_add_of_nonneg_right (mul_nonneg ht.le (ha s))
  rw [zero_pow e,mul_zero,zero_add,mul_comm t]
  exact mul_le_mul_of_nonneg_left ((power_antitone ht le (Nat.one_le_iff_ne_zero.mpr e)).trans_eq
    (pow_one t)) (ha s)

theorem poly_limit (a : S → K) (d : S → ℕ) (b : T → K) (e : T → ℕ)
    (ha : ∀ s, 0 ≤ a s) (hb : ∀ s, 0 ≤ b s)
    (cmp : ∀ t : K, 0 < t → t ≤ 1 → poly a d t ≤ poly b e t) :
    poly a d 0 ≤ poly b e 0 := by
  apply close (sum_nonneg fun s _ => hb s)
  intro t ht le
  exact (poly_lower a d ha ht).trans ((cmp t ht le).trans (poly_upper b e hb ht le))

def total (a : S → K) (f : S → ℤ) (w : ℤ → K) := ∑ s, a s * w (f s)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem product (a b : S → K) (f : S → ℤ) (w : ℤ → K) (d : ℤ → ℕ) (t : K) :
    total a f (penalty w d t) * total b f (penalty w d t) =
      poly (fun p : S × S => a p.1 * w (f p.1) * (b p.2 * w (f p.2)))
        (fun p => d (f p.1) + d (f p.2)) t := by
  unfold total poly
  rw [sum_mul,show (∑ p : S × S, a p.1 * w (f p.1) * (b p.2 * w (f p.2)) *
    t ^ (d (f p.1) + d (f p.2))) = _ from Finset.sum_product ..]
  apply sum_congr rfl
  intro u _
  rw [mul_sum]
  apply sum_congr rfl
  intro v _
  simp only [penalty,pow_add]
  ring

theorem cross_limit (a b c e : S → K) (f : S → ℤ) (w : ℤ → K) (d : ℤ → ℕ)
    (ha : ∀ s, 0 ≤ a s) (hb : ∀ s, 0 ≤ b s) (hc : ∀ s, 0 ≤ c s) (he : ∀ s, 0 ≤ e s)
    (hw : ∀ z, 0 ≤ w z)
    (cmp : ∀ t : K, 0 < t → t ≤ 1 →
      total a f (penalty w d t) * total b f (penalty w d t) ≤
      total c f (penalty w d t) * total e f (penalty w d t)) :
    total a f (penalty w d 0) * total b f (penalty w d 0) ≤
      total c f (penalty w d 0) * total e f (penalty w d 0) := by
  simp only [product] at cmp ⊢
  exact poly_limit _ _ _ _
    (fun _ => mul_nonneg (mul_nonneg (ha _) (hw _)) (mul_nonneg (hb _) (hw _)))
    (fun _ => mul_nonneg (mul_nonneg (hc _) (hw _)) (mul_nonneg (he _) (hw _))) cmp

inductive Truncation (w : ℤ → K) : (ℤ → K) → Prop where
  | base : Truncation w w
  | cut {g} (prev : Truncation w g) (d : ℤ → ℕ) (hd : Convex d) :
      Truncation w (penalty g d 0)

theorem trunc_nn {g : ℤ → K} (hw : ∀ z, 0 ≤ w z) (h : Truncation w g) :
    ∀ z, 0 ≤ g z := by
  induction h with
  | base => exact hw
  | cut _ _ _ ih => exact fun z => mul_nonneg (ih z) (pow_nonneg le_rfl _)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem trunc_penalty {g : ℤ → K} (h : Truncation w g) (d : ℤ → ℕ) (t : K) :
    Truncation (penalty w d t) (penalty g d t) := by
  induction h with
  | base => exact .base
  | @cut g _ e he ih =>
    have eq : penalty (penalty g e 0) d t = penalty (penalty g d t) e 0 := by
      funext z
      exact mul_right_comm _ _ _
    rw [eq]
    exact .cut ih e he

theorem trunc_order (a b c e : S → K) (f : S → ℤ)
    (ha : ∀ s, 0 ≤ a s) (hb : ∀ s, 0 ≤ b s) (hc : ∀ s, 0 ≤ c s) (he : ∀ s, 0 ≤ e s)
    (cmp : ∀ g : ℤ → K, (∀ z, 0 < g z) → LogConcave g →
      total a f g * total b f g ≤ total c f g * total e f g)
    (hw : ∀ z, 0 < w z) (lc : LogConcave w) {g : ℤ → K} (h : Truncation w g) :
    total a f g * total b f g ≤ total c f g * total e f g := by
  induction h generalizing a b c e with
  | base => exact cmp _ hw lc
  | @cut g prev d hd ih =>
    apply cross_limit _ _ _ _ _ g d ha hb hc he (trunc_nn (fun z => (hw z).le) prev)
    intro t ht le
    let scale := fun (a : S → K) s => a s * t ^ d (f s)
    have nn (a : S → K) (h : ∀ s, 0 ≤ a s) (s : S) : 0 ≤ scale a s :=
      mul_nonneg (h s) (pow_pos ht _).le
    have eq (a : S → K) (v : ℤ → K) : total (scale a) f v = total a f (penalty v d t) := by
      apply sum_congr rfl
      intro s _
      unfold scale penalty
      ring
    simp only [← eq]
    apply ih _ _ _ _ (nn a ha) (nn b hb) (nn c hc) (nn e he)
    intro v hv lv
    simp only [eq]
    exact cmp _ (penalty_pos hv _ ht) (penalty_lc lv hd ht le)

variable {x y z : P} {A : Word P → Prop} {i j : ℕ}

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem at_zero (w : ℤ → K) (d : ℤ → ℕ) (a : ℤ) :
    penalty w d 0 a = if d a = 0 then w a else 0 := by
  by_cases e : d a = 0
  · simp [penalty,e]
  simp [penalty,e,zero_pow]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem split_tests (w : ℤ → K) (x : P) (L : ℕ) (h : Mask y z A) :
    ∃ B, CutMask y B ∧ ∃ g, Truncation w g ∧ ∀ f : Word P, rank f z = rank f x + L →
      (if A f then w ((rank f x : ℤ) - 1) else 0) =
      (if B f then g ((rank f x : ℤ) - 1) else 0) := by
  induction h with
  | all => exact ⟨_,.all,w,.base,fun _ _ => rfl⟩
  | @yes A _ u ih =>
    obtain ⟨B,hb,g,hg,eq⟩ := ih
    obtain ⟨c|t,_⟩ := u
    · refine ⟨_,.yes hb c,g,hg,?_⟩
      intro f hf
      by_cases hc : c ∈ cut y f <;> simp [features,hc,eq f hf]
    let k : ℤ := (Fintype.card P : ℤ) - L - t - 2
    refine ⟨B,hb,_,.cut hg _ (upper_convex k),?_⟩
    intro f hf
    have e : upper k (↑(rank f x) - 1) = 0 ↔ t < Fintype.card P - rank f z := by
      unfold upper k
      omega
    rw [at_zero]
    by_cases ht : t < Fintype.card P - rank f z <;> simp [features,ht,e,eq f hf]
  | @no A _ u ih =>
    obtain ⟨B,hb,g,hg,eq⟩ := ih
    obtain ⟨c|t,_⟩ := u
    · refine ⟨_,.no hb c,g,hg,?_⟩
      intro f hf
      by_cases hc : c ∈ cut y f <;> simp [features,hc,eq f hf]
    let k : ℤ := (Fintype.card P : ℤ) - L - t - 1
    refine ⟨B,hb,_,.cut hg _ (lower_convex k),?_⟩
    intro f hf
    have e : lower k (↑(rank f x) - 1) = 0 ↔ ¬ t < Fintype.card P - rank f z := by
      unfold lower k
      omega
    rw [at_zero]
    by_cases ht : t < Fintype.card P - rank f z <;> simp [features,ht,e,eq f hf]

def coeff (x y z : P) (i j : ℕ) (A : Word P → Prop) (F : Word P → K) (f : Word P) :=
  if A f ∧ gaps x y z i j f then F f else 0

def bulk (x y z : P) (i j : ℕ) (A : Word P → Prop) (F : Word P → K) (w : ℤ → K) :=
  total (coeff x y z i j A F) (fun f => (rank f x : ℤ) - 1) w

def Cross (x y z : P) (i j : ℕ) (A : Word P → Prop) (F : Word P → K) (w : ℤ → K) :=
  bulk x y z i (j+1) A F w * bulk x y z (i+1) j A (fun _ => 1) w ≤
    bulk x y z (i+1) j A F w * bulk x y z i (j+1) A (fun _ => 1) w

omit [IsStrictOrderedRing K] in
theorem coeff_nn (x y z : P) (i j : ℕ) (A : Word P → Prop) {F : Word P → K}
    (nn : ∀ f, 0 ≤ F f) (f : Word P) : 0 ≤ coeff x y z i j A F f := by
  unfold coeff
  split
  · exact nn _
  exact le_rfl

theorem cross_mask (hw : ∀ z, 0 < w z) (lc : LogConcave w) (h : Mask y z A)
    {F : Word P → K} (nn : ∀ f, 0 ≤ F f)
    (cmp : ∀ B, CutMask y B → ∀ g : ℤ → K, (∀ a, 0 < g a) → LogConcave g →
      Cross x y z i j B F g) : Cross x y z i j A F w := by
  obtain ⟨B,hb,g,hg,eq⟩ := split_tests w x (i+j+1) h
  have tr (a b : ℕ) (sz : a+b = i+j+1) (G : Word P → K) :
      bulk x y z a b A G w = bulk x y z a b B G g := by
    apply sum_congr rfl
    intro f _
    by_cases gap : gaps x y z a b f
    · have r := eq f (by unfold gaps at gap; omega)
      have e := congrArg (fun t => G f * t) r
      by_cases ha : A f <;> by_cases hn : B f <;> simp [coeff,gap,ha,hn] at e ⊢ <;> exact e
    simp [coeff,gap]
  unfold Cross
  rw [tr i (j+1) (by omega),tr (i+1) j (by omega),tr (i+1) j (by omega),tr i (j+1) (by omega)]
  exact trunc_order _ _ _ _ _ (coeff_nn _ _ _ _ _ _ nn)
    (coeff_nn _ _ _ _ _ _ (fun _ => zero_le_one)) (coeff_nn _ _ _ _ _ _ nn)
    (coeff_nn _ _ _ _ _ _ (fun _ => zero_le_one)) (cmp B hb) hw lc hg

omit [IsStrictOrderedRing K] in
theorem masked_mean (p : Law (Word P) K) (F : Word P → K) (c : K)
    (hp : ∀ f, p.mass f = c * masked (law x y z w i j) A f) :
    p.mean F = (c / table x y z w i j) * bulk x y z i j A F w := by
  unfold bulk total Law.mean
  rw [mul_sum]
  apply sum_congr rfl
  intro f _
  rw [hp]
  by_cases a : A f <;> by_cases b : gaps x y z i j f <;>
    simp [masked,law,weight,coeff,a,b,div_eq_mul_inv]
  ring

theorem reached (hw : ∀ a, 0 < w a) (lc : LogConcave w)
    (hp : 0 < table x y z w (i+1) j) (hq : 0 < table x y z w i (j+1))
    (p q : Law (Word P) K)
    (reach : Reach y z (wordLaw x y z w (fun a => (hw a).le) (i+1) j hp)
      (wordLaw x y z w (fun a => (hw a).le) i (j+1) hq) p q)
    (F : Word P → K) (nn : ∀ f, 0 ≤ F f)
    (cmp : ∀ B, CutMask y B → ∀ g : ℤ → K, (∀ a, 0 < g a) → LogConcave g →
      Cross x y z i j B F g) : q.mean F ≤ p.mean F := by
  obtain ⟨A,h,c,d,hc,hd,ep,eq⟩ := common_mask reach
  have e (G : Word P → K) := masked_mean (x := x) (y := y) (z := z)
    (w := w) (i := i+1) (j := j) (A := A) p G c ep
  have f (G : Word P → K) := masked_mean (x := x) (y := y) (z := z)
    (w := w) (i := i) (j := j+1) (A := A) q G d eq
  have ord := cross_mask hw lc h nn cmp
  have tp := e (fun _ => 1)
  have tq := f (fun _ => 1)
  simp only [Law.mean,mul_one,p.total,q.total] at tp tq
  rw [f F,e F]
  calc
    _ = (d / table x y z w i (j+1) * (c / table x y z w (i+1) j)) *
        (bulk x y z i (j+1) A F w * bulk x y z (i+1) j A (fun _ => 1) w) := by
          rw [mul_mul_mul_comm,← tp,mul_one]
    _ ≤ _ := by
      apply le_trans (mul_le_mul_of_nonneg_left ord
        (mul_pos (div_pos hd hq) (div_pos hc hp)).le)
      rw [mul_comm (d / _),mul_mul_mul_comm,← tq,mul_one]


theorem edge (hw : ∀ a, 0 < w a) (lc : LogConcave w)
    (anchor : ∀ B, CutMask y B →
      Anchor z (countAt (K := K) x y z (i+1) j B) (countAt x y z i (j+1) B))
    (cmp : ∀ c B, CutMask y B → ∀ g : ℤ → K, (∀ a, 0 < g a) → LogConcave g →
      Cross x y z i j B (letter y c) g) :
    Restore.EdgeAt x y z w i j := by
  let nn := fun a => (hw a).le
  apply edge_at_gaps x y z w nn i j
  rintro hq hp p q reach ⟨c|t,_⟩
  · have h := reached hw lc hp hq p q reach (letter y c)
      (fun f => (letter_bounds _ _ f).1) (cmp c)
    simpa [Law.mean,letter,test,flag,features] using h
  · have h := reached_anchor x y z w nn i j hq hp
      (mask_anchor x y z i j anchor) p q reach
    simpa [Law.mean,test,flag,features] using anchor_tail z p q h t

end
end SharpPoset.Tilt
