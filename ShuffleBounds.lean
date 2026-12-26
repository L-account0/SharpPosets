module

public import TailCells

@[expose] public section

namespace SharpPoset.Shuffles
open Finset SharpCrossProducts.ShuffleLimit
open scoped Classical
noncomputable section
variable {P Q K : Type} [PartialOrder P] [Fintype P] [PartialOrder Q] [Fintype Q]
  [Field K] {x y z : P} {H : ℕ} {e : P → Q}

def term (x y z : P) (w : ℤ → K) (r t : ℕ) (A : Finset P → Prop) (f : Word P) :=
  if A (earlier f y) ∧ pos f x + r ≤ pos f y ∧ pos f y + t ≤ pos f z
    then w ((pos f y : ℤ) - r) else 0

def counts (x y z : P) (w : ℤ → K) (H r t : ℕ) (A : Finset P → Prop) :=
  ∑ f : Word P, ((lifts H (pos f x) : K) * lifts H (suffix f z)) * term x y z w r t A f

theorem expansion (L : Both K x z H e) (xy : x < y) (yz : y < z)
    (w : ℤ → K) (r t : ℕ) (A : Finset P → Prop) :
    tails (e x) (e y) (e z) (translate w (depth H)) r t (A ∘ restrictSet e) =
      counts x y z w H r t A := by
  unfold counts tails
  rw [← L.sum (term x y z w r t A)]
  apply sum_congr rfl
  intro g _
  have eq : restrictSet e (earlier g (e y)) = earlier (L.erase g) y := by
    ext a
    simp [restrictSet,earlier]
    exact L.order g a y
  have xz := (xy.trans yz).le
  simp only [Function.comp_apply,eq,term,translate,L.shift g x le_rfl xz,
    L.shift g y xy.le yz.le,L.shift g z xz le_rfl]
  by_cases h : A (earlier (L.erase g) y)
  · simp only [h,true_and]
    split_ifs <;> first | rfl | (congr 1; omega)
  · simp [h]

variable [LinearOrder K] [IsStrictOrderedRing K]

def denom (K : Type) [Field K] (n H r t : ℕ) : K :=
  (lifts H 0 : K)^2 * (H : K)^(n-1-r-t)

def scaled (x y z : P) (w : ℤ → K) (H r t : ℕ) (A : Finset P → Prop) :=
  counts x y z w H r t A / denom K (Fintype.card P) H r t

theorem scaled_bounds [Archimedean K] (xy : x < y) (yz : y < z) (w : ℤ → K)
    (hw : ∀ a, 0 < w a) (lc : LogConcave w) (hp : 0 < H) :
    Bounds (scaled x y z w H) := by
  obtain ⟨R,po,ft,d,⟨L⟩⟩ := both_exists K (xy.trans yz).le H
  have raw : Bounds (counts x y z w H) := by
    intro i j hi hj
    obtain ⟨hall,first⟩ := tail_bounds (L.mono xy) (L.mono yz) (translate w (depth H))
      (fun a => hw _) (translate_lc w _ lc) i j hi hj
    have total (r t : ℕ) := expansion L xy yz w r t (fun _ => True)
    simp only [Function.comp_def] at total
    constructor
    · intro A B ab
      have test := hall _ _ (ab.restrict L.inj)
      rw [expansion L xy yz,expansion L xy yz,total,total] at test
      exact test
    simp only [First,total] at first
    exact first
  intro i j hi hj
  obtain ⟨hall,first⟩ := raw i j hi hj
  have dp (r t : ℕ) : 0 < denom K (Fintype.card P) H r t := by
    have lp : 0 < lifts H 0 := Nat.choose_pos (by omega)
    unfold denom
    positivity
  constructor
  · intro A B ab
    unfold scaled
    rw [div_mul_div_comm,div_mul_div_comm,mul_comm (denom K _ H i (j+1))]
    exact (div_le_div_iff_of_pos_right (mul_pos (dp _ _) (dp _ _))).mpr (hall A B ab)
  have eq (r t : ℕ) : denom K (Fintype.card P) H (r+1) t =
      denom K (Fintype.card P) H r (t+1) := by
    unfold denom
    rw [show Fintype.card P - 1 - (r+1) - t = Fintype.card P - 1 - r - (t+1) by omega]
  simp only [First,scaled]
  rw [div_mul_div_comm,← mul_div_assoc (((i : K)+1) / i),div_mul_div_comm,eq (i+1) j,eq i j,
    mul_comm (denom K _ H i (j+1))]
  exact (div_le_div_iff_of_pos_right (mul_pos (dp _ _) (dp _ _))).mpr first

end
end SharpPoset.Shuffles
