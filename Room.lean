module

public import AffineCells
public import Mathlib.Algebra.Order.Archimedean.Basic

@[expose] public section

/-! Section 6. Remove both room conditions by successive one-letter
enlargements and comparison of quadratic leading coefficients. -/
namespace SharpPoset.Padding
open Finset
open scoped Classical
noncomputable section
variable {K P : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K]
  [PartialOrder P] [Fintype P] {x y z : P} {w : ℤ → K} {i j l r : ℕ}

theorem leading (a b c d u v s t q : K)
    (cmp : ∀ n : ℕ, ((n+1 : K)*a+u) * ((n+1 : K)*b+v) ≤
      q * ((n+1 : K)*c+s) * ((n+1 : K)*d+t)) : a*b ≤ q*c*d := by
  by_contra! gt
  let B := q*c*t + q*d*s - a*v - b*u
  let C := q*s*t - u*v
  obtain ⟨n,hn⟩ := exists_nat_gt ((B + |C|) / (a*b-q*c*d))
  have lt := (div_lt_iff₀ (sub_pos.mpr gt)).mp hn
  have pos : 0 < (n : K)+1 := by positivity
  have lin := mul_lt_mul_of_pos_left lt pos
  have const := mul_nonneg (Nat.cast_nonneg (α := K) n) (abs_nonneg C)
  have quad := mul_pos pos (sub_pos.mpr gt)
  have le := le_abs_self C
  unfold B C at *
  linarith only [cmp n,lin,const,quad,le]

def Stage (K : Type) [Field K] [LinearOrder K] (i j l r : ℕ) :=
  ∀ (P : Type) [PartialOrder P] [Fintype P] (x y z : P), Regular x y z l r →
    ∀ w : ℤ → K, (∀ t, 0 < w t) → LogConcave w →
      PrefixHall x y z w i j ∧ First (table x y z w) i j

omit [Archimedean K] in
theorem start (hi : 0 < i) (hj : 0 < j) : Stage K i j (i+1) j := by
  intro Q _ _ a b c reg g hg lg
  have reg' : Regular a b c i j :=
    ⟨reg.left,reg.right,(Nat.le_succ i).trans reg.roomL,reg.roomR⟩
  exact ⟨prefix_of_edge (fun t => (hg t).le) (regular_coupling reg' hi hj hg lg),
    regular_first_bound reg hi hj hg lg⟩

theorem transfer (lo : Bool)
    (lifts : ∀ N, ∃ (Q : Type) (_ : PartialOrder Q) (_ : Fintype Q) (e : P → Q),
      Nonempty (Layout (K := K) lo y N e) ∧
      PrefixHall (e x) (e y) (e z) (translate w (shift lo N)) i j ∧
      First (table (e x) (e y) (e z) (translate w (shift lo N))) i j) :
    PrefixHall x y z w i j ∧ First (table x y z w) i j := by
  let R := residue lo x y z w
  let T := fun a b => R a b (fun _ => True)
  constructor
  · intro A B compat
    rw [← one_mul (cell x y z w i (j+1) B)]
    apply leading _ _ _ _ (R (i+1) j A) (T i (j+1)) (R i (j+1) B) (T (i+1) j)
    intro N
    obtain ⟨Q,po,ft,e,⟨L⟩,hall,_⟩ := lifts N
    have cmp := hall _ _ (compat.restrict L.inj)
    rw [affine L,affine L,affine_table L,affine_table L] at cmp
    rw [one_mul]
    exact cmp
  unfold First
  apply leading _ _ _ _ (T (i+2) j) (T i (j+1)) (T (i+1) j) (T (i+1) (j+1))
  intro N
  obtain ⟨Q,po,ft,e,⟨L⟩,_,cmp⟩ := lifts N
  unfold First at cmp
  simp only [affine_table L] at cmp
  exact cmp

theorem drop_left (h : Stage K i j (l+1) r) : Stage K i j l r := by
  intro Q _ _ a b c reg g hg lg
  apply transfer true
  intro N
  obtain ⟨R,po,ft,e,valid,L⟩ := lower K reg N
  exact ⟨R,po,ft,e,L,h R _ _ _ valid _ (fun _ => hg _) (translate_lc _ _ lg)⟩

theorem drop_right (h : Stage K i j l (r+1)) : Stage K i j l r := by
  intro Q _ _ a b c reg g hg lg
  apply transfer false
  intro N
  obtain ⟨R,po,ft,e,valid,L⟩ := upper K reg N
  exact ⟨R,po,ft,e,L,h R _ _ _ valid _ (fun _ => hg _) (translate_lc _ _ lg)⟩

theorem no_room (hi : 0 < i) (hj : 0 < j) : Stage K i j 0 0 := by
  have left (n : ℕ) : Stage K i j n j → Stage K i j 0 j := by
    induction n with
    | zero => exact id
    | succ n ih => exact fun h => ih (drop_left h)
  have right (n : ℕ) : Stage K i j 0 n → Stage K i j 0 0 := by
    induction n with
    | zero => exact id
    | succ n ih => exact fun h => ih (drop_right h)
  exact right j (left (i+1) (start hi hj))

theorem special (reg : Regular x y z 0 0) (pos : ∀ a, 0 < w a) (lc : LogConcave w) :
    Conclusions x y z w := fun _ _ hi hj => no_room hi hj P x y z reg w pos lc

end
end SharpPoset.Padding
