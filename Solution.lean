module

public import ExactGaps

@[expose] public section

/-! The weighted coupling and both sharp inequalities for arbitrary marks. -/
namespace SharpPoset
open Shuffles
noncomputable section
variable {K P : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K]
  [PartialOrder P] [Fintype P] {w : ℤ → K}

theorem ordered : OrderedCase K := by
  intro Q po ft x y z xy yz g hg lc i j hi hj
  have bounds (n : ℕ) (hn : 0 < n) := scaled_bounds xy yz g hg lc hn i j hi hj
  have total (r t : ℕ) :
      Lim (fun H => Shuffles.scaled x y z g H r t (fun _ => True)) (table x y z g r t) := by
    simpa only [cell,ite_true,table] using exact_gaps x y z g r t (fun _ => True)
  constructor
  · intro A B ab
    exact ((exact_gaps x y z g (i+1) j A).mul (total i (j+1))).compare
      ((exact_gaps x y z g i (j+1) B).mul (total (i+1) j))
      (fun n hn => (bounds n hn).1 A B ab)
  exact ((total (i+2) j).mul (total i (j+1))).compare
    (((Lim.const (((i : K)+1)/i)).mul (total (i+1) j)).mul (total (i+1) (j+1)))
    (fun n hn => (bounds n hn).2)

theorem paper (x y z : P) (nn : ∀ a, 0 ≤ w a) (lc : LogConcave w)
    (supp : IntervalSupport w) :
    Adjacent x y z w ∧
    (∀ i j, 0 < i → 0 < j → First (table x y z w) i j) ∧
    (∀ i j, 0 < i → 0 < j → Second (suffixTable x y z w) i j) :=
  from_ordered ordered x y z nn lc supp

end
end SharpPoset
