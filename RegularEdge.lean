module

public import Wiring
public import CutOrder

@[expose] public section

/-! Section 4. Read both slot inclusions back from the marked chain. -/
namespace SharpPoset.Separator
open Finset Multi
open scoped Classical
noncomputable section
variable {P K : Type} [PartialOrder P] [Fintype P]
  {y : P} {x z : Without y} {i j : ℕ}
  (reg : Regular x.val y z.val i j) (hi : 0 < i) (hj : 0 < j)

variable {a b : Projected x z i j}

theorem before_mem (g : Projected x z i j) (v : Without y) :
    v.val ∈ beforeSlot g ↔ pos g.val v < pos g.val x + i := by
  constructor
  · intro h
    obtain ⟨u,hu,e⟩ := mem_image.mp h
    have eq : u = v := Subtype.ext e
    subst u
    exact (mem_filter.mp hu).2
  intro h
  exact mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

theorem through_mem (g : Projected x z i j) (v : Without y) :
    v.val ∈ insert (letter hj g).val (beforeSlot g) ↔ pos g.val v ≤ pos g.val x + i := by
  rw [mem_insert,before_mem]
  have l := letter_pos hj g
  constructor
  · rintro (e|lt)
    · rw [show v = letter hj g from Subtype.ext e,l]
    exact lt.le
  intro h
  rcases h.eq_or_lt with eq|lt
  · exact .inl (congrArg Subtype.val (pos_inj g.val (eq.trans l.symm)))
  exact .inr lt

theorem read_gain
    (nest : ∀ m, earlier (send reg hi hj a) (mark reg m) ⊆
      earlier (send reg hi hj b) (mark reg m)) : Gain hj a b := by
  have transfer (v : Without y) (m : Marks i j)
      (lt : expand i j (pos a.val x) (pos a.val v) < ranks (pos a.val x) m) :
      expand i j (pos b.val x) (pos b.val v) < ranks (pos b.val x) m := by
    rw [← send_fits reg hi hj a m,← send_old reg hi hj a v] at lt
    rw [← send_fits reg hi hj b m,← send_old reg hi hj b v]
    exact (mem_filter.mp (nest m (mem_filter.mpr ⟨mem_univ (old reg v),lt⟩))).2
  constructor
  · intro c hc
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hc
    rw [before_mem]
    have lt := (mem_filter.mp hv).2
    by_cases l : 1 < i
    · let k : Tag i j := ⟨false,by simpa using l⟩
      have t := transfer v (.inr k) (by
        change expand _ _ _ _ < pos a.val x + i
        rw [expand,ite_eq_left lt]; exact lt)
      change expand _ _ _ _ < pos b.val x + i at t
      unfold expand at t
      split_ifs at t <;> omega
    by_cases e : v = x
    · subst v; omega
    have ne := (pos_inj a.val).ne e
    have t := transfer v (.inl false) (by
      change expand _ _ _ _ < pos a.val x
      rw [expand,ite_eq_left lt]; omega)
    change expand _ _ _ _ < pos b.val x at t
    unfold expand at t
    split_ifs at t <;> omega
  intro c hc
  have oldLetter : ∃ v : Without y, c = v.val := by
    rcases mem_insert.mp hc with eq|h
    · exact ⟨_,eq⟩
    obtain ⟨v,_,e⟩ := mem_image.mp h
    exact ⟨v,e.symm⟩
  obtain ⟨v,rfl⟩ := oldLetter
  rw [through_mem] at hc ⊢
  by_cases l : 1 < j
  · let k : Tag i j := ⟨true,by simpa using l⟩
    have t := transfer v (.inr k) (by
      change expand _ _ _ _ < pos a.val x + i + extra i + 1
      unfold expand
      split_ifs <;> omega)
    change expand _ _ _ _ < pos b.val x + i + extra i + 1 at t
    unfold expand at t
    split_ifs at t <;> omega
  have t := transfer v (.inl true) (by
    change expand _ _ _ _ < pos a.val x + i + j + extra i + extra j
    unfold expand
    split_ifs <;> omega)
  change expand _ _ _ _ < pos b.val x + i + j + extra i + extra j at t
  unfold expand at t
  split_ifs at t <;> omega

variable (K) [Field K] [LinearOrder K] [IsStrictOrderedRing K]

include reg hi in
theorem shifted : Shift K x z i hj := by
  intro r hr hs
  obtain ⟨a,ha⟩ := card_pos.mp (Nat.cast_pos.mp hr)
  let p := pos a.val x
  have e : r = p+i+j+2 := by
    have h := (mem_filter.mp ha).2
    have := a.property.1
    unfold p
    omega
  have e' : r+1 = (p+1)+i+j+2 := by omega
  refine lift_pair hj hr hs (mark reg) (ranks p) (ranks_inj hi hj p) (ordered reg hi hj p)
    (loose reg) (spaced hi hj p) (encode reg hi hj e rfl)
    (encode reg hi hj e' (ranks_next p).symm) ?_
  intro u v h
  apply read_gain reg hi hj
  intro m
  have t := h m
  rw [encode_val,encode_val] at t
  exact t

include hi hj in
theorem exterior_input : Tilt.ExteriorInput K i j :=
  by
    apply exterior K hi hj
    intro Q _ _ b a e h
    exact shifted K h hi hj

end
end SharpPoset.Separator

namespace SharpPoset
noncomputable section
variable {P K : Type} [PartialOrder P] [Fintype P]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {x y z : P} {i j : ℕ} {w : ℤ → K}

theorem regular_coupling (reg : Regular x y z i j) (hi : 0 < i) (hj : 0 < j)
    (hw : ∀ a, 0 < w a) (lc : LogConcave w) : Restore.EdgeAt x y z w i j :=
  Tilt.regular_edge (Separator.exterior_input K hi hj) hi hj reg hw lc

theorem regular_first_bound (reg : Regular x y z (i+1) j) (hi : 0 < i) (hj : 0 < j)
    (hw : ∀ a, 0 < w a) (lc : LogConcave w) : First (table x y z w) i j := by
  have p := weight_positive reg w hw (i+1) (j+1) (by omega) (by omega) (by omega) le_rfl
  have q := weight_positive reg w hw (i+2) j (by omega) le_rfl hj (by omega)
  obtain ⟨e⟩ := regular_coupling reg (by omega) hj hw lc p q
  exact first_of_edge reg w hw lc hi hj e

theorem regular_second_bound (reg : Regular x y z i (j+1)) (hi : 0 < i) (hj : 0 < j)
    (hw : ∀ a, 0 < w a) (lc : LogConcave w) : Second (suffixTable x y z w) i j :=
  (second_iff_dual_first x y z w i j).mpr (regular_first_bound (dual_regular reg) hj hi hw lc)

end
end SharpPoset
