module

public import Rails

@[expose] public section

/-! Positions of old letters and separator marks in the enlarged word. -/
namespace SharpPoset.Separator
open Finset Multi
open scoped Classical
noncomputable section
variable {P : Type} [PartialOrder P] [Fintype P] {y : P} {x z : Without y} {i j p : ℕ}
variable (reg : Regular x.val y z.val i j)

theorem tag_card (i j : ℕ) : Fintype.card (Tag i j) = extra i + extra j := by
  unfold Tag
  rw [Fintype.card_subtype]
  have u : (univ : Finset Bool) = {false,true} := by ext b; cases b <;> simp
  rw [u]
  by_cases l : 1 < i <;> by_cases r : 1 < j <;> simp [extra,l,r,filter_insert]; decide

theorem rail_card : Fintype.card (Rail reg) = Fintype.card (Without y) + extra i + extra j := by
  change Fintype.card (Without y ⊕ Tag i j) = _
  rw [Fintype.card_sum,tag_card,Nat.add_assoc]

def expand (i j p n : ℕ) :=
  if n < p+i then n else if n = p+i then n + extra i else n + extra i + extra j

def compress (i j p n : ℕ) :=
  if n < p+i then n else if n = p+i+extra i then p+i else n - extra j - extra i

theorem expand_strict (i j p : ℕ) : StrictMono (expand i j p) := by
  intro a b lt
  unfold expand
  split_ifs <;> omega

theorem compress_expand (i j p n : ℕ) : compress i j p (expand i j p n) = n := by
  unfold compress expand
  split_ifs <;> omega

theorem vacant (k : Tag i j) (p n : ℕ) : expand i j p n ≠ ranks p (.inr k) := by
  rcases k with ⟨(_|_),h⟩ <;> have hh := h <;> simp at hh <;>
    simp [ranks,expand,extra,hh] <;> split_ifs <;> omega

theorem expand_compress (n : ℕ) (free : ∀ k : Tag i j, n ≠ ranks p (.inr k)) :
    expand i j p (compress i j p n) = n := by
  have l (h : 1 < i) : n ≠ p+i := free ⟨false,by simpa using h⟩
  have r (h : 1 < j) : n ≠ p+i+extra i+1 := free ⟨true,by simpa using h⟩
  by_cases hl : 1 < i <;> by_cases hr : 1 < j <;>
    simp [extra,hl,hr] at l r <;> simp only [compress,expand,extra,hl,hr,ite_false,ite_true] <;>
    split_ifs <;> omega

def wire (p : ℕ) (g : Word (Without y)) (u : Rail reg) :=
  match (u : Without y ⊕ Tag i j) with
  | .inl a => expand i j p (pos g a)
  | .inr k => ranks p (.inr k)

theorem wire_inj (hi : 0 < i) (hj : 0 < j) (p : ℕ) (g : Word (Without y)) :
    Function.Injective (wire reg p g) := by
  rintro (a|k) (b|l) e
  · exact congrArg Sum.inl (pos_inj g ((expand_strict i j p).injective e))
  · exact (vacant l p (pos g a) e).elim
  · exact (vacant k p (pos g b) e.symm).elim
  exact congrArg Sum.inr (Sum.inr.inj (ranks_inj hi hj p
    (show ranks p (.inr k) = ranks p (.inr l) from e)))

theorem wire_bound (g : Projected x z i j) (hj : 0 < j)
    (u : Rail reg) : wire reg (pos g.val x) g.val u < Fintype.card (Rail reg) := by
  rw [rail_card]
  have := pos_bound g.val z
  have := g.property.1
  rcases u with a|⟨(_|_),h⟩
  · have := pos_bound g.val a
    simp only [wire,expand]
    split_ifs <;> omega
  · simp only [wire,ranks,Bool.false_eq_true,ite_false]; omega
  have hh := h
  simp at hh
  simp only [wire,ranks,ite_true]; omega

theorem wire_strict (g : Projected x z i j) (hi : 0 < i) (_hj : 0 < j) :
    StrictMono (wire reg (pos g.val x) g.val) := by
  rintro (a|k) (b|l) lt
  · exact expand_strict _ _ _ (pos_lt g.val ((old_lt reg a b).mp lt))
  · have h := (old_tag reg a l).mp lt
    rcases l with ⟨(_|_),hl⟩
    · have le : pos g.val a ≤ pos g.val x := g.val.property.2.monotone (show a ≤ x from h)
      change expand i j _ _ < pos g.val x + i
      unfold expand
      split_ifs <;> omega
    have le := lower g a (lt_of_le_of_ne h a.property)
    change expand i j _ _ < pos g.val x + i + extra i + 1
    unfold expand
    split_ifs <;> omega
  · have h := (tag_old reg k b).mp lt
    rcases k with ⟨(_|_),hk⟩
    · have le := upper g b (lt_of_le_of_ne h b.property.symm)
      have hh := hk
      simp at hh
      change pos g.val x + i < expand i j _ _
      simp only [expand,extra,hh,ite_true]
      split_ifs <;> omega
    have le : pos g.val z ≤ pos g.val b := g.val.property.2.monotone (show z ≤ b from h)
    have := g.property.1
    have hh := hk
    simp at hh
    change pos g.val x + i + extra i + 1 < expand i j _ _
    unfold expand
    split_ifs <;> omega
  have kl : k.val < l.val := by
    change tag reg k < tag reg l at lt
    exact lt_of_le_not_ge lt.le lt.not_ge
  rcases k with ⟨(_|_),hk⟩ <;> rcases l with ⟨(_|_),hl⟩ <;> simp at kl
  all_goals try exact (show ¬ true < false by decide) kl |>.elim
  change pos g.val x + i < pos g.val x + i + extra i + 1
  omega

def send (hi : 0 < i) (hj : 0 < j) (g : Projected x z i j) : Word (Rail reg) :=
  ⟨fun u => ⟨_,wire_bound reg g hj u⟩,fun _ _ e =>
    wire_inj reg hi hj _ _ (congrArg Fin.val e),wire_strict reg g hi hj⟩

theorem send_old (hi : 0 < i) (hj : 0 < j) (g : Projected x z i j) (a : Without y) :
    pos (send reg hi hj g) (old reg a) = expand i j (pos g.val x) (pos g.val a) := rfl

theorem send_fits (hi : 0 < i) (hj : 0 < j) (g : Projected x z i j) :
    Fits (mark reg) (ranks (pos g.val x)) (send reg hi hj g) := by
  rintro ((_ | _) | k)
  · change expand i j (pos g.val x) (pos g.val x) = pos g.val x
    unfold expand
    split_ifs <;> omega
  · change expand i j (pos g.val x) (pos g.val z) = pos g.val x + i + j + extra i + extra j
    have := g.property.1
    unfold expand
    split_ifs <;> omega
  rfl


variable {u : Word (Rail reg)}

def readPos (p : ℕ) (u : Word (Rail reg)) (a : Without y) :=
  compress i j p (pos u (old reg a))

theorem read_back (h : Fits (mark reg) (ranks p) u) (a : Without y) :
    expand i j p (readPos reg p u a) = pos u (old reg a) := by
  apply expand_compress
  intro k e
  have eq : old reg a = tag reg k := pos_inj u (e.trans (h (.inr k)).symm)
  cases eq

theorem read_lt (h : Fits (mark reg) (ranks p) u) (a b : Without y) :
    readPos reg p u a < readPos reg p u b ↔ pos u (old reg a) < pos u (old reg b) := by
  rw [← (expand_strict i j p).lt_iff_lt,read_back reg h,read_back reg h]

theorem read_bound (h : Fits (mark reg) (ranks p) u) (a : Without y) :
    readPos reg p u a < Fintype.card (Without y) := by
  have zlt := pos_bound u (old reg z)
  have hz : pos u (old reg z) = p+i+j+extra i+extra j := h (.inl true)
  rw [rail_card] at zlt
  have lt := pos_bound u (old reg a)
  rw [rail_card] at lt
  rw [← (expand_strict i j p).lt_iff_lt,read_back reg h]
  unfold expand
  split_ifs <;> omega

def readWord (h : Fits (mark reg) (ranks p) u) : Word (Without y) := by
  refine ⟨fun a => ⟨_,read_bound reg h a⟩,?_,?_⟩
  · intro a b eq
    have same : readPos reg p u a = readPos reg p u b := congrArg Fin.val eq
    have e := congrArg (expand i j p) same
    rw [read_back reg h,read_back reg h] at e
    exact Sum.inl.inj (pos_inj u e)
  intro a b lt
  exact (read_lt reg h a b).mpr (pos_lt u ((old_lt reg _ _).mpr lt))

theorem read_x (hi : 0 < i) (h : Fits (mark reg) (ranks p) u) :
    pos (readWord reg h) x = p := by
  change compress i j p (pos u (old reg x)) = p
  rw [show pos u (old reg x) = p from h (.inl false),compress,ite_eq_left (by omega)]

theorem read_z (hj : 0 < j) (h : Fits (mark reg) (ranks p) u) :
    pos (readWord reg h) z = p+i+j := by
  apply (expand_strict i j p).injective
  change expand _ _ _ (readPos reg p u z) = _
  rw [read_back reg h,show pos u (old reg z) = p+i+j+extra i+extra j from h (.inl true)]
  unfold expand
  split_ifs <;> omega


theorem read_lower (hj : 0 < j) (h : Fits (mark reg) (ranks p) u)
    (a : Without y) (ha : a.val < y) : pos (readWord reg h) a ≤ p+i := by
  by_cases l : 1 < j
  · let k : Tag i j := ⟨true,by simpa using l⟩
    have lt := pos_lt u ((old_tag reg a k).mpr ha.le)
    rw [show pos u (tag reg k) = p+i+extra i+1 from h (.inr k),← read_back reg h] at lt
    change readPos reg p u a ≤ p+i
    unfold expand extra at lt
    split_ifs at lt <;> omega
  have lt := pos_lt (readWord reg h) (show a < z from (reg.right a.val).mpr ha.le)
  rw [read_z reg hj h] at lt
  omega

theorem read_upper (hi : 0 < i) (h : Fits (mark reg) (ranks p) u)
    (a : Without y) (ha : y < a.val) : p+i ≤ pos (readWord reg h) a := by
  by_cases l : 1 < i
  · let k : Tag i j := ⟨false,by simpa using l⟩
    have lt := pos_lt u ((tag_old reg k a).mpr ha.le)
    rw [show pos u (tag reg k) = p+i from h (.inr k),← read_back reg h] at lt
    change p+i ≤ readPos reg p u a
    unfold expand at lt
    split_ifs at lt <;> omega
  have lt := pos_lt (readWord reg h) (show x < a from (reg.left a.val).mpr ha.le)
  rw [read_x reg hi h] at lt
  omega

def recover (hi : 0 < i) (hj : 0 < j) (h : Fits (mark reg) (ranks p) u) :
    Projected x z i j := by
  refine ⟨readWord reg h,?_,?_⟩
  · rw [read_x reg hi h,read_z reg hj h]
  rw [read_x reg hi h]
  have size := pos_bound (readWord reg h) z
  rw [read_z reg hj h] at size
  by_cases all : ∀ a : Without y, a.val < y → pos (readWord reg h) a < p+i
  · exact .inl ⟨by omega,all,read_upper reg hi h⟩
  push Not at all
  obtain ⟨a,ha,le⟩ := all
  refine .inr ⟨by omega,fun b hb => Nat.lt_succ_of_le (read_lower reg hj h b hb),?_⟩
  intro b hb
  exact Nat.succ_le_of_lt (le.trans_lt (pos_lt _ (show a < b from ha.trans hb)))

theorem recover_send (hi : 0 < i) (hj : 0 < j) (g : Projected x z i j) :
    recover reg hi hj (send_fits reg hi hj g) = g := by
  apply Subtype.ext
  apply Subtype.ext
  funext a
  apply Fin.ext
  exact compress_expand i j (pos g.val x) (pos g.val a)

theorem send_recover (hi : 0 < i) (hj : 0 < j) (h : Fits (mark reg) (ranks p) u) :
    send reg hi hj (recover reg hi hj h) = u := by
  apply Subtype.ext
  funext a
  apply Fin.ext
  have e : pos (recover reg hi hj h).val x = p := read_x reg hi h
  cases a with
  | inl b =>
    change pos (send reg hi hj (recover reg hi hj h)) (old reg b) = pos u (old reg b)
    rw [send_old,e]
    exact read_back reg h b
  | inr k =>
    change ranks (pos (recover reg hi hj h).val x) (.inr k) = pos u (tag reg k)
    rw [e]
    exact (h (.inr k)).symm


variable {r : ℕ} {q : Marks i j → ℕ}

theorem fibre_pos (e : r = p+i+j+2) (a : ↥(fibre x z i j r)) :
    pos a.val.val x = p := by
  have := (mem_filter.mp a.property).2
  have := a.val.property.1
  omega

def encode (hi : 0 < i) (hj : 0 < j) (e : r = p+i+j+2) (eq : q = ranks p) :
    ↥(fibre x z i j r) ≃ Ranked (mark reg) q := by
  subst q
  refine ⟨fun a => ⟨send reg hi hj a.val,?_⟩,
    fun b => ⟨recover reg hi hj b.property,?_⟩,?_,?_⟩
  · have h := send_fits reg hi hj a.val
    rw [fibre_pos e a] at h
    exact h
  · exact mem_filter.mpr ⟨mem_univ _,congrArg (· + 2) (read_z reg hj b.property) |>.trans e.symm⟩
  · intro a
    apply Subtype.ext
    have ep := fibre_pos e a
    subst p
    exact recover_send reg hi hj a.val
  intro b
  exact Subtype.ext (send_recover reg hi hj b.property)

theorem encode_val (hi : 0 < i) (hj : 0 < j) (e : r = p+i+j+2) (eq : q = ranks p)
    (a : ↥(fibre x z i j r)) :
    (encode reg hi hj e eq a).val = send reg hi hj a.val := by subst q; rfl

end
end SharpPoset.Separator
