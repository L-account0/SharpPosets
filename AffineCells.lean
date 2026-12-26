module

public import Padding

@[expose] public section

/-! Section 6. Exact affine growth of every tested cell. -/
namespace SharpPoset
open Finset
open scoped Classical
noncomputable section
variable {P Q K : Type} [PartialOrder P] [Fintype P] [PartialOrder Q] [Fintype Q]
  [Field K] {x y z : P} {i j N : ℕ} {e : P → Q}

def restrictSet (e : P → Q) (S : Finset Q) := univ.filter fun a => e a ∈ S

omit [PartialOrder P] [PartialOrder Q] [Fintype Q] in
theorem Compatible.restrict {A B : Finset P → Prop} (h : Compatible A B)
    (inj : Function.Injective e) : Compatible (A ∘ restrictSet e) (B ∘ restrictSet e) := by
  intro U V pairs
  apply h
  constructor
  · exact fun a ha => mem_filter.mpr ⟨mem_univ _,pairs.1 (mem_filter.mp ha).2⟩
  apply le_trans _ pairs.2
  apply card_le_card_of_injOn e _ inj.injOn
  intro a ha
  obtain ⟨v,u⟩ := mem_sdiff.mp ha
  exact mem_sdiff.mpr ⟨(mem_filter.mp v).2,fun hu => u (mem_filter.mpr ⟨mem_univ _,hu⟩)⟩

def translate (w : ℤ → K) (n : ℕ) := fun t : ℤ => w (t-n)

theorem translate_lc [LinearOrder K] (w : ℤ → K) (n : ℕ) (lc : LogConcave w) :
    LogConcave (translate w n) := by
  intro t
  unfold translate
  rw [show t-1-n = t-n-1 by omega,show t+1-n = t-n+1 by omega]
  exact lc _

namespace Padding

def entry (x y z : P) (w : ℤ → K) (i j : ℕ) (A : Finset P → Prop) (v : P → ℕ) :=
  if A (univ.filter fun a => v a < v y) then
    if v y = v x + i ∧ v z = v y + j then w (v x) else 0
  else 0

omit [PartialOrder P] in
theorem entry_shift (x y z : P) (w : ℤ → K) (i j : ℕ) (A : Finset P → Prop)
    (v : P → ℕ) (f : Word Q) (n d : ℕ) (h : ∀ a, pos f (e a) = v a + n) :
    (if (A ∘ restrictSet e) (earlier f (e y)) then
      weight (e x) (e y) (e z) (translate w d) i j f else 0) =
    entry x y z (fun t => w (t+n-d)) i j A v := by
  have eq : restrictSet e (earlier f (e y)) = univ.filter fun a => v a < v y := by
    ext a
    simp only [restrictSet,earlier,mem_filter,mem_univ,true_and]
    change pos f (e a) < pos f (e y) ↔ _
    rw [h,h,Nat.add_lt_add_iff_right]
  simp only [Function.comp_apply,eq,weight,gaps,rank_pos,h,entry,translate]
  split_ifs <;> first | rfl | omega | congr 1; omega

theorem entry_old (x y z : P) (w : ℤ → K) (i j : ℕ) (A : Finset P → Prop) (f : Word P) :
    entry x y z w i j A (pos f) =
      if A (earlier f y) then weight x y z w i j f else 0 := by
  have eq : (univ.filter fun a => pos f a < pos f y) = earlier f y := rfl
  simp only [entry,eq,weight,gaps,rank_pos]
  split_ifs <;> first | rfl | omega | congr 1; omega

def residue (lo : Bool) (x y z : P) (w : ℤ → K) (i j : ℕ) (A : Finset P → Prop) :=
  ∑ f : Word P, ∑ k ∈ range (dist lo f y),
    entry x y z (fun t => w (t - if lo then 1 else 0)) i j A (perturb lo f k)

variable {lo : Bool}

theorem affine (L : Layout (K := K) lo y N e)
    (x z : P) (w : ℤ → K) (i j : ℕ) (A : Finset P → Prop) :
    cell (e x) (e y) (e z) (translate w (shift lo N)) i j (A ∘ restrictSet e) =
      ((N : K)+1) * cell x y z w i j A + residue lo x y z w i j A := by
  rw [cell,L.sum_eq,cell,residue,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro f _
  let F (n : ℕ) := if n < N+1 then entry x y z w i j A (pos f) else
    entry x y z (fun t => w (t - if lo then 1 else 0)) i j A (perturb lo f (n-(N+1)))
  trans ∑ n : Fin (N+1 + dist lo f y), F n.val
  · apply sum_congr rfl
    intro n _
    have h := L.pos_eq f n
    unfold F
    by_cases hn : n.val < N+1
    · simp only [ite_eq_left hn] at h ⊢
      simpa only [add_sub_cancel_right] using
        entry_shift x y z w i j A (pos f) (L.put f n) (shift lo N) (shift lo N) h
    simp only [ite_eq_right hn] at h ⊢
    have eq (t : ℤ) : t + offset lo N - shift lo N = t - if lo then 1 else 0 := by
      cases lo <;> simp [offset,shift]; omega
    simpa only [eq] using entry_shift x y z w i j A _ (L.put f n) (offset lo N) (shift lo N) h
  rw [Fin.sum_univ_eq_sum_range F, sum_range_add]
  congr 1
  · rw [← entry_old]
    calc
      _ = ∑ _ ∈ range (N+1), entry x y z w i j A (pos f) :=
        sum_congr rfl fun n hn => ite_eq_left (mem_range.mp hn)
      _ = _ := by simp
  apply sum_congr rfl
  intro k _
  simp [F]


theorem affine_table (L : Layout (K := K) lo y N e)
    (x z : P) (w : ℤ → K) (i j : ℕ) :
    table (e x) (e y) (e z) (translate w (shift lo N)) i j =
      ((N : K)+1) * table x y z w i j + residue lo x y z w i j (fun _ => True) := by
  simpa [cell,table] using affine L x z w i j (fun _ => True)

end Padding
end
end SharpPoset
