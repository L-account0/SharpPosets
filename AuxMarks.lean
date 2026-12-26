module

public import BothEnds
public import AffineCells

@[expose] public section

/-! Auxiliary marks in the second lift of Section 6. -/
namespace SharpPoset.Extended
open Finset
open scoped Classical
noncomputable section
variable {P : Type} [PartialOrder P] [Fintype P] {x y : P} (u : x < y)

omit [Fintype P] in
theorem old_inj : Function.Injective (old u) := fun _ _ h => Option.some.inj h

omit [Fintype P] in
theorem old_lt (a b : P) : old u a < old u b ↔ a < b := by
  rw [lt_iff_le_not_ge,lt_iff_le_not_ge]
  rfl

def words : Word (Without (fresh u)) ≃ Word P :=
  relabelEquiv (oldEquiv u) (fun a b h => (old_lt u a b).mpr h) (by
    intro a b h
    obtain ⟨x,rfl⟩ := all_old u a
    obtain ⟨y,rfl⟩ := all_old u b
    change (oldEquiv u).symm (oldEquiv u x) < (oldEquiv u).symm (oldEquiv u y)
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact (old_lt u x y).mp h)


abbrev Slots {x y : P} (_ : x < y) := Σ f : Word P, Fin (pos f y - pos f x)

theorem unlabel (f : Word P) (a : P) :
    pos ((words u).symm f) (lift u a) = pos f a :=
  congrArg (fun g => pos g a) ((words u).apply_symm_apply f)

def insertAt (f : Word P) (n : Fin (pos f y - pos f x)) : Word (Extended u) :=
  putWord ((words u).symm f) (pos f x + 1 + n.val)
    (slot_legal (between u) (by rw [unlabel]; omega) (by rw [unlabel]; omega))

theorem at_fresh (f : Word P) (n : Fin (pos f y - pos f x)) :
    pos (insertAt u f n) (fresh u) = (pos f x + 1 + n.val) := put_self _

theorem at_old (f : Word P) (n : Fin (pos f y - pos f x)) (a : P) :
    pos (insertAt u f n) (old u a) = bump (pos f x + 1 + n.val) (pos f a) := by
  have e := congrArg (fun g => pos g a) ((words u).apply_symm_apply f)
  exact (put_other _ (lift u a)).trans (congrArg (bump (pos f x + 1 + n.val)) e)


theorem erase_insertAt (f : Word P) (n : Fin (pos f y - pos f x)) :
    words u (eraseWord (fresh u) (insertAt u f n)) = f := by
  unfold insertAt
  rw [erase_put,Equiv.apply_symm_apply]

def slotsEquiv : Slots u ≃ Word (Extended u) := by
  apply Equiv.ofBijective (fun s : Slots u => insertAt u s.1 s.2)
  constructor
  · rintro ⟨f,n⟩ ⟨g,m⟩ (e : insertAt u f n = insertAt u g m)
    have eq := congrArg (fun v => words u (eraseWord (fresh u) v)) e
    simp only [erase_insertAt] at eq
    subst g
    have k := congrArg (fun v => pos v (fresh u)) e
    simp only [at_fresh] at k
    rw [show n = m from Fin.ext (by omega)]
  intro f
  let g := eraseWord (fresh u) f
  have ok := erase_legal (fresh u) f
  have lo : pos (words u g) x < pos f (fresh u) :=
    ok.before (lift u x) (((between u).lower _).mpr le_rfl)
  have hi : pos f (fresh u) ≤ pos (words u g) y :=
    ok.after (lift u y) (((between u).upper _).mpr le_rfl)
  let n : Fin (pos (words u g) y - pos (words u g) x) :=
    ⟨pos f (fresh u) - (pos (words u g) x + 1),by omega⟩
  have slot : pos (words u g) x + 1 + n.val = pos f (fresh u) := by dsimp [n]; omega
  refine ⟨⟨words u g,n⟩,?_⟩
  apply Subtype.ext
  funext a
  apply Fin.ext
  cases a with
  | none => exact (at_fresh u (words u g) n).trans slot
  | some a =>
    change pos (insertAt u (words u g) n) (old u a) = pos f (old u a)
    rw [at_old,slot]
    exact bump_shrink _ _ (other_pos f (lift u a))

variable {K : Type} [Field K]

theorem sum_slots (F : Word (Extended u) → K) :
    ∑ a, F a = ∑ f : Word P, ∑ n : Fin (pos f y - pos f x), F (insertAt u f n) := by
  rw [← Fintype.sum_sigma (fun s : Slots u => F (insertAt u s.1 s.2))]
  exact (Fintype.sum_equiv (slotsEquiv u) _ _ (fun _ => rfl)).symm


theorem earlier_map (f : Word P) (n : Fin (pos f y - pos f x)) (a : P) :
    restrictSet (old u) (earlier (insertAt u f n) (old u a)) = earlier f a := by
  ext b
  simp [restrictSet, earlier]
  change pos (insertAt u f n) (old u b) < pos (insertAt u f n) (old u a) ↔ pos f b < pos f a
  rw [at_old,at_old,(bump_mono _).lt_iff_lt]

end
end SharpPoset.Extended
