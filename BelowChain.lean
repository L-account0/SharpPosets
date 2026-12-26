module

public import Room
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-! Section 6. Shuffling an auxiliary chain below the first mark.
The deletion map remembers the entire old word. -/
namespace SharpPoset.Shuffles
open Finset
open scoped Classical
noncomputable section
variable {P Q K : Type} [PartialOrder P] [Fintype P] [PartialOrder Q] [Fintype Q]
  [Field K] {x : P} {n : ℕ} {e : P → Q}

def mult (n a : ℕ) := (n+a).choose n

theorem hockey (K : Type) [Field K] (n a : ℕ) :
    (∑ k : Fin (a+1), (mult n k.val : K)) = (mult (n+1) a : K) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => (mult n k : K))]
  induction a with
  | zero => simp [mult]
  | succ a ih =>
    rw [sum_range_succ,ih]
    unfold mult
    rw [show n+1+(a+1) = (n+(a+1)).succ by omega,Nat.choose_succ_succ,
      show n+1+a = n+(a+1) by omega,Nat.cast_add,add_comm]

structure Below (K : Type) [Field K] (x : P) (n : ℕ) (e : P → Q) where
  erase : Word Q → Word P
  inj : Function.Injective e
  mono : StrictMono e
  card : Fintype.card Q = Fintype.card P + n
  order : ∀ g a b, pos g (e a) < pos g (e b) ↔ pos (erase g) a < pos (erase g) b
  shift : ∀ g a, x ≤ a → pos g (e a) = pos (erase g) a + n
  sum : ∀ F : Word P → K, ∑ g, F (erase g) = ∑ f, (mult n (pos f x) : K) * F f

def drop (x : P) (g : Word (Cone (some x))) :=
  ((Cone.slotsEquiv (some x)).symm g).1

theorem drop_put (x : P) (f : Word P) (k : Fin (Cone.bound (some x) f + 1)) :
    drop x (Cone.insertAt (some x) f k) = f :=
  congrArg Sigma.fst ((Cone.slotsEquiv (some x)).symm_apply_apply ⟨f,k⟩)

theorem drop_order (x : P) (g : Word (Cone (some x))) (a b : P) :
    pos g (Cone.old (some x) a) < pos g (Cone.old (some x) b) ↔
      pos (drop x g) a < pos (drop x g) b := by
  obtain ⟨⟨f,k⟩,rfl⟩ := (Cone.slotsEquiv (some x)).surjective g
  change pos (Cone.insertAt (some x) f k) _ < pos (Cone.insertAt (some x) f k) _ ↔
    pos (drop x (Cone.insertAt (some x) f k)) a < pos (drop x (Cone.insertAt (some x) f k)) b
  rw [drop_put,Cone.at_old,Cone.at_old]
  unfold bump
  split_ifs <;> omega

theorem drop_shift (x : P) (g : Word (Cone (some x))) (a : P) (le : x ≤ a) :
    pos g (Cone.old (some x) a) = pos (drop x g) a + 1 := by
  obtain ⟨⟨f,k⟩,rfl⟩ := (Cone.slotsEquiv (some x)).surjective g
  change pos (Cone.insertAt (some x) f k) _ = pos (drop x (Cone.insertAt (some x) f k)) a + 1
  have l : k.val ≤ pos f x := Nat.le_of_lt_succ k.isLt
  have p : pos f x ≤ pos f a := f.property.2.monotone le
  rw [drop_put,Cone.at_old,bump,ite_eq_right (l.trans p).not_gt]

theorem chain (K : Type) [Field K] (x : P) (n : ℕ) :
    ∃ (Q : Type) (_ : PartialOrder Q) (_ : Fintype Q) (e : P → Q), Nonempty (Below K x n e) := by
  induction n generalizing P with
  | zero =>
    refine ⟨P,inferInstance,inferInstance,id,⟨⟨id,Function.injective_id,
      fun _ _ h => h,rfl,fun _ _ _ => Iff.rfl,fun _ _ _ => rfl,?_⟩⟩⟩
    intro F
    simp [mult]
  | succ n ih =>
    obtain ⟨R,po,ft,d,⟨L⟩⟩ := ih (Cone.tip (some x))
    refine ⟨R,po,ft,d ∘ Cone.old (some x),⟨⟨drop x ∘ L.erase,L.inj.comp (Cone.old_inj _),
      L.mono.comp (fun _ _ l => (Cone.old_lt _ _ _).mpr l),?_,?_,?_,?_⟩⟩⟩
    · rw [L.card]
      change Fintype.card (Option P) + n = _
      rw [Fintype.card_option]
      omega
    · intro g a b
      exact (L.order g _ _).trans (drop_order x (L.erase g) a b)
    · intro g a le
      have l : Cone.tip (some x) ≤ Cone.old (some x) a :=
        (Cone.tip_lt _ _).mpr (by simp [Cone.above,le]) |>.le
      simp only [Function.comp_apply,L.shift g _ l,drop_shift x _ a le]
      omega
    intro F
    simp only [Function.comp_apply]
    rw [L.sum (fun g => F (drop x g)),Cone.sum_slots]
    apply sum_congr rfl
    intro f _
    rw [← hockey K n (pos f x),sum_mul]
    apply sum_congr rfl
    intro k _
    rw [Cone.at_tip,drop_put]

end
end SharpPoset.Shuffles
