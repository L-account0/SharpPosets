module

public import Cone

@[expose] public section

/-! Section 6. One extra letter at either end. The first N+1 insertion
positions preserve all old gaps, and the other positions are indexed
independently of N. -/
namespace SharpPoset.Padding
open Finset OrderDual
open scoped Classical
noncomputable section
variable {P Q K : Type} [PartialOrder P] [Fintype P] [PartialOrder Q] [Fintype Q]
  [Field K] {x y z : P} {i j : ℕ}

def dist (lo : Bool) (f : Word P) (a : P) :=
  if lo then pos f a else Fintype.card P - 1 - pos f a

def shift (lo : Bool) (N : ℕ) := if lo then N+1 else 0

def offset (lo : Bool) (N : ℕ) := if lo then N else 0

def perturb (lo : Bool) (f : Word P) (k : ℕ) (a : P) :=
  if lo then bump (k+1) (pos f a)
  else if dist false f a < k+1 then pos f a + 1 else pos f a

structure Layout (lo : Bool) (y : P) (N : ℕ) (e : P → Q) where
  inj : Function.Injective e
  card : Fintype.card Q = Fintype.card P + N + 1
  put : ∀ f : Word P, Fin (N+1 + dist lo f y) → Word Q
  pos_eq : ∀ f n a, pos (put f n) (e a) =
    if n.val < N+1 then pos f a + shift lo N
    else perturb lo f (n.val - (N+1)) a + offset lo N
  sum_eq : ∀ F : Word Q → K, ∑ g, F g = ∑ f : Word P, ∑ n, F (put f n)

theorem lower (K : Type) [Field K] (reg : Regular x y z i j) (N : ℕ) :
    ∃ (Q : Type) (_ : PartialOrder Q) (_ : Fintype Q) (e : P → Q),
      Regular (e x) (e y) (e z) (i+1) j ∧ Nonempty (Layout (K := K) true y N e) := by
  obtain ⟨Q,po,ft,d,E,inj,card,h,rk⟩ := Cone.padding reg N
  let u := some (d y)
  have size (f : Word P) : Cone.bound u (E f) + 1 = N+1 + dist true f y := by
    change pos (E f) (d y) + 1 = N+1 + pos f y
    rw [rk]; omega
  let put (f : Word P) (n : Fin (N+1 + dist true f y)) :=
    Cone.insertAt u (E f) (Fin.cast (size f).symm n)
  refine ⟨Cone u,inferInstance,inferInstance,Cone.old u ∘ d,Cone.extra h,
    ⟨⟨(Cone.old_inj _).comp inj,?_,put,?_,?_⟩⟩⟩
  · change Fintype.card (Option Q) = _
    rw [Fintype.card_option,card]
  · intro f n a
    simp only [put,Function.comp_apply,Cone.at_old,Fin.val_cast,rk,shift,offset,perturb,
      ite_true,bump]
    split_ifs <;> omega
  intro F
  rw [Cone.sum_slots]
  symm
  apply Fintype.sum_equiv E
  intro f
  exact Fintype.sum_equiv (finCongr (size f).symm) _ _ (fun _ => rfl)

theorem rev_pos (f : Word P) (a : P) :
    pos (reverseWord f) (toDual a) + pos f a + 1 = Fintype.card P := by
  have := rank_reverse f a
  simp only [rank_pos] at this
  omega

private theorem flip_formula {v a b n N c d : ℕ} (old : b+a+1 = c) (card : d = c+N+1)
    (eq : v + (if n < N+1 then b + (N+1) else bump (n-(N+1)+1) b + N) + 1 = d) :
    v = if n < N+1 then a + 0 else (if c-1-a < n-(N+1)+1 then a+1 else a) + 0 := by
  unfold bump at eq
  split_ifs at eq ⊢ <;> omega

theorem upper (K : Type) [Field K] (reg : Regular x y z i j) (N : ℕ) :
    ∃ (Q : Type) (_ : PartialOrder Q) (_ : Fintype Q) (e : P → Q),
      Regular (e x) (e y) (e z) i (j+1) ∧ Nonempty (Layout (K := K) false y N e) := by
  obtain ⟨Q,po,ft,d,h,⟨L⟩⟩ := lower K (dual_regular reg) N
  let e := fun a : P => toDual (d (toDual a))
  have size (f : Word P) : dist false f y = dist true (reverseWord f) (toDual y) := by
    have := rev_pos f y
    simp only [dist,ite_true,Bool.false_eq_true,ite_false]
    omega
  let put (f : Word P) (n : Fin (N+1 + dist false f y)) :=
    reverseWord (L.put (reverseWord f) (Fin.cast (congrArg (N+1 + ·) (size f)) n))
  have card : Fintype.card Q = Fintype.card P + N + 1 := L.card
  refine ⟨Qᵒᵈ,inferInstance,inferInstance,e,dual_regular h,
    ⟨⟨fun _ _ eq => toDual.injective (L.inj (toDual.injective eq)),card,put,?_,?_⟩⟩⟩
  · intro f n a
    have eq := rev_pos (L.put (reverseWord f)
      (Fin.cast (congrArg (N+1 + ·) (size f)) n)) (d (toDual a))
    rw [L.pos_eq] at eq
    have old := rev_pos f a
    exact flip_formula (n := n.val) old card eq
  intro F
  rw [← Equiv.sum_comp (reversal (P := Q)) F]
  change (∑ a, F (reverseWord a)) = _
  rw [L.sum_eq (fun a => F (reverseWord a))]
  symm
  apply Fintype.sum_equiv (reversal (P := P))
  intro f
  exact Fintype.sum_equiv (finCongr (congrArg (N+1 + ·) (size f))) _ _ (fun _ => rfl)

end
end SharpPoset.Padding
