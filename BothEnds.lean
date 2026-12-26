module

public import BelowChain
public import ShuffleLimit

@[expose] public section

/-! Section 6. Exact two-sided shuffle multiplicity, with a deletion
map that preserves the old comparisons and the distances between marks. -/
namespace SharpPoset.Shuffles
open Finset OrderDual SharpCrossProducts.ShuffleLimit
open scoped Classical
noncomputable section
variable {P Q K : Type} [PartialOrder P] [Fintype P] [PartialOrder Q] [Fintype Q]
  [Field K] {x y z : P} {H : ℕ} {e : P → Q}

theorem forced (P : Type) [PartialOrder P] [Fintype P] (N : ℕ) :
    ∃ (Q : Type) (_ : PartialOrder Q) (_ : Fintype Q) (e : P → Q) (E : Word P ≃ Word Q),
      Function.Injective e ∧ StrictMono e ∧ Fintype.card Q = Fintype.card P + N ∧
      ∀ f a, pos (E f) (e a) = pos f a + N := by
  induction N with
  | zero => exact ⟨P,inferInstance,inferInstance,id,Equiv.refl _,Function.injective_id,
      fun _ _ h => h,rfl,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨Q,po,ft,e,E,inj,mono,card,rk⟩ := ih
    refine ⟨Cone (none : Option Q),inferInstance,inferInstance,Cone.old none ∘ e,E.trans Cone.bottom,
      (Cone.old_inj _).comp inj,fun _ _ h => (Cone.old_lt none _ _).mpr (mono h),?_,?_⟩
    · change Fintype.card (Option Q) = _
      rw [Fintype.card_option,card,Nat.add_assoc]
    intro f a
    exact (Cone.bottom_pos (E f) (e a)).trans (congrArg (· + 1) (rk f a))

def depth (H : ℕ) := H + H^2
def suffix (f : Word P) (a : P) := Fintype.card P - 1 - pos f a

structure Side (K : Type) [Field K] (x : P) (H : ℕ) (e : P → Q) where
  erase : Word Q → Word P
  inj : Function.Injective e
  mono : StrictMono e
  card : Fintype.card Q = Fintype.card P + depth H
  order : ∀ g a b, pos g (e a) < pos g (e b) ↔ pos (erase g) a < pos (erase g) b
  shift : ∀ g a, x ≤ a → pos g (e a) = pos (erase g) a + depth H
  sum : ∀ F : Word P → K, ∑ g, F (erase g) = ∑ f, (lifts H (pos f x) : K) * F f

theorem side_exists (K : Type) [Field K] (x : P) (H : ℕ) :
    ∃ (Q : Type) (_ : PartialOrder Q) (_ : Fintype Q) (e : P → Q), Nonempty (Side K x H e) := by
  obtain ⟨R,po,ft,d,E,inj,mono,card,rk⟩ := forced P H
  obtain ⟨Q,po',ft',u,⟨L⟩⟩ := chain K (d x) (H^2)
  have rev (g : Word R) (a : P) : pos g (d a) = pos (E.symm g) a + H := by
    simpa using rk (E.symm g) a
  refine ⟨Q,po',ft',u ∘ d,⟨⟨E.symm ∘ L.erase,L.inj.comp inj,L.mono.comp mono,?_,?_,?_,?_⟩⟩⟩
  · rw [L.card,card,depth,Nat.add_assoc]
  · intro g a b
    simp only [Function.comp_apply,L.order,rev,Nat.add_lt_add_iff_right]
  · intro g a ha
    simp only [Function.comp_apply,L.shift g _ (mono.monotone ha),rev,depth,Nat.add_assoc]
  intro F
  simp only [Function.comp_apply]
  rw [L.sum (fun g => F (E.symm g)),← E.sum_comp]
  apply sum_congr rfl
  intro f _
  rw [rk,Equiv.symm_apply_apply,mult,lifts,show H^2+(pos f x+H) = H+H^2+pos f x by omega]

structure Both (K : Type) [Field K] (x z : P) (H : ℕ) (e : P → Q) where
  erase : Word Q → Word P
  inj : Function.Injective e
  mono : StrictMono e
  order : ∀ g a b, pos g (e a) < pos g (e b) ↔ pos (erase g) a < pos (erase g) b
  shift : ∀ g a, x ≤ a → a ≤ z → pos g (e a) = pos (erase g) a + depth H
  sum : ∀ F : Word P → K, ∑ g, F (erase g) =
    ∑ f, ((lifts H (pos f x) : K) * lifts H (suffix f z)) * F f

private theorem flip_eq {a b c d n : ℕ}
    (p : a+n+b+1 = d+n) (q : c+a+1 = d) : b = c := by omega

theorem both_exists (K : Type) [Field K] (xz : x ≤ z) (H : ℕ) :
    ∃ (Q : Type) (_ : PartialOrder Q) (_ : Fintype Q) (e : P → Q), Nonempty (Both K x z H e) := by
  obtain ⟨R,po,ft,d,⟨L⟩⟩ := side_exists K x H
  obtain ⟨Q,po',ft',u,⟨U⟩⟩ := side_exists K (toDual (d z)) H
  let D (g : Word Q) : Word R := reverseWord (U.erase g)
  let e (a : P) := toDual (u (toDual (d a)))
  refine ⟨Qᵒᵈ,inferInstance,inferInstance,e,⟨⟨fun g => L.erase (D (reverseWord g)),
    fun _ _ h => L.inj (toDual.injective (U.inj (toDual.injective h))),?_,?_,?_,?_⟩⟩⟩
  · intro a b h
    exact U.mono (show toDual (d b) < toDual (d a) from L.mono h)
  · intro g a b
    rw [← L.order]
    exact (Fin.rev_lt_rev.symm.trans (U.order (reverseWord g) _ _)).trans Fin.rev_lt_rev.symm
  · intro g a xa az
    rw [← L.shift _ _ xa]
    have s := U.shift (reverseWord g) (toDual (d a)) (L.mono.monotone az)
    have p := Padding.rev_pos g (e a)
    have q := Padding.rev_pos (U.erase (reverseWord g)) (toDual (d a))
    change pos (reverseWord g) (u (toDual (d a))) + pos g (e a) + 1 = Fintype.card Q at p
    change pos (D (reverseWord g)) (d a) + _ + 1 = Fintype.card R at q
    have c : Fintype.card Q = Fintype.card R + depth H := U.card
    have pp := (congrArg (fun n => n + pos g (e a) + 1) s.symm).trans (p.trans c)
    exact flip_eq pp q
  intro F
  rw [← (reversal (P := Q)).sum_comp]
  change (∑ g : Word Q, F (L.erase (reverseWord (U.erase (reverseWord (reverseWord g)))))) = _
  simp only [reverse_twice]
  rw [U.sum (fun f => F (L.erase (reverseWord f))),← (reversal (P := R)).sum_comp]
  change (∑ f : Word R, (lifts H (pos (reverseWord f) (toDual (d z))) : K) * F (L.erase (reverseWord (reverseWord f)))) = _
  simp only [reverse_twice]
  have sz (g : Word R) : pos (reverseWord g) (toDual (d z)) = suffix (L.erase g) z := by
    have h := Padding.rev_pos g (d z)
    rw [L.shift _ _ xz,L.card] at h
    unfold suffix
    omega
  simp only [sz]
  rw [L.sum (fun f => (lifts H (suffix f z) : K) * F f)]
  simp only [mul_assoc]

end
end SharpPoset.Shuffles
