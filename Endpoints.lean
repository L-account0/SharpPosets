module

public import Single
public import Shuffle

@[expose] public section

/-! Endpoint events in a uniformly chosen block word. -/
namespace SharpPoset.Single
open Finset
open scoped Classical
noncomputable section
variable {P : Type} [PartialOrder P] [Fintype P] {v : P} {b : Bool}

def edgeSlot (v : P) (b : Bool) := if b then 0 else Fintype.card (Without v)

def Allowed (v : P) (b : Bool) := if b then ∀ a, ¬ a < v else MaximalLetter v

theorem at_edge (f : Word P) :
    (∀ a, if b then pos f v ≤ pos f a else pos f a ≤ pos f v) ↔
    pos f v = edgeSlot v b := by
  have sz := without_card v
  have hv := pos_bound f v
  cases b <;> simp only [edgeSlot,Bool.false_eq_true,ite_false,ite_true]
  · obtain ⟨a,ha⟩ := at_pos f (Fintype.card (Without v)) (by omega)
    exact ⟨fun h => by have := h a; omega,fun h c => by have := pos_bound f c; omega⟩
  · obtain ⟨a,ha⟩ := at_pos f 0 (by omega)
    exact ⟨fun h => by have := h a; omega,fun h c => by omega⟩

theorem allowed_of (f : Extreme v b) : Allowed v b := by
  cases b
  · exact fun a lt => (pos_lt f.val lt).not_ge (f.property a)
  · exact fun a lt => (pos_lt f.val lt).not_ge (f.property a)

theorem legal_edge (h : Allowed v b) (g : Word (Without v)) : Legal g (edgeSlot v b) := by
  cases b
  · exact last_legal h g
  · exact ⟨Nat.zero_le _,fun a lt => (h a lt).elim,fun _ _ => Nat.zero_le _⟩

def dropEdge (h : Allowed v b) : Extreme v b ≃ Word (Without v) where
  toFun f := eraseWord v f.val
  invFun g := ⟨putWord _ _ (legal_edge h g),(at_edge _).mpr (put_self _)⟩
  left_inv f := by
    apply Subtype.ext
    have same : ∀ (i j : ℕ) (hi : Legal (eraseWord v f.val) i)
        (hj : Legal (eraseWord v f.val) j), i = j →
        putWord _ _ hi = putWord _ _ hj := by intros i j hi hj e; subst j; rfl
    exact (same _ _ (legal_edge h _) (erase_legal v f.val)
      ((at_edge _).mp f.property).symm).trans (put_erase _ _)
  right_inv g := erase_put (legal_edge h g)

variable {A : Finset P} {a : P}

def eraseEquiv (ha : a ∈ A) : ↥(A.erase a) ≃ Without (⟨a,ha⟩ : ↥A) where
  toFun c := ⟨⟨c.val,mem_of_mem_erase c.property⟩,
    fun e => (mem_erase.mp c.property).1 (congrArg Subtype.val e)⟩
  invFun c := ⟨c.val.val,mem_erase.mpr ⟨fun e => c.property (Subtype.ext e),c.val.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

def count (A : Finset P) := Fintype.card (Word ↥A)

attribute [-instance] Subtype.instDecidableEq in
omit [Fintype P] in
theorem edge_count (ha : a ∈ A) (h : Allowed (⟨a,ha⟩ : ↥A) b) :
    Fintype.card (Extreme (⟨a,ha⟩ : ↥A) b) = count (A.erase a) :=
  Fintype.card_congr ((dropEdge h).trans
    (relabelEquiv (eraseEquiv ha) (fun _ _ lt => lt) (fun _ _ lt => lt)))

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [Fintype P] in
theorem count_pos (A : Finset P) : (0 : K) < count A := by
  exact_mod_cast word_pos ↥A

omit [Fintype P] [LinearOrder K] [IsStrictOrderedRing K] in
theorem ratio (ha : a ∈ A) (h : Allowed (⟨a,ha⟩ : ↥A) b) :
    endpoint K (⟨a,ha⟩ : ↥A) b = (count (A.erase a) : K) / count A := by
  unfold endpoint
  rw [edge_count ha h]
  rfl

omit [Fintype P] in
theorem endpoint_pos (ha : a ∈ A) :
    0 < endpoint K (⟨a,ha⟩ : ↥A) b ↔ Allowed (⟨a,ha⟩ : ↥A) b := by
  constructor
  · intro pos
    by_contra hn
    have : IsEmpty (Extreme (⟨a,ha⟩ : ↥A) b) := ⟨fun f => hn (allowed_of f)⟩
    simp [endpoint,Fintype.card_eq_zero] at pos
  · intro h
    rw [ratio ha h]
    exact div_pos (count_pos _) (count_pos _)

variable {x c : P} {U : Finset P} {n : ℕ}

omit [Fintype P] in
theorem tail_hit (h : LegalSwap x U A a c) : c ∈ tail x U A :=
  (tail_mem _).mpr ⟨h.active,h.first.2.1,h.first.1⟩

def proposal (K : Type) [Field K] (h : LegalSwap x U A a c) :=
  endpoint K (⟨a,h.last.1⟩ : ↥A) false *
  endpoint K (⟨c,tail_hit h⟩ : ↥(tail x U A)) true

omit [Fintype P] [LinearOrder K] [IsStrictOrderedRing K] in
theorem proposal_ratio (h : LegalSwap x U A a c) :
    proposal K h = (count (A.erase a) : K) / count A *
      ((count ((tail x U A).erase c) : K) / count (tail x U A)) := by
  have l : Allowed (⟨a,h.last.1⟩ : ↥A) false := fun u => h.last.2 _ u.property
  have r : Allowed (⟨c,tail_hit h⟩ : ↥(tail x U A)) true := by
    intro u lt
    have m := (tail_mem _).mp u.property
    exact (h.first.2.2 u.val lt).elim m.2.2 m.2.1
  unfold proposal
  rw [ratio _ l,ratio _ r]

omit [Fintype P] in
theorem proposal_pos (h : LegalSwap x U A a c) : 0 < proposal K h := by
  rw [proposal_ratio]
  exact mul_pos (div_pos (count_pos _) (count_pos _)) (div_pos (count_pos _) (count_pos _))

omit [Fintype P] in
theorem proposal_balance (s : State x U n) (h : LegalSwap x U s.val a c) :
    (count s.val : K) * count (tail x U s.val) * proposal K h =
    (count (replace s.val a c) : K) * count (tail x U (replace s.val a c)) *
      proposal K (reverse s h) := by
  rw [proposal_ratio,proposal_ratio]
  exact exchange_balance (fun S => (count S : K)) (fun S => (count_pos S).ne') h

/-- Partition words by their unique endpoint. -/
theorem partition (P : Type) [PartialOrder P] [Fintype P] [Nonempty P] (b : Bool) :
    (∑ a : P, Fintype.card (Extreme a b)) = Fintype.card (Word P) := by
  let : Fintype (Σ a : P, Extreme a b) := ⟨univ.sigma (fun _ => univ),by simp⟩
  rw [show (∑ a : P, Fintype.card (Extreme a b)) = Fintype.card (Σ a : P, Extreme a b) by
    exact (Finset.card_sigma (univ : Finset P) (fun a => (univ : Finset (Extreme a b)))).symm]
  apply Fintype.card_congr
  refine Equiv.ofBijective (fun p : Σ a : P, Extreme a b => p.2.val) ⟨?_,?_⟩
  · rintro ⟨a,⟨f,h⟩⟩ ⟨c,⟨g,k⟩⟩ (eq : f = g)
    subst g
    have e : a = c := by
      apply pos_inj f
      cases b
      · exact le_antisymm (k a) (h c)
      · exact le_antisymm (h c) (k a)
    subst c
    rfl
  · intro f
    obtain ⟨v⟩ := ‹Nonempty P›
    have sz := without_card v
    obtain ⟨a,ha⟩ := at_pos f (edgeSlot v b) (by unfold edgeSlot; split <;> omega)
    refine ⟨⟨a,f,(at_edge _).mpr ?_⟩,rfl⟩
    have sa := without_card a
    rw [ha]
    unfold edgeSlot
    split <;> omega

theorem endpoint_sum [Nonempty P] (b : Bool) : ∑ a : P, endpoint K a b = 1 := by
  unfold endpoint
  simp only [div_eq_mul_inv,← Finset.sum_mul,← Nat.cast_sum,partition]
  rw [← div_eq_mul_inv]
  exact div_self (by exact_mod_cast (word_pos P).ne')

end
end SharpPoset.Single
