module

public import OrderReduction

@[expose] public section

/-! Section 6. Adjoin a minimal letter under a principal filter, or
under the whole order. The available slots form an initial interval. -/
namespace SharpPoset
open Finset
open scoped Classical
noncomputable section
variable {P : Type} [PartialOrder P] [Fintype P]

def Cone {P : Type} (_ : Option P) := Option P

namespace Cone
variable (u : Option P)
instance : Fintype (Cone u) := by unfold Cone; infer_instance

def old (a : P) : Cone u := some a
def tip : Cone u := none

def above (a : P) := ∀ v, u = some v → v ≤ a

def rel (a b : Cone u) :=
  match (a : Option P), (b : Option P) with
  | none, none => True
  | none, some b => above u b
  | some _, none => False
  | some a, some b => a ≤ b

instance : PartialOrder (Cone u) where
  le := rel u
  le_refl a := by cases a <;> simp [rel]
  le_trans a b c := by
    cases a <;> cases b <;> cases c <;> simp only [rel] <;> intro h k
    all_goals first | trivial | contradiction | exact le_trans h k | exact fun v e => (h v e).trans k
  le_antisymm a b := by
    cases a <;> cases b <;> simp only [rel] <;> intro h k
    all_goals first | contradiction | rfl | exact congrArg some (le_antisymm h k)

omit [Fintype P] [PartialOrder P] in
theorem old_inj : Function.Injective (old u) := fun _ _ h => Option.some.inj h

omit [Fintype P] in
theorem tip_lt (a : P) : tip u < old u a ↔ above u a :=
  ⟨fun h => h.le,fun h => lt_of_le_of_ne h (by intro e; cases e)⟩

omit [Fintype P] in
theorem old_lt (a b : P) : old u a < old u b ↔ a < b := by
  rw [lt_iff_le_not_ge,lt_iff_le_not_ge]
  rfl

def lift (a : P) : Without (tip u) := ⟨old u a,by intro e; cases e⟩

omit [PartialOrder P] [Fintype P] in
theorem all_old (v : Without (tip u)) : ∃ a, lift u a = v := by
  obtain ⟨v,hv⟩ := v
  cases v with
  | none => exact (hv rfl).elim
  | some a => exact ⟨a,rfl⟩

def equiv : P ≃ Without (tip u) :=
  Equiv.ofBijective (lift u) ⟨fun _ _ h => old_inj u (congrArg Subtype.val h),all_old u⟩

def words : Word (Without (tip u)) ≃ Word P :=
  relabelEquiv (equiv u) (fun a b h => (old_lt u a b).mpr h) (by
    intro a b h
    obtain ⟨x,rfl⟩ := all_old u a
    obtain ⟨y,rfl⟩ := all_old u b
    change (equiv u).symm (equiv u x) < (equiv u).symm (equiv u y)
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact (old_lt u x y).mp h)

def bound (f : Word P) := match u with
  | none => 0
  | some a => pos f a

theorem legal (g : Word (Without (tip u))) (n : ℕ) :
    Legal g n ↔ n ≤ bound u (words u g) := by
  constructor
  · intro ok
    cases u with
    | some a => exact ok.after (lift _ a) ((tip_lt _ a).mpr (fun v e => by
        have := Option.some.inj e; subst v; exact le_rfl))
    | none =>
      by_cases hz : n = 0
      · exact hz.le
      obtain ⟨a,ha⟩ := at_pos g 0 (lt_of_lt_of_le (Nat.pos_of_ne_zero hz) ok.bound)
      obtain ⟨v,rfl⟩ := all_old _ a
      exact (ok.after _ ((tip_lt _ v).mpr (fun _ h => by cases h))).trans_eq ha
  intro le
  constructor
  · rw [← Fintype.card_congr (equiv u)]
    apply le.trans
    cases u with
    | none => exact Nat.zero_le _
    | some a => exact (pos_bound _ a).le
  · intro a ha
    obtain ⟨b,rfl⟩ := all_old u a
    exact (show False from ha.le).elim
  intro a ha
  obtain ⟨b,rfl⟩ := all_old u a
  apply le.trans
  cases u with
  | none => exact Nat.zero_le _
  | some v =>
    have l : v ≤ b := (tip_lt _ b).mp ha v rfl
    exact g.property.2.monotone (show lift (some v) v ≤ lift (some v) b from l)

abbrev Slots (u : Option P) := Σ f : Word P, Fin (bound u f + 1)

def insertAt (f : Word P) (n : Fin (bound u f + 1)) : Word (Cone u) :=
  putWord ((words u).symm f) n.val ((legal _ _ _).mpr (by
    rw [Equiv.apply_symm_apply]; exact Nat.le_of_lt_succ n.isLt))

theorem at_tip (f : Word P) (n : Fin (bound u f + 1)) :
    pos (insertAt u f n) (tip u) = n.val := put_self _

theorem at_old (f : Word P) (n : Fin (bound u f + 1)) (a : P) :
    pos (insertAt u f n) (old u a) = bump n.val (pos f a) := by
  have e := congrArg (fun g => pos g a) ((words u).apply_symm_apply f)
  exact (put_other _ (lift u a)).trans (congrArg (bump n.val) e)


theorem erase_insertAt (f : Word P) (n : Fin (bound u f + 1)) :
    words u (eraseWord (tip u) (insertAt u f n)) = f := by
  unfold insertAt
  rw [erase_put,Equiv.apply_symm_apply]

def slotsEquiv : Slots u ≃ Word (Cone u) := by
  apply Equiv.ofBijective (fun s : Slots u => insertAt u s.1 s.2)
  constructor
  · rintro ⟨f,n⟩ ⟨g,m⟩ (e : insertAt u f n = insertAt u g m)
    have eq := congrArg (fun v => words u (eraseWord (tip u) v)) e
    simp only [erase_insertAt] at eq
    subst g
    have k := congrArg (fun v => pos v (tip u)) e
    simp only [at_tip] at k
    rw [show n = m from Fin.ext k]
  intro f
  let g := eraseWord (tip u) f
  let n : Fin (bound u (words u g) + 1) :=
    ⟨pos f (tip u),Nat.lt_succ_of_le ((legal u g _).mp (erase_legal _ f))⟩
  refine ⟨⟨words u g,n⟩,?_⟩
  apply Subtype.ext
  funext a
  apply Fin.ext
  cases a with
  | none => exact at_tip u (words u g) n
  | some a =>
    change pos (insertAt u (words u g) n) (old u a) = pos f (old u a)
    rw [at_old]
    exact bump_shrink _ _ (other_pos f (lift u a))

variable {K : Type} [Field K]

theorem sum_slots (F : Word (Cone u) → K) :
    ∑ a, F a = ∑ f : Word P, ∑ n : Fin (bound u f + 1), F (insertAt u f n) := by
  rw [← Fintype.sum_sigma (fun s : Slots u => F (insertAt u s.1 s.2))]
  exact (Fintype.sum_equiv (slotsEquiv u) _ _ (fun _ => rfl)).symm

def bottom : Word P ≃ Word (Cone (none : Option P)) :=
  (show Word P ≃ Slots (none : Option P) from
    ⟨fun f => ⟨f,⟨0,by simp [bound]⟩⟩,fun p => p.1,fun _ => rfl,by
      rintro ⟨f,n⟩
      have e : n = ⟨0,by simp [bound]⟩ := by
        apply Fin.ext
        have h := n.isLt
        simp only [bound] at h
        exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
      subst n
      rfl⟩).trans (slotsEquiv none)

theorem bottom_pos (f : Word P) (a : P) :
    pos (bottom f) (old none a) = pos f a + 1 := by
  change pos (insertAt none f ⟨0,by simp [bound]⟩) (old none a) = _
  rw [at_old]
  simp [bump]


variable {x y z : P} {i j : ℕ}

omit [Fintype P] in
theorem free_iff (x a : P) : Free (old u x) (old u a) ↔ Free x a := Iff.rfl

theorem lower_image (x y : P) :
    (belowRoom x y).image (old u) ⊆ belowRoom (old u x) (old u y) := by
  intro c hc
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hc
  obtain ⟨l,f⟩ := (mem_filter.mp ha).2
  exact mem_filter.mpr ⟨mem_univ _,(old_lt u _ _).mpr l,(free_iff u _ _).mpr f⟩

theorem regular (reg : Regular x y z i j) (below : above u y) :
    Regular (old u x) (old u y) (old u z) i j := by
  constructor
  · intro a
    cases a with
    | none => exact iff_of_false (fun h => h.le) (fun h => h)
    | some a => exact (old_lt u x a).trans (reg.left a)
  · intro a
    cases a with
    | none =>
      have yz := (reg.right y).mpr le_rfl
      exact iff_of_true ((tip_lt u z).mpr (fun v e => (below v e).trans yz.le)) below
    | some a => exact (old_lt u a z).trans (reg.right a)
  · have h := card_le_card (lower_image u x y)
    rw [card_image_of_injective _ (old_inj u)] at h
    exact reg.roomL.trans h
  have sub : (aboveRoom y z).image (old u) ⊆ aboveRoom (old u y) (old u z) := by
    intro c hc
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hc
    obtain ⟨l,f⟩ := (mem_filter.mp ha).2
    exact mem_filter.mpr ⟨mem_univ _,(old_lt u _ _).mpr l,(free_iff u _ _).mpr f⟩
  have h := card_le_card sub
  rw [card_image_of_injective _ (old_inj u)] at h
  exact reg.roomR.trans h

theorem extra (reg : Regular x y z i j) :
    Regular (old (some y) x) (old (some y) y) (old (some y) z) (i+1) j := by
  have under : above (some y) y := by simp [above]
  have valid := regular _ reg under
  refine ⟨valid.left,valid.right,?_,valid.roomR⟩
  have t : tip (some y) ∈ belowRoom (old (some y) x) (old (some y) y) := by
    refine mem_filter.mpr ⟨mem_univ _,(tip_lt _ _).mpr under,?_,?_⟩
    · intro h
      exact ((reg.left y).mpr le_rfl).not_ge ((show above (some y) x from h) y rfl)
    exact fun h => h
  have fresh : tip (some y) ∉ (belowRoom x y).image (old (some y)) := by
    intro h
    obtain ⟨a,_,e⟩ := mem_image.mp h
    cases e
  have le := card_le_card (insert_subset t (lower_image (some y) x y))
  rw [card_insert_of_notMem fresh,card_image_of_injective _ (old_inj _)] at le
  exact (Nat.succ_le_succ reg.roomL).trans le

theorem padding (reg : Regular x y z i j) (N : ℕ) :
    ∃ (Q : Type) (_ : PartialOrder Q) (_ : Fintype Q) (e : P → Q) (E : Word P ≃ Word Q),
      Function.Injective e ∧ Fintype.card Q = Fintype.card P + N ∧ Regular (e x) (e y) (e z) i j ∧
      ∀ f a, pos (E f) (e a) = pos f a + N := by
  induction N with
  | zero => exact ⟨P,inferInstance,inferInstance,id,Equiv.refl _,Function.injective_id,rfl,reg,
      fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨Q,po,ft,e,E,inj,card,h,rk⟩ := ih
    refine ⟨Cone (none : Option Q),inferInstance,inferInstance,old none ∘ e,E.trans bottom,
      (old_inj _).comp inj,?_,regular none h (by simp [above]),?_⟩
    · change Fintype.card (Option Q) = _
      rw [Fintype.card_option,card,Nat.add_assoc]
    intro f a
    exact (bottom_pos (E f) (e a)).trans (congrArg (· + 1) (rk f a))

end Cone
end
end SharpPoset
