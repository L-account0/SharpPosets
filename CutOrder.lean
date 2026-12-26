module

public import Neighbour

@[expose] public section

/-! Section 5. Adjoin a maximal letter above the principal ideal of
the mark and transport Lemma 4 to the induced orders at adjacent cuts. -/
namespace SharpPoset
open Finset
open scoped Classical
noncomputable section
variable {P K : Type} [PartialOrder P] [Fintype P]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def Capped {P : Type} (_ : P) := Option P

namespace Capped
variable (a : P)

instance : Fintype (Capped a) := by unfold Capped; infer_instance

def old (v : P) : Capped a := some v
def fresh : Capped a := none

def rel (u v : Capped a) : Prop :=
  match (u : Option P), (v : Option P) with
  | none, none => True
  | none, some _ => False
  | some s, none => s ≤ a
  | some s, some t => s ≤ t

instance : PartialOrder (Capped a) where
  le := rel a
  le_refl u := by cases u <;> simp [rel]
  le_trans u v w := by
    cases u <;> cases v <;> cases w <;> simp only [rel] <;> intros
    all_goals first | trivial | contradiction | solve_by_elim [le_trans]
  le_antisymm u v := by
    cases u <;> cases v <;> simp only [rel] <;> intro uv vu
    · rfl
    · contradiction
    · contradiction
    · exact congrArg some (le_antisymm uv vu)

def lift (v : P) : Without (fresh a) := ⟨old a v,by intro e; have he : some v = none := e; cases he⟩

omit [PartialOrder P] [Fintype P] in
theorem all_old (v : Without (fresh a)) : ∃ u, lift a u = v := by
  obtain ⟨v,hv⟩ := v
  cases v with
  | none => exact (hv rfl).elim
  | some u => exact ⟨u,rfl⟩

def oldEquiv : P ≃ Without (fresh a) :=
  Equiv.ofBijective (lift a) ⟨fun _ _ e => Option.some.inj (congrArg Subtype.val e),all_old a⟩

omit [Fintype P] in
theorem top : MaximalLetter (fresh a) := by
  intro v
  cases v with
  | none => exact lt_irrefl _
  | some u => exact fun l => l.le

omit [Fintype P] in
theorem above : Above (lift a a) := by
  refine ⟨top a,?_⟩
  intro v
  obtain ⟨u,rfl⟩ := all_old a v
  change (u ≤ a ∧ ¬ False) ↔ u ≤ a
  simp

omit [Fintype P] in
theorem preserve {d : P} (hd : MaximalLetter d) (ne : a ≠ d) : MaximalLetter (old a d) := by
  intro v
  cases v with
  | none => exact fun l => hd a (lt_of_le_of_ne l.le ne.symm)
  | some u =>
    intro l
    change d ≤ u ∧ ¬ u ≤ d at l
    exact hd u (lt_iff_le_not_ge.mpr l)

def deleted (d : P) : Without d ≃ Without (lift a d) :=
  Equiv.subtypeEquiv (oldEquiv a) (fun v => by
    change v ≠ d ↔ oldEquiv a v ≠ oldEquiv a d
    rw [(oldEquiv a).injective.ne_iff])

theorem old_u (v : P) (r : ℕ) : u (lift a v) r = u v r :=
  u_relabel (oldEquiv a) (fun _ _ => by rw [lt_iff_le_not_ge,lt_iff_le_not_ge]; rfl) v r

attribute [-instance] Subtype.instDecidableEq in
theorem deleted_u {d : P} (v : Without d) (r : ℕ) : u (deleted a d v) r = u v r :=
  u_relabel (deleted a d) (fun _ _ => by rw [lt_iff_le_not_ge,lt_iff_le_not_ge]; rfl) v r
end Capped

theorem rank_same (a : P) (r : ℕ) (hr : 0 < u a (r+1)) (hs : 0 < u a (r+2)) :
    rankRatio K a r ≤ rankRatio K a (r+1) := by
  have h := Single.same_order (K := K) (Capped.above a) (r := r)
    (by rwa [Capped.old_u]) (by rwa [Capped.old_u])
  simpa only [rankRatio,Capped.old_u] using h

attribute [-instance] Subtype.instDecidableEq in
theorem rank_extra {d : P} (hd : MaximalLetter d) (a : Without d) (r : ℕ)
    (hr : 0 < u a (r+1)) (hs : 0 < u a.val (r+2)) :
    rankRatio K a r ≤ rankRatio K a.val (r+1) := by
  have h := Single.extra_order (K := K) (Capped.lift a.val d).property
    (Capped.preserve a.val hd a.property) (Capped.top a.val)
    (Capped.deleted a.val d a) (Capped.above a.val) r
    (by rwa [Capped.deleted_u]) (show 0 < u (Capped.lift a.val a.val) (r+2) by rwa [Capped.old_u])
  change rankRatio K (Capped.deleted a.val d a) r ≤ rankRatio K (Capped.lift a.val a.val) (r+1) at h
  simpa only [rankRatio,Capped.old_u,Capped.deleted_u] using h

attribute [-instance] Subtype.instDecidableEq in
omit [Fintype P] in
theorem rank_erase {B : Finset P} {a d : P} (hd : d ∈ B)
    (top : MaximalLetter (⟨d,hd⟩ : ↥B)) (ha : a ∈ B.erase d) (hb : a ∈ B) (r : ℕ)
    (hr : 0 < u (⟨a,ha⟩ : ↥(B.erase d)) (r+1)) (hs : 0 < u (⟨a,hb⟩ : ↥B) (r+2)) :
    rankRatio K (⟨a,ha⟩ : ↥(B.erase d)) r ≤ rankRatio K (⟨a,hb⟩ : ↥B) (r+1) := by
  let e := Single.eraseEquiv hd
  let v : ↥(B.erase d) := ⟨a,ha⟩
  have eq (i : ℕ) : u (e v) i = u v i := u_relabel e (fun _ _ => Iff.rfl) v i
  have h := rank_extra (K := K) top (e v) r (by rw [eq]; exact hr) hs
  unfold rankRatio at *
  rw [eq,eq] at h
  exact h

omit [Fintype P] in
theorem rank_nested {A B : Finset P} {a : P} (low : Lower A) (sub : A ⊆ B)
    (small : (B \ A).card ≤ 1) (ha : a ∈ A) (hb : a ∈ B) (r : ℕ)
    (hr : 0 < u (⟨a,ha⟩ : ↥A) (r+1)) (hs : 0 < u (⟨a,hb⟩ : ↥B) (r+2)) :
    rankRatio K (⟨a,ha⟩ : ↥A) r ≤ rankRatio K (⟨a,hb⟩ : ↥B) (r+1) := by
  by_cases eq : A = B
  · subst B
    exact rank_same _ r hr hs
  obtain ⟨d,hd,dn⟩ := exists_of_ssubset (show A ⊂ B from
    ⟨sub,fun rev => eq (Subset.antisymm sub rev)⟩)
  have unique (c : P) (hc : c ∈ B) (ne : c ≠ d) : c ∈ A := by
    by_contra hn
    exact ne (card_le_one.mp small c (mem_sdiff.mpr ⟨hc,hn⟩) d (mem_sdiff.mpr ⟨hd,dn⟩))
  have top : MaximalLetter (⟨d,hd⟩ : ↥B) := by
    intro c lt
    have l : d < c.val := lt
    exact dn (low _ (unique c.val c.property l.ne.symm) d l.le)
  have del : A = B.erase d := by
    ext c
    rw [mem_erase]
    exact ⟨fun hc => ⟨fun e => dn (e ▸ hc),sub hc⟩,fun h => unique c h.2 h.1⟩
  subst A
  exact rank_erase hd top ha hb r hr hs

theorem left_support {a b d : P} {k t : ℕ} (reg : Regular a b d (k+1) t)
    (I : Finset P) (hi : CutIdeal b I) (r : ℕ) (hr : 1 ≤ r) (le : r ≤ k+2) :
    0 < u (⟨a,(side_marks reg I hi).1⟩ : ↥(preds b ∪ I)) r := by
  obtain ⟨eq,pos⟩ := factor_positive reg I hi (side_marks reg I hi).1
    (side_marks reg I hi).2 r 1 hr le le_rfl (by omega)
  rw [eq] at pos
  exact Nat.pos_of_mul_pos_right pos

theorem cut_rank_order {a b d : P} {k t : ℕ} (reg : Regular a b d (k+1) t)
    (I J : Finset P) (hi : CutIdeal b I) (hj : CutIdeal b J) (allowed : Allowed I J) :
    rankRatio K (⟨a,(side_marks reg I hi).1⟩ : ↥(preds b ∪ I)) k ≤
      rankRatio K (⟨a,(side_marks reg J hj).1⟩ : ↥(preds b ∪ J)) (k+1) := by
  refine rank_nested (middle_boundary b I hi).lower (union_subset_union (Subset.refl _) allowed.1)
    ?_ _ _ k (left_support reg I hi _ (by omega) (by omega))
    (left_support reg J hj _ (by omega) le_rfl)
  apply le_trans _ allowed.2
  apply card_le_card
  intro v hv
  simp only [mem_sdiff,mem_union] at hv ⊢
  tauto

theorem first_of_edge {a b d : P} {k t : ℕ} (reg : Regular a b d (k+1) t)
    (w : ℤ → K) (hw : ∀ v, 0 < w v) (lc : LogConcave w) (hk : 0 < k) (ht : 0 < t)
    (edge : Diagonal.Edge (law a b d w (k+1) (t+1)) (law a b d w (k+2) t) (move b)) :
    First (table a b d w) k t :=
  first_of_rank_order reg w hw lc hk ht edge (cut_rank_order reg)


theorem regular_first {a b d : P} {k t : ℕ} (reg : Regular a b d (k+1) t)
    (w : ℤ → K) (hw : ∀ v, 0 < w v) (lc : LogConcave w) (hk : 0 < k) (ht : 0 < t)
    (adj : Adjacent a b d w) : First (table a b d w) k t := by
  have p := weight_positive reg w hw (k+1) (t+1) (by omega) (by omega) (by omega) le_rfl
  have q := weight_positive reg w hw (k+2) t (by omega) le_rfl ht (by omega)
  obtain ⟨e⟩ := adj (k+1) t (by omega) ht p q
  exact first_of_edge reg w hw lc hk ht e

open OrderDual

theorem dual_regular {a b d : P} {k t : ℕ} (reg : Regular a b d k t) :
    Regular (toDual d) (toDual b) (toDual a) t k := by
  have l : (belowRoom (toDual d) (toDual b)).card = (aboveRoom b d).card := by
    apply card_equiv (OrderDual.toDual : P ≃ Pᵒᵈ).symm
    intro v
    unfold belowRoom aboveRoom
    rw [mem_filter,mem_filter]
    simp only [mem_univ,true_and,Free]
    exact and_congr Iff.rfl and_comm
  have r : (aboveRoom (toDual b) (toDual a)).card = (belowRoom a b).card := by
    apply card_equiv (OrderDual.toDual : P ≃ Pᵒᵈ).symm
    intro v
    unfold belowRoom aboveRoom
    rw [mem_filter,mem_filter]
    simp only [mem_univ,true_and,Free]
    exact and_congr Iff.rfl and_comm
  exact ⟨fun v => reg.right (ofDual v),fun v => reg.left (ofDual v),
    reg.roomR.trans_eq l.symm,reg.roomL.trans_eq r.symm⟩

theorem regular_second {a b d : P} {k t : ℕ} (reg : Regular a b d k (t+1))
    (w : ℤ → K) (hw : ∀ v, 0 < w v) (lc : LogConcave w) (hk : 0 < k) (ht : 0 < t)
    (adj : Adjacent (toDual d) (toDual b) (toDual a) w) :
    Second (suffixTable a b d w) k t :=
  (second_iff_dual_first a b d w k t).mpr (regular_first (dual_regular reg) w hw lc ht hk adj)

end
end SharpPoset
