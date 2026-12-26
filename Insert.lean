module

public import SharpRatio
public import Mathlib.Data.Fintype.Option
public import Factor

@[expose] public section

/-! A single-letter deletion bijection. Slots are zero-based, so the
slot indexed by the old length appends the new letter. -/
namespace SharpPoset
open Finset
open scoped Classical
noncomputable section
variable {P : Type} [PartialOrder P] [Fintype P] {c : P}

abbrev Without (c : P) := {a : P // a ≠ c}

omit [PartialOrder P] in
theorem without_card (c : P) :
    Fintype.card (Without c) + 1 = Fintype.card P := by
  unfold Without
  rw [Fintype.card_subtype]
  have eq : univ.filter (fun a => a ≠ c) = univ.erase c := by ext; simp
  rw [eq,card_erase_of_mem (mem_univ _),card_univ]
  have := Fintype.card_pos_iff.mpr (show Nonempty P from ⟨c⟩)
  omega

def shrink (s n : ℕ) := if n < s then n else n-1
def bump (s n : ℕ) := if n < s then n else n+1

theorem bump_mono (s : ℕ) : StrictMono (bump s) := by
  intro a b h
  unfold bump
  split_ifs <;> omega

theorem shrink_bump (s n : ℕ) : shrink s (bump s n) = n := by
  unfold shrink bump
  split_ifs <;> omega

theorem bump_shrink (s n : ℕ) (ne : n ≠ s) : bump s (shrink s n) = n := by
  unfold shrink bump
  split_ifs <;> omega

theorem bump_ne (s n : ℕ) : bump s n ≠ s := by unfold bump; split <;> omega

theorem other_pos (f : Word P) (a : Without c) : pos f a ≠ pos f c :=
  fun h => a.property (pos_inj f h)

def eraseWord (c : P) (f : Word P) : Word (Without c) := by
  have bound (a : Without c) :
      shrink (pos f c) (pos f a) < Fintype.card (Without c) := by
    have := pos_bound f a
    have := pos_bound f c
    have := without_card c
    have := other_pos f a
    unfold shrink
    split <;> omega
  refine ⟨fun a => ⟨_,bound a⟩,?_,?_⟩
  · intro a b e
    have eq : shrink (pos f c) (pos f a) = shrink (pos f c) (pos f b) := congrArg Fin.val e
    have he := congrArg (bump (pos f c)) eq
    rw [bump_shrink _ _ (other_pos f a),bump_shrink _ _ (other_pos f b)] at he
    exact Subtype.ext (pos_inj f he)
  intro a b h
  change shrink (pos f c) (pos f a) < shrink (pos f c) (pos f b)
  have := pos_lt f (show a.val < b.val from h)
  have := other_pos f a
  have := other_pos f b
  unfold shrink
  split_ifs <;> omega

theorem erase_pos (f : Word P) (a : Without c) :
    pos (eraseWord c f) a = shrink (pos f c) (pos f a) := rfl

structure Legal (g : Word (Without c)) (s : ℕ) : Prop where
  bound : s ≤ Fintype.card (Without c)
  before : ∀ a : Without c, a.val < c → pos g a < s
  after : ∀ a : Without c, c < a.val → s ≤ pos g a

def newPos (g : Word (Without c)) (s : ℕ) (a : P) :=
  if ha : a = c then s else bump s (pos g ⟨a,ha⟩)

variable {g : Word (Without c)} {s : ℕ}

theorem new_self (g : Word (Without c)) (s : ℕ) : newPos g s c = s := by simp [newPos]

theorem new_other (g : Word (Without c)) (s : ℕ) (a : Without c) :
    newPos g s a = bump s (pos g a) := by simp [newPos,a.property]

def putWord (g : Word (Without c)) (s : ℕ) (ok : Legal g s) : Word P := by
  have bound (a : P) : newPos g s a < Fintype.card P := by
    have := without_card c
    have := ok.bound
    unfold newPos
    split
    · omega
    next ha =>
      have := pos_bound g ⟨a,ha⟩
      unfold bump
      split <;> omega
  refine ⟨fun a => ⟨_,bound a⟩,?_,?_⟩
  · intro a b e
    have eq : newPos g s a = newPos g s b := congrArg Fin.val e
    unfold newPos at eq
    split_ifs at eq
    · exact ‹a = c›.trans ‹b = c›.symm
    · exact (bump_ne _ _ eq.symm).elim
    · exact (bump_ne _ _ eq).elim
    · exact congrArg Subtype.val (pos_inj g ((bump_mono s).injective eq))
  intro a b lt
  change newPos g s a < newPos g s b
  by_cases ha : a = c
  · subst a
    rw [new_self,new_other g s ⟨b,lt.ne.symm⟩]
    have := ok.after ⟨b,lt.ne.symm⟩ lt
    unfold bump
    split <;> omega
  by_cases hb : b = c
  · subst b
    rw [new_self,new_other g s ⟨a,ha⟩]
    have := ok.before ⟨a,ha⟩ lt
    unfold bump
    split <;> omega
  rw [new_other g s ⟨a,ha⟩,new_other g s ⟨b,hb⟩]
  exact bump_mono s (pos_lt g lt)

theorem put_self (ok : Legal g s) : pos (putWord g s ok) c = s := new_self g s

theorem put_other (ok : Legal g s) (a : Without c) :
    pos (putWord g s ok) a = bump s (pos g a) := new_other g s a

theorem erase_legal (c : P) (f : Word P) : Legal (eraseWord c f) (pos f c) := by
  constructor
  · have := without_card c
    have := pos_bound f c
    omega
  · intro a ha
    rw [erase_pos,shrink,ite_eq_left (pos_lt f ha)]
    exact pos_lt f ha
  intro a ha
  rw [erase_pos,shrink]
  have := pos_lt f ha
  split <;> omega

theorem put_erase (c : P) (f : Word P) :
    putWord (eraseWord c f) (pos f c) (erase_legal c f) = f := by
  apply Subtype.ext
  funext a
  apply Fin.ext
  change pos (putWord _ _ _) a = pos f a
  by_cases ha : a = c
  · subst a; exact put_self _
  rw [put_other _ ⟨a,ha⟩,erase_pos,bump_shrink _ _ (other_pos f ⟨a,ha⟩)]

theorem erase_put (ok : Legal g s) : eraseWord c (putWord g s ok) = g := by
  apply Subtype.ext
  funext a
  apply Fin.ext
  change pos (eraseWord c (putWord g s ok)) a = pos g a
  rw [erase_pos,put_self,put_other,shrink_bump]

/-- In the enlarged order c has only the generating comparisons x<c<y. -/
structure Between (x y : Without c) : Prop where
  lower : ∀ a : Without c, a.val < c ↔ a ≤ x
  upper : ∀ a : Without c, c < a.val ↔ y ≤ a

theorem slot_legal {x y : Without c} (h : Between x y)
    (lo : pos g x < s) (hi : s ≤ pos g y) : Legal g s := by
  refine ⟨hi.trans (pos_bound g y).le,?_,?_⟩
  · intro a ha
    rcases ((h.lower a).mp ha).eq_or_lt with rfl | lt
    · exact lo
    exact (pos_lt g lt).trans lo
  intro a ha
  rcases ((h.upper a).mp ha).eq_or_lt with rfl | lt
  · exact hi
  exact hi.trans (pos_lt g lt).le

abbrev GapWords (x y z : P) (i j : ℕ) := {f : Word P // gaps x y z i j f}

variable {x y z : Without c} {i j : ℕ}

theorem erased_gaps (h : Between x y) (f : GapWords x.val y.val z.val (i+1) j) :
    gaps x y z i j (eraseWord c f.val) ∧
    pos (eraseWord c f.val) x = pos f.val x ∧
    pos f.val x < pos f.val c ∧ pos f.val c < pos f.val x + i + 1 := by
  have lo := pos_lt f.val ((h.lower x).mpr le_rfl)
  have hi := pos_lt f.val ((h.upper y).mpr le_rfl)
  have hg := f.property
  simp only [gaps,rank_pos] at hg
  simp only [gaps,rank_pos,erase_pos,shrink]
  split_ifs <;> omega

def slot (x : Without c) (g : Word (Without c)) (k : Fin i) := pos g x + 1 + k.val

theorem valid_slot (h : Between x y) (f : GapWords x y z i j) (k : Fin i) :
    Legal f.val (slot x f.val k) := by
  have hg := f.property
  simp only [gaps,rank_pos] at hg
  unfold slot
  apply slot_legal h <;> omega

def insertGap (h : Between x y) (f : GapWords x y z i j) (k : Fin i) :
    GapWords x.val y.val z.val (i+1) j := by
  refine ⟨putWord f.val _ (valid_slot h f k),?_⟩
  have hg := f.property
  simp only [gaps,rank_pos] at hg
  simp only [gaps,rank_pos,put_other,slot,bump]
  split_ifs <;> omega

def removeGap (h : Between x y) (f : GapWords x.val y.val z.val (i+1) j) :
    GapWords x y z i j × Fin i :=
  (⟨eraseWord c f.val,(erased_gaps h f).1⟩,
    ⟨pos f.val c - (pos f.val x + 1),by have := erased_gaps h f; omega⟩)

theorem insert_x (h : Between x y) (f : GapWords x y z i j) (k : Fin i) :
    pos (insertGap h f k).val x = pos f.val x := by
  change pos (putWord _ _ (valid_slot h f k)) x = _
  rw [put_other,slot,bump,ite_eq_left (by omega)]

theorem insert_c (h : Between x y) (f : GapWords x y z i j) (k : Fin i) :
    pos (insertGap h f k).val c = slot x f.val k := put_self (valid_slot h f k)

theorem remove_insert (h : Between x y) (f : GapWords x y z i j) (k : Fin i) :
    removeGap h (insertGap h f k) = (f,k) := by
  apply Prod.ext
  · exact Subtype.ext (erase_put (valid_slot h f k))
  apply Fin.ext
  change pos (insertGap h f k).val c - (pos (insertGap h f k).val x + 1) = k.val
  rw [insert_c,insert_x,slot,Nat.add_sub_cancel_left]

theorem insert_remove (h : Between x y) (f : GapWords x.val y.val z.val (i+1) j) :
    insertGap h (removeGap h f).1 (removeGap h f).2 = f := by
  have e : slot x (removeGap h f).1.val (removeGap h f).2 = pos f.val c := by
    change pos (eraseWord c f.val) x + 1 + (pos f.val c - (pos f.val x + 1)) = _
    have := erased_gaps h f
    omega
  apply Subtype.ext
  have eq (n : ℕ) (he : n = pos f.val c) (ok : Legal (eraseWord c f.val) n) :
      putWord (eraseWord c f.val) n ok = f.val := by
    subst n
    exact put_erase _ _
  exact eq _ e (valid_slot h (removeGap h f).1 (removeGap h f).2)

def insertEquiv (h : Between x y) (z : Without c) (i j : ℕ) :
    GapWords x y z i j × Fin i ≃ GapWords x.val y.val z.val (i+1) j :=
  ⟨fun pair => insertGap h pair.1 pair.2, removeGap h,
    fun pair => remove_insert h pair.1 pair.2,insert_remove h⟩

variable {K : Type} [Field K]

theorem table_gap (x y z : P) (w : ℤ → K) (i j : ℕ) :
    table x y z w i j = ∑ f : GapWords x y z i j, w ((rank f.val x : ℤ) - 1) := by
  unfold table weight
  rw [← sum_filter]
  exact sum_subtype _ (fun a => mem_filter.trans (and_iff_right (mem_univ a)))
    (fun a => w ((rank a x : ℤ) - 1))

theorem insertion_table (h : Between x y) (z : Without c) (w : ℤ → K) (i j : ℕ) :
    table x.val y.val z.val w (i+1) j = (i : K) * table x y z w i j := by
  rw [table_gap,table_gap]
  calc
    _ = ∑ a : GapWords x y z i j × Fin i, w ((rank a.1.val x : ℤ) - 1) := by
      symm
      apply Fintype.sum_equiv (insertEquiv h z i j)
      rintro ⟨f,k⟩
      change w ((rank f.val x : ℤ)-1) = w ((rank (insertGap h f k).val x : ℤ)-1)
      rw [rank_pos,rank_pos,insert_x]
    _ = _ := by
      rw [show (∑ a : GapWords x y z i j × Fin i, w ((rank a.1.val x : ℤ) - 1)) =
        ∑ f : GapWords x y z i j, ∑ _ : Fin i, w ((rank f.val x : ℤ) - 1) from
        Finset.sum_product ..]
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_sum]


/-- One fresh element between comparable marks. -/
def Extended {P : Type} [PartialOrder P] {x y : P} (_ : x < y) := Option P

namespace Extended
variable {a b : P} (h : a < b)

instance : Fintype (Extended h) := by unfold Extended; infer_instance

def old (v : P) : Extended h := some v
def fresh : Extended h := none

def rel (u v : Extended h) : Prop :=
  match (u : Option P), (v : Option P) with
  | none, none => True
  | none, some t => b ≤ t
  | some s, none => s ≤ a
  | some s, some t => s ≤ t

instance : PartialOrder (Extended h) where
  le := rel h
  le_refl u := by cases u <;> simp [rel]
  le_trans u v w := by
    cases u <;> cases v <;> cases w <;> simp only [rel] <;> intros
    all_goals first | trivial | solve_by_elim [le_trans, h.le]
  le_antisymm u v := by
    cases u <;> cases v <;> simp only [rel] <;> intro uv vu
    · rfl
    · exact (h.not_ge (uv.trans vu)).elim
    · exact (h.not_ge (vu.trans uv)).elim
    · exact congrArg some (le_antisymm uv vu)

def lift (v : P) : Without (fresh h) := ⟨old h v,by intro e; have he : some v = none := e; cases he⟩

omit [Fintype P] in
theorem all_old (v : Without (fresh h)) : ∃ u, lift h u = v := by
  obtain ⟨v,hv⟩ := v
  cases v with
  | none => exact (hv rfl).elim
  | some u => exact ⟨u,rfl⟩

omit [Fintype P] in
theorem between : Between (lift h a) (lift h b) := by
  constructor
  · intro v
    obtain ⟨u,rfl⟩ := all_old h v
    change (u ≤ a ∧ ¬ b ≤ u) ↔ u ≤ a
    exact ⟨And.left,fun hu => ⟨hu,fun hb => h.not_ge (hb.trans hu)⟩⟩
  intro v
  obtain ⟨u,rfl⟩ := all_old h v
  change (b ≤ u ∧ ¬ u ≤ a) ↔ b ≤ u
  exact ⟨And.left,fun hu => ⟨hu,fun ha => h.not_ge (hu.trans ha)⟩⟩

def oldEquiv : P ≃ Without (fresh h) :=
  Equiv.ofBijective (lift h) ⟨fun _ _ e => Option.some.inj (congrArg Subtype.val e),all_old h⟩
end Extended

variable {Q : Type} [PartialOrder Q] [Fintype Q]

def relabel (e : P ≃ Q) (mono : StrictMono e) (f : Word Q) : Word P := by
  have lt (u : P) : pos f (e u) < Fintype.card P := by
    rw [Fintype.card_congr e]
    exact pos_bound f _
  refine ⟨fun u => ⟨_,lt u⟩,?_,fun _ _ h => pos_lt f (mono h)⟩
  intro u v eq
  have he : pos f (e u) = pos f (e v) := congrArg (@Fin.val (Fintype.card P)) eq
  exact e.injective (pos_inj f he)

theorem relabel_pos (e : P ≃ Q) (mono : StrictMono e) (f : Word Q) (u : P) :
    pos (relabel e mono f) u = pos f (e u) := rfl

theorem relabel_inv (e : P ≃ Q) (mono : StrictMono e) (rev : StrictMono e.symm)
    (f : Word P) : relabel e mono (relabel e.symm rev f) = f := by
  apply Subtype.ext
  funext a
  apply Fin.ext
  change pos (relabel e mono (relabel e.symm rev f)) a = pos f a
  rw [relabel_pos,relabel_pos,Equiv.symm_apply_apply]

def relabelEquiv (e : P ≃ Q) (mono : StrictMono e) (rev : StrictMono e.symm) :
    Word Q ≃ Word P :=
  ⟨relabel e mono,relabel e.symm rev,relabel_inv e.symm rev mono,relabel_inv e mono rev⟩

theorem table_relabel (e : P ≃ Q) (ord : ∀ u v, e u < e v ↔ u < v)
    (a b d : P) (w : ℤ → K) (i j : ℕ) :
    table (e a) (e b) (e d) w i j = table a b d w i j := by
  have mono : StrictMono e := fun u v lt => (ord u v).mpr lt
  have rev : StrictMono e.symm := by
    intro u v lt
    apply (ord _ _).mp
    simpa using lt
  apply Fintype.sum_equiv (relabelEquiv e mono rev)
  intro f
  change weight _ _ _ _ _ _ f = weight a b d w i j (relabel e mono f)
  simp only [weight,gaps,rank_pos,relabel_pos]

theorem added_table {a b : P} (h : a < b) (d : P) (w : ℤ → K) (i j : ℕ) :
    table (Extended.old h a) (Extended.old h b) (Extended.old h d) w (i+1) j =
      (i : K) * table a b d w i j := by
  have eq := insertion_table (Extended.between h) (Extended.lift h d) w i j
  exact eq.trans (congrArg ((i : K) * ·)
    (table_relabel (Extended.oldEquiv h) (fun _ _ => by rw [lt_iff_le_not_ge,lt_iff_le_not_ge]; rfl) a b d w i j))


def cutMass (a b d : P) (w : ℤ → K) (i j : ℕ) (I : Finset P) :=
  ∑ f : Word P, if cut b f = I then weight a b d w i j f else 0

def insertionRatio (a b d : P) (w : ℤ → K) (i j : ℕ) (I : Finset P) :=
  (i : K) * cutMass a b d w i j I / cutMass a b d w (i+1) j I

theorem sum_cuts (a b d : P) (w : ℤ → K) (i j : ℕ) (L : Finset P → K) :
    ∑ f, weight a b d w i j f * L (cut b f) =
      ∑ I, cutMass a b d w i j I * L I := by
  simp only [cutMass,sum_mul]
  rw [sum_comm (f := fun I f =>
    (if cut b f = I then weight a b d w i j f else 0) * L I)]
  simp [ite_mul]

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem cutMass_pos {a b d : P} {m n : ℕ} (reg : Regular a b d m n)
    (w : ℤ → K) (hw : ∀ v, 0 < w v) (i j : ℕ)
    (hi : 1 ≤ i) (hm : i ≤ m+1) (hj : 1 ≤ j) (hn : j ≤ n+1)
    (I : Finset P) (ideal : CutIdeal b I) : 0 < cutMass a b d w i j I := by
  obtain ⟨f,hf,hg⟩ := realize_cut reg i j hi hm hj hn I ideal
  refine sum_pos' ?_ ⟨f,mem_univ _,by simp [hf,weight,hg,hw]⟩
  intro g _
  unfold weight
  split_ifs <;> first | exact le_rfl | exact (hw _).le

theorem restore_ratio {a b d : P} {m n : ℕ} (reg : Regular a b d m n)
    (w : ℤ → K) (hw : ∀ v, 0 < w v) (i j : ℕ)
    (hm : i ≤ m) (hj : 1 ≤ j) (hn : j ≤ n+1) :
    table a b d w (i+1) j * (∑ f, law a b d w (i+1) j f *
      insertionRatio a b d w i j (cut b f)) = (i : K) * table a b d w i j := by
  have pos := weight_positive reg w hw (i+1) j (by omega) (by omega) hj hn
  have total := sum_cuts a b d w i j (fun _ => 1)
  simp only [mul_one] at total
  rw [mul_sum]
  simp only [law, ← mul_assoc, mul_div_cancel₀ _ pos.ne']
  rw [sum_cuts,show table a b d w i j = _ from total,mul_sum]
  refine sum_congr rfl fun I _ => ?_
  by_cases ideal : CutIdeal b I
  · exact mul_div_cancel₀ _ (cutMass_pos reg w hw _ _ (by omega) (by omega) hj hn I ideal).ne'
  have zero (r : ℕ) : cutMass a b d w r j I = 0 := by
    apply sum_eq_zero
    intro f _
    exact ite_eq_right (fun e : cut b f = I => ideal (e ▸ cut_ideal b f))
  rw [zero,zero,zero_mul,mul_zero]

theorem first_of_ratio_order {a b d : P} {k t : ℕ} (reg : Regular a b d (k+1) t)
    (w : ℤ → K) (hw : ∀ v, 0 < w v) (hk : 0 < k) (ht : 0 < t)
    (edge : Diagonal.Edge (law a b d w (k+1) (t+1)) (law a b d w (k+2) t) (move b))
    (cmp : ∀ I J, CutIdeal b I → CutIdeal b J → Allowed I J →
      insertionRatio a b d w k (t+1) I ≤ insertionRatio a b d w (k+1) t J) :
    First (table a b d w) k t := by
  have pos := weight_positive reg w hw (k+1) (t+1) (by omega) (by omega) (by omega) le_rfl
  let π : SharpRatio.Coupling (law a b d w (k+1) (t+1)) (law a b d w (k+2) t) :=
    ⟨edge.mass,edge.nn,by simp only [edge.row,normalized _ _ _ _ _ _ pos],edge.row,edge.col⟩
  refine SharpRatio.sharp_first π
    (fun f => insertionRatio a b d w k (t+1) (cut b f))
    (fun g => insertionRatio a b d w (k+1) t (cut b g))
    (fun f g h => cmp _ _ (cut_ideal b f) (cut_ideal b g) (edge.legal f g h))
    _ (table_nonneg _ _ _ _ (fun v => (hw v).le)) k t hk
    (restore_ratio reg w hw k (t+1) (by omega) (by omega) le_rfl) ?_
  simpa only [Nat.cast_add,Nat.cast_one] using
    restore_ratio reg w hw (k+1) t le_rfl ht (by omega)


def rankRatio (K : Type) [Field K] (a : P) (i : ℕ) : K :=
  (i : K) * u a i / u a (i+1)

theorem ratio_factor {a b d : P} {m n : ℕ} (reg : Regular a b d m n)
    (w : ℤ → K) (hw : ∀ v, 0 < w v) (i j : ℕ)
    (hm : i ≤ m) (hj : 1 ≤ j) (hn : j ≤ n+1)
    (I : Finset P) (ideal : CutIdeal b I) :
    insertionRatio a b d w i j I =
      rankRatio K (⟨a,(side_marks reg I ideal).1⟩ : ↥(preds b ∪ I)) i *
      (w (((preds b ∪ I).card : ℤ) - i) / w (((preds b ∪ I).card : ℤ) - i - 1)) := by
  let l : ↥(preds b ∪ I) := ⟨a,(side_marks reg I ideal).1⟩
  let r : ↥(rest b (preds b ∪ I)) := ⟨d,(side_marks reg I ideal).2⟩
  have eq (k : ℕ) : cutMass a b d w k j I =
      (u l k : K) * (Fintype.card (RightSlice r j) : K) * w (((preds b ∪ I).card : ℤ) - k) := by
    have h := cut_weight ideal l r k j w
    rw [left_u] at h
    exact h
  have pos := cutMass_pos reg w hw (i+1) j (by omega) (by omega) hj hn I ideal
  rw [eq] at pos
  have nz : (Fintype.card (RightSlice r j) : K) ≠ 0 := by
    intro h
    simp [h] at pos
  unfold insertionRatio rankRatio
  rw [eq,eq,Nat.cast_add,Nat.cast_one,← sub_sub,div_mul_div_comm]
  rw [show (i : K) * ((u l i : K) * Fintype.card (RightSlice r j) *
        w (((preds b ∪ I).card : ℤ) - i)) =
      ((i : K) * u l i * w (((preds b ∪ I).card : ℤ) - i)) *
        Fintype.card (RightSlice r j) by ring,
      mul_right_comm (u l (i+1) : K),mul_div_mul_right _ _ nz]


def LogConcave (w : ℤ → K) := ∀ a, w (a-1) * w (a+1) ≤ w a ^ 2

theorem first_of_rank_order {a b d : P} {k t : ℕ} (reg : Regular a b d (k+1) t)
    (w : ℤ → K) (hw : ∀ v, 0 < w v) (lc : LogConcave w) (hk : 0 < k) (ht : 0 < t)
    (edge : Diagonal.Edge (law a b d w (k+1) (t+1)) (law a b d w (k+2) t) (move b))
    (cmp : ∀ I J (hi : CutIdeal b I) (hj : CutIdeal b J), Allowed I J →
      rankRatio K (⟨a,(side_marks reg I hi).1⟩ : ↥(preds b ∪ I)) k ≤
      rankRatio K (⟨a,(side_marks reg J hj).1⟩ : ↥(preds b ∪ J)) (k+1)) :
    First (table a b d w) k t := by
  apply first_of_ratio_order reg w hw hk ht edge
  intro I J hi hj allowed
  rw [ratio_factor reg w hw k (t+1) (by omega) (by omega) le_rfl I hi,
    ratio_factor reg w hw (k+1) t le_rfl ht (by omega) J hj]
  apply mul_le_mul (cmp I J hi hj allowed) _ (div_nonneg (hw _).le (hw _).le)
    (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  have sz (A : Finset P) (h : CutIdeal b A) : (preds b ∪ A).card = (preds b).card + A.card :=
    card_union_of_disjoint (disjoint_left.mpr (fun _ h₁ h₂ => (h.1 _ h₂).1 (mem_filter.mp h₁).2.le))
  have diff := card_sdiff_add_card_eq_card allowed.1
  have bound := allowed.2
  let v : ℤ := ((preds b ∪ I).card : ℤ) - k
  have alt : ((preds b ∪ J).card : ℤ) - (↑(k+1 : ℕ) : ℤ) = v ∨
      ((preds b ∪ J).card : ℤ) - (↑(k+1 : ℕ) : ℤ) = v-1 := by
    unfold v
    rw [sz I hi,sz J hj]
    omega
  rcases alt with eq | eq
  · rw [eq]
  rw [eq,div_le_div_iff₀ (hw _) (hw _)]
  have h := lc (v-1)
  rw [sub_add_cancel,pow_two,mul_comm] at h
  exact h

end
end SharpPoset
