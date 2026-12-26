module

public import OneMark

@[expose] public section

/-! Encode a shuffle by its occupied positions. Standardization and its
inverse are defined by counting smaller positions in the finite set. -/
namespace SharpPoset
open Finset
open scoped Classical
noncomputable section
variable {P : Type} [PartialOrder P] [Fintype P] {N : ℕ}

def smaller (s : Finset (Fin N)) (a : Fin N) := s.filter fun b => b < a

theorem smaller_lt {s : Finset (Fin N)} {a b : Fin N} (ha : a ∈ s) (lt : a < b) :
    (smaller s a).card < (smaller s b).card := by
  apply card_lt_card
  refine ⟨fun v hv => mem_filter.mpr ⟨(mem_filter.mp hv).1,(mem_filter.mp hv).2.trans lt⟩,?_⟩
  exact fun h => lt_irrefl _ (mem_filter.mp (h (mem_filter.mpr ⟨ha,lt⟩))).2

def orderIndex (s : Finset (Fin N)) (n : ℕ) (sz : s.card = n) (a : ↥s) : Fin n :=
  ⟨(smaller s a).card,by
    rw [← sz]
    apply card_lt_card
    exact ⟨filter_subset _ _,fun h => lt_irrefl _ (mem_filter.mp (h a.property)).2⟩⟩

theorem order_mono (s : Finset (Fin N)) (n : ℕ) (sz : s.card = n) :
    StrictMono (orderIndex s n sz) := fun a _ h => smaller_lt a.property h

def numbering (s : Finset (Fin N)) (n : ℕ) (sz : s.card = n) : ↥s ≃ Fin n :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨(order_mono s n sz).injective,by rw [Fintype.card_coe,Fintype.card_fin,sz]⟩)

def spread (s : Finset (Fin N)) (sz : s.card = Fintype.card P)
    (f : Word P) (a : P) : Fin N := ((numbering s _ sz).symm (f.val a)).val

theorem spread_mem (s : Finset (Fin N)) (sz : s.card = Fintype.card P)
    (f : Word P) (a : P) : spread s sz f a ∈ s :=
  ((numbering s _ sz).symm (f.val a)).property

theorem spread_index (s : Finset (Fin N)) (sz : s.card = Fintype.card P)
    (f : Word P) (a : P) : (smaller s (spread s sz f a)).card = pos f a :=
  congrArg Fin.val ((numbering s _ sz).apply_symm_apply (f.val a))

theorem spread_inj (s : Finset (Fin N)) (sz : s.card = Fintype.card P)
    (f : Word P) : Function.Injective (spread s sz f) := by
  intro a b e
  apply pos_inj f
  rw [← spread_index s sz f a,← spread_index s sz f b,e]

theorem spread_mono (s : Finset (Fin N)) (sz : s.card = Fintype.card P)
    (f : Word P) : StrictMono (spread s sz f) := by
  intro a b lt
  by_contra! le
  rcases le.eq_or_lt with e | h
  · exact lt.ne.symm (spread_inj s sz f e)
  have bad := smaller_lt (spread_mem s sz f b) h
  rw [spread_index,spread_index] at bad
  exact (pos_lt f lt).asymm bad

theorem spread_image (s : Finset (Fin N)) (sz : s.card = Fintype.card P)
    (f : Word P) : univ.image (spread s sz f) = s := by
  apply eq_of_subset_of_card_le
  · intro a ha
    obtain ⟨b,_,rfl⟩ := mem_image.mp ha
    exact spread_mem s sz f b
  rw [card_image_of_injective _ (spread_inj s sz f),card_univ,sz]

def compress (s : Finset (Fin N)) (sz : s.card = Fintype.card P)
    (f : P → Fin N) (mem : ∀ a, f a ∈ s) (inj : Function.Injective f)
    (mono : StrictMono f) : Word P :=
  ⟨fun a => numbering s _ sz ⟨f a,mem a⟩,
    fun _ _ e => inj (congrArg Subtype.val ((numbering s _ sz).injective e)),
    fun _ _ h => order_mono s _ sz (mono h)⟩

theorem expand_compress (s : Finset (Fin N)) (sz : s.card = Fintype.card P)
    (f : P → Fin N) (mem : ∀ a, f a ∈ s) (inj : Function.Injective f)
    (mono : StrictMono f) : spread s sz (compress s sz f mem inj mono) = f := by
  funext a
  exact congrArg Subtype.val ((numbering s _ sz).symm_apply_apply ⟨f a,mem a⟩)

theorem spread_unique {s t : Finset (Fin N)} {hs : s.card = Fintype.card P}
    {ht : t.card = Fintype.card P} {f g : Word P}
    (h : spread s hs f = spread t ht g) : s = t ∧ f = g := by
  have eq := (spread_image s hs f).symm.trans
    ((congrArg (fun v => univ.image v) h).trans (spread_image t ht g))
  subst t
  refine ⟨rfl,Subtype.ext ?_⟩
  funext a
  apply Fin.ext
  change pos f a = pos g a
  rw [← spread_index s hs f,← spread_index s hs g,h]

/-- Keep a fixed maximal addition d in the first copy. The pair of
placements uses distinct labels across both copies. -/
abbrev Boards (d : P) (n : ℕ) :=
  {p : (P → Fin n) × (Without d → Fin n) //
    Function.Injective p.1 ∧ StrictMono p.1 ∧
    Function.Injective p.2 ∧ StrictMono p.2 ∧ ∀ a b, p.1 a ≠ p.2 b}

variable {d : P}

namespace Boards
omit [Fintype P]
def lo (p : Boards d N) (a : Without d) := min (p.val.1 a) (p.val.2 a)
def hi (p : Boards d N) (a : Without d) := max (p.val.1 a) (p.val.2 a)
def overlap (p : Boards d N) (a b : Without d) :=
  (a < b ∧ lo p b ≤ hi p a) ∨ (b < a ∧ lo p a ≤ hi p b)

def linked (p : Boards d N) (v a : Without d) :=
  ∀ U : Without d → Prop, U v → (∀ i j, U i → overlap p i j → U j) → U a

theorem linked_self (p : Boards d N) (v : Without d) : linked p v v := fun _ h _ => h

theorem along (p : Boards d N) {v a b : Without d} (h : linked p v a)
    (e : overlap p a b) : linked p v b :=
  fun U hv step => step a b (h U hv step) e

theorem orientation (p : Boards d N) (v : Without d) (start : p.val.2 v < p.val.1 v)
    (a : Without d) (h : linked p v a) : p.val.2 a < p.val.1 a := by
  apply h (fun b => p.val.2 b < p.val.1 b) start
  intro i j ei edge
  have ne := p.property.2.2.2.2 j j
  rcases edge with ⟨lt,le⟩ | ⟨lt,le⟩
  · have h₁ := p.property.2.1 (show i.val < j.val from lt)
    have h₂ := p.property.2.2.2.1 lt
    simp only [lo,hi,min_le_iff,le_max_iff] at le
    omega
  have h₁ := p.property.2.1 (show j.val < i.val from lt)
  have h₂ := p.property.2.2.2.1 lt
  simp only [lo,hi,min_le_iff,le_max_iff] at le
  omega

def pick (p : Boards d N) (v : Without d) (a : P) :=
  if ha : a = d then p.val.1 a else
    if linked p v ⟨a,ha⟩ then p.val.2 ⟨a,ha⟩ else p.val.1 a

def other (p : Boards d N) (v a : Without d) :=
  if linked p v a then p.val.1 a else p.val.2 a

theorem pick_old (p : Boards d N) (v a : Without d) :
    pick p v a = if linked p v a then p.val.2 a else p.val.1 a := by
  simp [pick,a.property]

theorem pair_order (p : Boards d N) (v : Without d) {a b : Without d} (lt : a < b) :
    pick p v a < pick p v b ∧ other p v a < other p v b := by
  have h₁ := p.property.2.1 (show a.val < b.val from lt)
  have h₂ := p.property.2.2.2.1 lt
  rw [pick_old,pick_old,other,other]
  by_cases e : lo p b ≤ hi p a
  · have eq : linked p v a ↔ linked p v b :=
      ⟨fun h => along p h (.inl ⟨lt,e⟩),fun h => along p h (.inr ⟨lt,e⟩)⟩
    rw [eq]
    split <;> exact ⟨by assumption,by assumption⟩
  simp only [lo,hi,min_le_iff,le_max_iff] at e
  split_ifs <;> omega

def flip (hd : MaximalLetter d) (p : Boards d N) (v : Without d)
    (start : p.val.2 v < p.val.1 v) : Boards d N := by
  have inj₁ := p.property.1
  have mono₁ := p.property.2.1
  have inj₂ := p.property.2.2.1
  have ne := p.property.2.2.2.2
  refine ⟨(pick p v,other p v),?_,?_,?_,?_,?_⟩
  · intro a b h
    change pick p v a = pick p v b at h
    unfold pick at h
    split_ifs at h <;> first | exact inj₁ h | exact (ne _ _ h).elim |
      exact (ne _ _ h.symm).elim | exact congrArg Subtype.val (inj₂ h)
  · intro a b lt
    have ha : a ≠ d := fun e => hd b (e ▸ lt)
    by_cases hb : b = d
    · subst b
      change pick p v a < pick p v d
      rw [pick_old p v ⟨a,ha⟩,show pick p v d = p.val.1 d by simp [pick]]
      split
      · next h => exact (orientation p v start _ h).trans (mono₁ lt)
      exact mono₁ lt
    exact (pair_order p v (a := ⟨a,ha⟩) (b := ⟨b,hb⟩) lt).1
  · intro a b h
    change other p v a = other p v b at h
    unfold other at h
    split_ifs at h <;> first | exact inj₂ h | exact (ne _ _ h).elim |
      exact (ne _ _ h.symm).elim | exact Subtype.ext (inj₁ h)
  · exact fun _ _ lt => (pair_order p v lt).2
  intro a b h
  change pick p v a = other p v b at h
  by_cases ha : a = d
  · subst a
    rw [show pick p v d = p.val.1 d by simp [pick],other] at h
    split at h
    · exact b.property (inj₁ h.symm)
    exact ne _ _ h
  rw [pick_old p v ⟨a,ha⟩,other] at h
  by_cases eq : (⟨a,ha⟩ : Without d) = b
  · subst b
    split at h
    · exact ne _ _ h.symm
    exact ne _ _ h
  split_ifs at h <;> first | exact ne _ _ h | exact ne _ _ h.symm | exact eq (inj₂ h) | exact eq (Subtype.ext (inj₁ h))

variable (hd : MaximalLetter d) (v : Without d)

theorem flip_link (p : Boards d N) (start : p.val.2 v < p.val.1 v) :
    linked (flip hd p v start) = linked p := by
  have bounds (a : Without d) :
      lo (flip hd p v start) a = lo p a ∧ hi (flip hd p v start) a = hi p a := by
    change min (pick p v a) (other p v a) = _ ∧ max (pick p v a) (other p v a) = _
    rw [pick_old,other]
    split
    · exact ⟨min_comm _ _,max_comm _ _⟩
    exact ⟨rfl,rfl⟩
  have eq : overlap (flip hd p v start) = overlap p := by
    funext a b
    simp only [overlap,(bounds a).1,(bounds b).1,(bounds a).2,(bounds b).2]
  unfold linked
  rw [eq]

theorem recover (p : Boards d N) (start : p.val.2 v < p.val.1 v) :
    (pick (flip hd p v start) v,other (flip hd p v start) v) = p.val := by
  apply Prod.ext
  · funext a
    change pick (flip hd p v start) v a = _
    by_cases ha : a = d
    · subst a
      rw [show pick (flip hd p v start) v d = pick p v d by
        rw [show pick (flip hd p v start) v d = (flip hd p v start).val.1 d by simp [pick]]
        rfl]
      simp [pick]
    rw [pick_old _ v ⟨a,ha⟩,flip_link]
    change (if linked p v ⟨a,ha⟩ then other p v ⟨a,ha⟩ else pick p v a) = _
    rw [other,pick_old p v ⟨a,ha⟩]
    split <;> rfl
  funext a
  change other (flip hd p v start) v a = _
  rw [other,flip_link]
  change (if linked p v a then pick p v a else other p v a) = _
  rw [pick_old,other]
  split <;> rfl

theorem flip_inj {p q : Boards d N} {hp : p.val.2 v < p.val.1 v}
    {hq : q.val.2 v < q.val.1 v} (eq : flip hd p v hp = flip hd q v hq) : p = q := by
  apply Subtype.ext
  exact (recover hd v p hp).symm.trans
    ((congrArg (fun t => (pick t v,other t v)) eq).trans (recover hd v q hq))

theorem flip_start (p : Boards d N) (h : p.val.2 v < p.val.1 v) :
    (flip hd p v h).val.1 v = p.val.2 v ∧ (flip hd p v h).val.2 v = p.val.1 v := by
  change pick p v v = _ ∧ other p v v = _
  rw [pick_old,other,ite_eq_left (linked_self _ _),ite_eq_left (linked_self _ _)]
  exact ⟨rfl,rfl⟩
end Boards

variable {Q : Type} [PartialOrder Q] [Fintype Q]

abbrev Interleave (P Q : Type) [PartialOrder P] [PartialOrder Q] (n : ℕ) :=
  {p : (P → Fin n) × (Q → Fin n) //
    Function.Injective p.1 ∧ StrictMono p.1 ∧
    Function.Injective p.2 ∧ StrictMono p.2 ∧ ∀ a b, p.1 a ≠ p.2 b}

abbrev Extreme (v : P) (first : Bool) :=
  {f : Word P // ∀ a, if first then pos f v ≤ pos f a else pos f a ≤ pos f v}

abbrev Ticket (t : Fin N) (m : ℕ) :=
  {s : Finset (Fin N) // s ∈ (univ.erase t).powersetCard m}

abbrev Hit (v : P) (Q : Type) [PartialOrder Q] (t : Fin N) :=
  {p : Interleave P Q N // p.val.1 v = t}

def IsEnd (t : Fin N) (first : Bool) :=
  ∀ a : Fin N, if first then t ≤ a else a ≤ t

theorem ticket_card (t : Fin N) (m : ℕ) :
    Fintype.card (Ticket t m) = (N-1).choose m := by
  unfold Ticket
  rw [Fintype.card_subtype]
  rw [show univ.filter (fun s => s ∈ (univ.erase t).powersetCard m) = (univ.erase t).powersetCard m by ext; simp,card_powersetCard,card_erase_of_mem (mem_univ t),card_univ,Fintype.card_fin]

variable {t : Fin N} {first : Bool}

theorem spread_end {v : P} (f : Extreme v first)
    {s : Finset (Fin N)} (hs : s.card = Fintype.card P)
    (endpt : IsEnd t first) (ht : t ∈ s) : spread s hs f.val v = t := by
  have mem : t ∈ univ.image (spread s hs f.val) := by rw [spread_image]; exact ht
  obtain ⟨a,_,ha⟩ := mem_image.mp mem
  have cmp := f.property a
  have e := endpt (spread s hs f.val v)
  rw [← ha] at e ⊢
  cases first <;> simp only [Bool.false_eq_true,ite_true,ite_false] at cmp e
  · exact le_antisymm e (le_of_not_gt (fun lt => by
      have h := smaller_lt (spread_mem s hs f.val v) lt
      rw [spread_index,spread_index] at h
      exact cmp.not_gt h))
  exact le_antisymm (le_of_not_gt (fun lt => by
    have h := smaller_lt (spread_mem s hs f.val a) lt
    rw [spread_index,spread_index] at h
    exact cmp.not_gt h)) e

variable {v : P}

def layout (sz : Fintype.card P + Fintype.card Q = N) (et : IsEnd t first)
    (p : Extreme v first × Word Q × Ticket t (Fintype.card Q)) : Hit v Q t := by
  let s := p.2.2.val
  have hs : s.card = Fintype.card Q := (mem_powersetCard.mp p.2.2.property).2
  have hc : sᶜ.card = Fintype.card P := by rw [card_compl,Fintype.card_fin,hs]; omega
  have ht : t ∈ sᶜ := mem_compl.mpr (fun h =>
    notMem_erase _ _ ((mem_powersetCard.mp p.2.2.property).1 h))
  refine ⟨⟨(spread sᶜ hc p.1.val,spread s hs p.2.1),spread_inj _ _ _,spread_mono _ _ _,
    spread_inj _ _ _,spread_mono _ _ _,?_⟩,spread_end p.1 hc et ht⟩
  intro a b e
  have h := spread_mem sᶜ hc p.1.val a
  dsimp only at e
  rw [e] at h
  exact (mem_compl.mp h) (spread_mem s hs p.2.1 b)

theorem layout_injective (sz : Fintype.card P + Fintype.card Q = N) (et : IsEnd t first) :
    Function.Injective (layout (v := v) sz et) := by
  intro a b eq
  have h₁ := congrArg (fun p : Hit v Q t => p.val.val.1) eq
  have h₂ := congrArg (fun p : Hit v Q t => p.val.val.2) eq
  dsimp only [layout] at h₁ h₂
  exact Prod.ext (Subtype.ext (spread_unique h₁).2)
    (Prod.ext (spread_unique (P := Q) h₂).2 (Subtype.ext (spread_unique (P := Q) h₂).1))

theorem layout_surjective (sz : Fintype.card P + Fintype.card Q = N) (et : IsEnd t first) :
    Function.Surjective (layout (v := v) sz et) := by
  intro p
  let a := p.val.val.1
  let b := p.val.val.2
  let s := univ.image b
  have hs : s.card = Fintype.card Q := by
    unfold s b
    rw [card_image_of_injective _ p.val.property.2.2.1,card_univ]
  have hc : sᶜ.card = Fintype.card P := by rw [card_compl,Fintype.card_fin,hs]; omega
  have ma (i) : a i ∈ sᶜ := by
    apply mem_compl.mpr
    intro h
    obtain ⟨j,_,e⟩ := mem_image.mp h
    exact p.val.property.2.2.2.2 i j e.symm
  have mb (j) : b j ∈ s := mem_image_of_mem _ (mem_univ _)
  have ht : t ∈ sᶜ := p.property ▸ ma v
  have ticket : s ∈ (univ.erase t).powersetCard (Fintype.card Q) :=
    mem_powersetCard.mpr ⟨fun i hi => mem_erase.mpr
      ⟨fun e => (mem_compl.mp ht) (e ▸ hi),mem_univ _⟩,hs⟩
  let f := compress sᶜ hc a ma p.val.property.1 p.val.property.2.1
  let g := compress s hs b mb p.val.property.2.2.1 p.val.property.2.2.2.1
  have fe (i) : if first then pos f v ≤ pos f i else pos f i ≤ pos f v := by
    have e := et (a i)
    have av : a v = t := p.property
    rw [← av] at e
    have le (i j) (h : a i ≤ a j) : pos f i ≤ pos f j :=
      (order_mono sᶜ _ hc).monotone (show (⟨a i,ma i⟩ : ↥(sᶜ)) ≤ ⟨a j,ma j⟩ from h)
    cases first <;> simp only [Bool.false_eq_true,ite_false,ite_true] at e ⊢ <;> exact le _ _ e
  refine ⟨(⟨f,fe⟩,g,⟨s,ticket⟩),Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))⟩
  · exact expand_compress sᶜ hc a ma p.val.property.1 p.val.property.2.1
  · exact expand_compress s hs b mb p.val.property.2.2.1 p.val.property.2.2.2.1

theorem hit_count (v : P) (Q : Type) [PartialOrder Q] [Fintype Q]
    (sz : Fintype.card P + Fintype.card Q = N) (et : IsEnd t first) :
    Fintype.card (Hit v Q t) = Fintype.card (Extreme v first) *
      (Fintype.card (Word Q) * (N-1).choose (Fintype.card Q)) := by
  have eq := Fintype.card_congr (Equiv.ofBijective (layout (v := v) sz et)
    ⟨layout_injective sz et,layout_surjective sz et⟩)
  rw [Fintype.card_prod,Fintype.card_prod,ticket_card] at eq
  exact eq.symm

omit [Fintype P] in
def turn (p : Interleave P Q N) : Interleave Q P N :=
  ⟨(p.val.2,p.val.1),p.property.2.2.1,p.property.2.2.2.1,p.property.1,p.property.2.1,
    fun b a h => p.property.2.2.2.2 a b h.symm⟩

omit [Fintype P] [Fintype Q] in
theorem turn_inj : Function.Injective (turn (P := P) (Q := Q) (N := N)) :=
  fun _ _ e => congrArg turn e

variable (hd : MaximalLetter d) (w : Without d)

attribute [-instance] Subtype.instDecidableEq in
theorem first_hit (et : IsEnd t true) (hd : MaximalLetter d) (w : Without d) :
    Fintype.card (Hit w P t) ≤ Fintype.card (Hit w.val (Without d) t) := by
  have start (p : Hit w P t) : (turn p.val).val.2 w < (turn p.val).val.1 w := by
    change p.val.val.1 w < p.val.val.2 w.val
    exact lt_of_le_of_ne (p.property.trans_le (et _)) (p.val.property.2.2.2.2 _ _)
  apply Fintype.card_le_of_injective
    (fun p => (⟨Boards.flip hd (turn p.val) w (start p),
      (Boards.flip_start hd w _ (start p)).1.trans p.property⟩ : Hit w.val (Without d) t))
  intro p q e
  exact Subtype.ext (turn_inj (Boards.flip_inj hd w (hp := start p) (hq := start q) (congrArg Subtype.val e)))

attribute [-instance] Subtype.instDecidableEq in
theorem last_hit (et : IsEnd t false) (hd : MaximalLetter d) (w : Without d) :
    Fintype.card (Hit w.val (Without d) t) ≤ Fintype.card (Hit w P t) := by
  have start (p : Hit w.val (Without d) t) : p.val.val.2 w < p.val.val.1 w :=
    lt_of_le_of_ne (le_trans (et _) p.property.ge) (p.val.property.2.2.2.2 _ _).symm
  apply Fintype.card_le_of_injective
    (fun p : Hit w.val (Without d) t => (⟨turn (Boards.flip hd p.val w (start p)),
      (Boards.flip_start hd w _ (start p)).2.trans p.property⟩ : Hit w P t))
  intro p q e
  exact Subtype.ext (Boards.flip_inj hd w (hp := start p) (hq := start q) (turn_inj (congrArg Subtype.val e)))


theorem hit_scaled (v : P) (Q : Type) [PartialOrder Q] [Fintype Q]
    (sz : Fintype.card P + Fintype.card Q = N) (et : IsEnd t first) :
    Fintype.card (Hit v Q t) * N =
      Fintype.card (Extreme v first) * Fintype.card (Word Q) *
        Fintype.card P * N.choose (Fintype.card Q) := by
  rw [hit_count v Q sz et]
  have e := Nat.choose_mul_succ_eq (N-1) (Fintype.card Q)
  have eq : N - 1 + 1 = N := by have := t.isLt; omega
  rw [eq,show N - Fintype.card Q = Fintype.card P by omega] at e
  rw [mul_assoc,mul_assoc,e]
  ring

def scaled (v : P) (first : Bool) := Fintype.card (Extreme v first) * Fintype.card P

attribute [-instance] Subtype.instDecidableEq in
theorem maximal_endpoints (hd : MaximalLetter d) (w : Without d) :
    scaled w true * Fintype.card (Word P) ≤ scaled w.val true * Fintype.card (Word (Without d)) ∧
    scaled w.val false * Fintype.card (Word (Without d)) ≤ scaled w false * Fintype.card (Word P) := by
  let n := Fintype.card P + Fintype.card (Without d)
  have sz : Fintype.card P + Fintype.card (Without d) = n := rfl
  have sz' := (Nat.add_comm _ _).trans sz
  have pos : 0 < n := by have := without_card d; omega
  have first : IsEnd (⟨0,pos⟩ : Fin n) true := fun a => Nat.zero_le a.val
  have last : IsEnd (⟨n-1,by omega⟩ : Fin n) false := fun a =>
    show a.val ≤ n-1 by omega
  have h₁ := Nat.mul_le_mul_right n (first_hit first hd w)
  have h₂ := Nat.mul_le_mul_right n (last_hit last hd w)
  have sym : n.choose (Fintype.card P) = n.choose (Fintype.card (Without d)) := by
    have e := Nat.choose_symm (show Fintype.card (Without d) ≤ n by omega)
    rw [show n - Fintype.card (Without d) = Fintype.card P by omega] at e
    exact e
  rw [hit_scaled w P sz' first,hit_scaled w.val (Without d) sz first,sym] at h₁
  rw [hit_scaled w.val (Without d) sz last,hit_scaled w P sz' last,sym] at h₂
  have cp := Nat.choose_pos (show Fintype.card (Without d) ≤ n by omega)
  unfold scaled
  constructor
  · rw [mul_right_comm,mul_right_comm _ (Fintype.card P)]
    exact (Nat.le_of_mul_le_mul_right h₁ cp)
  rw [mul_right_comm,mul_right_comm _ (Fintype.card (Without d))]
  exact (Nat.le_of_mul_le_mul_right h₂ cp)

theorem dual_scaled (v : P) (b : Bool) :
    scaled (OrderDual.toDual v) b = scaled v (!b) := by
  have e : Fintype.card (Extreme v (!b)) =
      Fintype.card (Extreme (OrderDual.toDual v) b) := by
    apply Fintype.card_congr
    apply reversal.subtypeEquiv
    intro f
    change (∀ a : P, if !b then pos f v ≤ pos f a else pos f a ≤ pos f v) ↔
      (∀ a : P, if b then pos (reverseWord f) (OrderDual.toDual v) ≤
        pos (reverseWord f) (OrderDual.toDual a) else
        pos (reverseWord f) (OrderDual.toDual a) ≤ pos (reverseWord f) (OrderDual.toDual v))
    apply forall_congr'
    intro a
    have eq := rank_reverse f v
    have ea := rank_reverse f a
    simp only [rank_pos] at eq ea
    cases b <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true] <;> omega
  unfold scaled
  rw [e]
  rfl

theorem dual_words (P : Type) [PartialOrder P] [Fintype P] :
    Fintype.card (Word Pᵒᵈ) = Fintype.card (Word P) :=
  (Fintype.card_congr (reversal (P := P))).symm

attribute [-instance] Subtype.instDecidableEq in
theorem minimal_endpoints (hd : ∀ a, ¬ a < d) (w : Without d) :
    scaled w.val true * Fintype.card (Word (Without d)) ≤ scaled w true * Fintype.card (Word P) ∧
    scaled w false * Fintype.card (Word P) ≤ scaled w.val false * Fintype.card (Word (Without d)) := by
  have top : MaximalLetter (OrderDual.toDual d) := fun a => hd a
  have h := maximal_endpoints top (⟨OrderDual.toDual w.val,w.property⟩ : Without (OrderDual.toDual d))
  have e : scaled (OrderDual.toDual w) true * Fintype.card (Word Pᵒᵈ) ≤
      scaled (OrderDual.toDual w.val) true * Fintype.card (Word (Without d)ᵒᵈ) ∧
      scaled (OrderDual.toDual w.val) false * Fintype.card (Word (Without d)ᵒᵈ) ≤
      scaled (OrderDual.toDual w) false * Fintype.card (Word Pᵒᵈ) := h
  simp only [dual_scaled,dual_words,Bool.not_true,Bool.not_false] at e
  exact e.symm

theorem word_pos (P : Type) [PartialOrder P] [Fintype P] :
    0 < Fintype.card (Word P) :=
  Fintype.card_pos_iff.mpr ⟨sortedWord (fun a => (preds a).card)
    (fun _ _ lt => pred_increase lt)⟩

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def endpoint (K : Type) [Field K] (v : P) (first : Bool) : K :=
  (Fintype.card (Extreme v first) : K) / Fintype.card (Word P)

theorem scaled_le (v : P) (w : Q) (b : Bool)
    (h : scaled v b * Fintype.card (Word Q) ≤ scaled w b * Fintype.card (Word P)) :
    (Fintype.card P : K) * endpoint K v b ≤ (Fintype.card Q : K) * endpoint K w b := by
  unfold endpoint
  rw [← mul_div_assoc,← mul_div_assoc]
  apply (div_le_div_iff₀ (Nat.cast_pos.mpr (word_pos P)) (Nat.cast_pos.mpr (word_pos Q))).mpr
  have eq := (Nat.cast_le (α := K)).mpr h
  simp only [scaled,Nat.cast_mul] at eq
  rw [mul_comm (Fintype.card P : K),mul_comm (Fintype.card Q : K)]
  exact eq

theorem endpoint_max (hd : MaximalLetter d) (w : Without d) :
    let m := (Fintype.card (Without d) : K)
    m / (m+1) * endpoint K w true ≤ endpoint K w.val true ∧
    endpoint K w.val false ≤ m / (m+1) * endpoint K w false := by
  obtain ⟨a,b⟩ := maximal_endpoints hd w
  have le := scaled_le (K := K) _ _ _ a
  have ge := scaled_le (K := K) _ _ _ b
  have eq : (Fintype.card P : K) = (Fintype.card (Without d) : K) + 1 := by
    exact_mod_cast (without_card d).symm
  rw [eq] at le ge
  have pos : (0 : K) < (Fintype.card (Without d) : K) + 1 :=
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  dsimp only
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ pos,le_div_iff₀ pos]
  exact ⟨by rwa [mul_comm (endpoint K w.val true)],by rwa [mul_comm (endpoint K w.val false)]⟩

theorem endpoint_min (hd : ∀ a, ¬ a < d) (w : Without d) :
    let m := (Fintype.card (Without d) : K)
    endpoint K w.val true ≤ m / (m+1) * endpoint K w true ∧
    m / (m+1) * endpoint K w false ≤ endpoint K w.val false := by
  obtain ⟨a,b⟩ := minimal_endpoints hd w
  have le := scaled_le (K := K) _ _ _ a
  have ge := scaled_le (K := K) _ _ _ b
  have eq : (Fintype.card P : K) = (Fintype.card (Without d) : K) + 1 := by
    exact_mod_cast (without_card d).symm
  rw [eq] at le ge
  have pos : (0 : K) < (Fintype.card (Without d) : K) + 1 :=
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  dsimp only
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ pos,div_le_iff₀ pos]
  exact ⟨by rwa [mul_comm (endpoint K w.val true)],by rwa [mul_comm (endpoint K w.val false)]⟩

end
end SharpPoset
