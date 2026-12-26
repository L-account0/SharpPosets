module

public import Compare
public import Commute

@[expose] public section

/-! Section 3. Multi-mark states described by nested prefix boundaries. -/
namespace SharpPoset.Multi
open Finset Nesting Chain
open scoped Classical
noncomputable section
variable {P M K : Type} [PartialOrder P] [Fintype P] [Fintype M]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {w : M → P} {r : M → ℕ} {m n : M} {a b : P}

structure Valid (w : M → P) (r : M → ℕ) (A : M → Finset P) : Prop where
  bd : ∀ m, Boundary (w m) (A m)
  size : ∀ m, (A m).card = r m
  chain : ∀ m n, r m < r n → insert (w m) (A m) ⊆ A n

abbrev State (w : M → P) (r : M → ℕ) := {A : M → Finset P // Valid w r A}

def left (s : State w r) (m : M) :=
  (s.val m).filter fun a => ∀ n, r n < r m → a ∉ insert (w n) (s.val n)

def ceiling (s : State w r) (m : M) :=
  univ.filter fun a => ∀ n, r m < r n → a ∈ s.val n

def right (s : State w r) (m : M) := Single.tail (w m) (ceiling s m) (s.val m)

variable (s : State w r)

theorem ceiling_low (m : M) : Lower (ceiling s m) := by
  intro a ha b le
  exact mem_filter.mpr ⟨mem_univ _,fun n lt =>
    (s.property.bd n).lower a ((mem_filter.mp ha).2 n lt) b le⟩

omit [Fintype P] in
theorem last (v : Option P) (h : 0 < Single.lawOn K (left s m) false v) :
    Last (s.val m : Set P) v := by
  cases v with
  | none => trivial
  | some a =>
    obtain ⟨ha,maximal⟩ := Single.law_hit h
    obtain ⟨mem,out⟩ := mem_filter.mp ha
    refine ⟨mem,fun b hb lt => maximal ⟨b,mem_filter.mpr ⟨hb,?_⟩⟩ lt⟩
    exact fun n l hin => out n l ((s.property.bd n).next b hin a lt.le)

structure Move (s : State w r) (m : M) (a b : P) : Prop where
  fromLeft : a ∈ left s m
  swap : Single.LegalSwap (w m) (ceiling s m) (s.val m) a b

theorem move_of (ha : 0 < Single.lawOn K (left s m) false (some a))
    (hb : 0 < Single.lawOn K (right s m) true (some b))
    (ok : Accept (w m) a b) : Move s m a b :=
  ⟨(Single.law_hit ha).choose,last s _ ha,Single.first_ok (ceiling_low s m) _ hb,
    ((Single.tail_mem _).mp (Single.law_hit hb).choose).1,ok⟩

def change (s : State w r) (m : M) (a b : P) (n : M) :=
  if n = m then Single.replace (s.val m) a b else s.val n

theorem valid_change (h : Move s m a b) : Valid w r (change s m a b) := by
  have sub : s.val m ⊆ ceiling s m := fun c hc => mem_filter.mpr
    ⟨mem_univ _,fun n lt => s.property.chain m n lt (mem_insert_of_mem hc)⟩
  let t : Single.State (w m) (ceiling s m) (r m) :=
    ⟨s.val m,s.property.bd m,sub,s.property.size m⟩
  obtain ⟨bd,inc,sz⟩ := Single.swap_state t h.swap
  constructor
  · intro n
    by_cases e : n = m
    · subst n; rw [change,ite_eq_left rfl]; exact bd
    rw [change,ite_eq_right e]; exact s.property.bd n
  · intro n
    by_cases e : n = m
    · subst n; rw [change,ite_eq_left rfl]; exact sz
    rw [change,ite_eq_right e]; exact s.property.size n
  intro i j lt
  by_cases e : i = m
  · subst i
    have ne : j ≠ m := fun eq => by subst j; exact lt_irrefl _ lt
    rw [change,ite_eq_left rfl,change,ite_eq_right ne]
    apply insert_subset
    · exact s.property.chain m j lt (mem_insert_self _ _)
    exact fun c hc => (mem_filter.mp (inc hc)).2 j lt
  rw [change,ite_eq_right e]
  by_cases d : j = m
  · subst j
    rw [change,ite_eq_left rfl]
    intro c hc
    have ca : c ≠ a := fun eq => (mem_filter.mp h.fromLeft).2 i lt (eq ▸ hc)
    exact mem_insert_of_mem (mem_erase.mpr ⟨ca,s.property.chain i m lt hc⟩)
  rw [change,ite_eq_right d]
  exact s.property.chain i j lt

def step (s : State w r) : Proposal M P → State w r
  | (m,some a,some b) => if h : Move s m a b then ⟨_,valid_change s h⟩ else s
  | _ => s

theorem here (m : M) (v t : Option P)
    (hv : 0 < Single.lawOn K (left s m) false v)
    (ht : 0 < Single.lawOn K (right s m) true t) :
    ((step s (m,v,t)).val m : Set P) = update (w m) (s.val m : Set P) v t := by
  cases v with
  | none => rfl
  | some a =>
    cases t with
    | none => rfl
    | some b =>
      simp only [step,update]
      by_cases ok : Accept (w m) a b
      · rw [dite_eq_left (move_of s hv ht ok),ite_eq_left ok]
        simp [change,Single.replace,PrefixMoves.move]
      rw [dite_eq_right (fun h => ok h.swap.accept),ite_eq_right ok]

theorem away (m : M) (v t : Option P) (n : M) (ne : n ≠ m) :
    (step s (m,v,t)).val n = s.val n := by
  cases v <;> cases t <;> simp only [step]
  split <;> simp [change,ne]

def blocks (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (w : M → P) (r : M → ℕ) : Blocks w (State w r) K where
  pre s m := s.val m
  valid s m := Single.before (s.property.bd m)
  p s m := Single.lawOn K (left s m) false
  q s m := Single.lawOn K (right s m) true
  pn _ _ := Single.law_nn _ _
  qn _ _ := Single.law_nn _ _
  pt _ _ := Single.law_sum _ _
  qt _ _ := Single.law_sum _ _
  last s _ := last s
  first s m := Single.first_ok (ceiling_low s m)
  step := step
  here := here
  away s m v t _ _ n ne := congrArg (fun A : Finset P => (A : Set P)) (away s m v t n ne)


def Fits (w : M → P) (r : M → ℕ) (f : Word P) := ∀ m, pos f (w m) = r m

variable {f g : Word P}

omit [Fintype M] in
theorem state_of (h : Fits w r f) : Valid w r (fun m => earlier f (w m)) := by
  refine ⟨fun m => Single.word_boundary _ _,fun m => (earlier_card _ _).trans (h m),?_⟩
  intro i j lt c hc
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  change pos f c < pos f (w j)
  rw [← h i,← h j] at lt
  rcases mem_insert.mp hc with eq|mem
  · subst c; exact lt
  exact lt_trans (show pos f c < pos f (w i) from (mem_filter.mp mem).2) lt

def project (base : Fits w r g) (u : Word P) : State w r :=
  if h : Fits w r u then ⟨_,state_of h⟩ else ⟨_,state_of base⟩

omit [Fintype M] in
theorem project_val (base : Fits w r g) (h : Fits w r f) (m : M) :
    (project base f).val m = earlier f (w m) := by rw [project,dite_eq_left h]

def level (s : State w r) (a : P) := ∑ m, side (w m) (s.val m) a

omit [Fintype P] in
theorem level_mono : Monotone (level s) :=
  fun _ _ le => sum_le_sum fun m _ => side_mono (s.property.bd m) le

omit [Fintype P] in
theorem level_lt (inj : Function.Injective r) (m : M)
    (lt : side (w m) (s.val m) a < side (w m) (s.val m) b) :
    level s a < level s b := by
  apply sum_lt_sum _ ⟨m,mem_univ _,lt⟩
  intro n _
  rcases lt_trichotomy (r n) (r m) with l|e|l
  · have out : b ∉ insert (w n) (s.val n) := by
      intro hb
      have := s.property.chain n m l hb
      simp [side,this] at lt
    simp only [mem_insert,not_or] at out
    simp only [side,out.1,out.2,ite_false]
    split_ifs <;> omega
  · rw [inj e]; exact lt.le
  have mem : a ∈ insert (w m) (s.val m) := by
    by_contra hn
    simp only [mem_insert,not_or] at hn
    simp only [side,hn.1,hn.2,ite_false] at lt
    split_ifs at lt <;> omega
  simp [side,s.property.chain m n l mem]

theorem realize (inj : Function.Injective r) :
    ∃ u : Word P, Fits w r u ∧ ∀ m, earlier u (w m) = s.val m := by
  let u := sortedWord _ (score_strict (level_mono s))
  have eq (m : M) : earlier u (w m) = s.val m := by
    apply exact_boundary _ _ (level s) (level_mono s) _ rfl
    · intro a ha
      exact level_lt s inj m (by simp [side,ha,(s.property.bd m).fresh])
    intro a ha ne
    exact level_lt s inj m (by simp [side,ha,ne,(s.property.bd m).fresh])
  refine ⟨u,fun m => ?_,eq⟩
  rw [← earlier_card,eq,s.property.size]


omit [Fintype M] in
theorem mem_pre (base : Fits w r g) (h : Fits w r f) (m : M) (a : P) :
    a ∈ (project base f).val m ↔ pos f a < r m := by
  rw [project_val base h,← h m]
  exact mem_filter.trans (and_iff_right (mem_univ _))

theorem last_pos (base : Fits w r g) (h : Fits w r f)
    (free : a ∉ Set.range w) (adj : pos f a + 1 = pos f (w m)) :
    0 < Single.lawOn K (left (project base f) m) false (some a) := by
  have mem : a ∈ left (project base f) m := by
    refine mem_filter.mpr ⟨(mem_pre base h m a).mpr (by rw [← h m,← adj]; omega),?_⟩
    intro n lt hn
    rcases mem_insert.mp hn with eq|hn
    · exact free ⟨n,eq.symm⟩
    have := (mem_pre base h n a).mp hn
    rw [h m] at adj
    omega
  simp only [Single.lawOn,dite_eq_left mem]
  apply (Single.endpoint_pos _).mpr
  intro c lt
  have fc := (mem_pre base h m c.val).mp (mem_filter.mp c.property).1
  have := pos_lt f (show a < c.val from lt)
  rw [h m] at adj
  omega

theorem first_pos (base : Fits w r g) (h : Fits w r f)
    (free : b ∉ Set.range w) (adj : pos f (w m) + 1 = pos f b) :
    0 < Single.lawOn K (right (project base f) m) true (some b) := by
  have ne (n : M) : b ≠ w n := fun eq => free ⟨n,eq.symm⟩
  rw [h m] at adj
  have mem : b ∈ right (project base f) m := by
    refine (Single.tail_mem _).mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,ne m,?_⟩
    · intro n lt
      have neq : pos f b ≠ r n := fun eq => ne n (pos_inj f (eq.trans (h n).symm))
      exact (mem_pre base h n b).mpr (by omega)
    rw [mem_pre base h]
    omega
  simp only [Single.lawOn,dite_eq_left mem]
  apply (Single.endpoint_pos _).mpr
  intro c lt
  obtain ⟨_,cn,cm⟩ := (Single.tail_mem _).mp c.property
  have neq : pos f c.val ≠ r m := fun eq => cn (pos_inj f (eq.trans (h m).symm))
  rw [mem_pre base h] at cm
  have := pos_lt f (show c.val < b from lt)
  omega

open SharpPoset.Commute

omit [Fintype M] in
theorem fit_exchange (h : Fits w r f) (ok : Clear f a b)
    (am : a ∉ Set.range w) (bm : b ∉ Set.range w) : Fits w r (SharpPoset.Commute.exchange ok) := by
  intro n
  rw [exchange_pos,Equiv.swap_apply_of_ne_of_ne
    (fun (e : w n = a) => am ⟨n,e⟩) (fun (e : w n = b) => bm ⟨n,e⟩),h n]

omit [Fintype M] in
theorem accept (ok : Clear f a b) (ac : pos f a < pos f (w m)) (cb : pos f (w m) < pos f b) :
    Accept (w m) a b := by
  have rev (u v : P) (lt : pos f u < pos f v)
      (gt : pos (SharpPoset.Commute.exchange ok) v < pos (SharpPoset.Commute.exchange ok) u) : Unrelated u v :=
    ⟨fun le => gt.not_ge ((SharpPoset.Commute.exchange ok).property.2.monotone le),
      fun le => lt.not_ge (f.property.2.monotone le)⟩
  have wa : w m ≠ a := fun e => by rw [e] at ac; exact lt_irrefl _ ac
  have wb : w m ≠ b := fun e => by rw [e] at cb; exact lt_irrefl _ cb
  refine ⟨rev _ _ ac ?_,rev _ _ cb ?_,rev _ _ ok.lt ?_⟩ <;>
    simp only [exchange_pos,Equiv.swap_apply_left,Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne wa wb] <;> omega


theorem hit (inj : Function.Injective r) (base : Fits w r g) (h : Fits w r f)
    (ok : Clear f a b) (am : a ∉ Set.range w) (bm : b ∉ Set.range w)
    (ac : pos f a + 1 = pos f (w m)) (cb : pos f (w m) + 1 = pos f b) :
    project base (SharpPoset.Commute.exchange ok) = step (project base f) (m,some a,some b) := by
  have ha := last_pos (K := ℚ) base h am ac
  have hb := first_pos (K := ℚ) base h bm cb
  have move := move_of _ ha hb (accept ok (by omega) (by omega))
  have h' := fit_exchange h ok am bm
  simp only [step,dite_eq_left move]
  apply Subtype.ext
  funext n
  ext d
  rw [mem_pre base h',exchange_pos]
  change pos f (Equiv.swap a b d) < r n ↔ d ∈ Multi.change (project base f) m a b n
  rw [h m] at ac cb
  by_cases e : n = m
  · subst n
    rw [change,ite_eq_left rfl,Single.replace,mem_insert,mem_erase,mem_pre base h]
    by_cases da : d = a
    · subst d; rw [Equiv.swap_apply_left]
      have ab : a ≠ b := fun e => by subst b; omega
      simp [ab]; omega
    by_cases db : d = b
    · subst d; rw [Equiv.swap_apply_right]; simp; omega
    rw [Equiv.swap_apply_of_ne_of_ne da db]
    simp [da,db]
  rw [change,ite_eq_right e,mem_pre base h]
  have ne : r n ≠ r m := fun eq => e (inj eq)
  have na : r n ≠ pos f a := fun eq => am ⟨n,pos_inj f ((h n).trans eq)⟩
  have nb : r n ≠ pos f b := fun eq => bm ⟨n,pos_inj f ((h n).trans eq)⟩
  by_cases da : d = a
  · subst d; rw [Equiv.swap_apply_left]; omega
  by_cases db : d = b
  · subst d; rw [Equiv.swap_apply_right]; omega
  rw [Equiv.swap_apply_of_ne_of_ne da db]

theorem connected (inj : Function.Injective r) (base : Fits w r g)
    (loose : Loose (Set.range w)) (spaced : ∀ i j, r i + 1 ≠ r j) :
    Connected (rates step (intensity (blocks K w r))) := by
  have fits (u : Word P) (hu : Fixed (Set.range w) u g) : Fits w r u :=
    fun m => (hu _ ⟨m,rfl⟩).trans (base m)
  refine projected (Set.range w) loose g ?_ (project base) ?_ ?_ _ ?_
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    rw [base i,base j]
    exact spaced i j
  · intro t
    obtain ⟨u,hu,e⟩ := realize t inj
    refine ⟨u,?_,Subtype.ext (funext fun m => (project_val base hu m).trans (e m))⟩
    rintro _ ⟨m,rfl⟩
    exact (hu m).trans (base m).symm
  · intro u v hu hv eq
    exact Subtype.ext (funext fun m => (project_val base (fits u hu) m).trans
      ((eq _ ⟨m,rfl⟩).trans (project_val base (fits v hv) m).symm))
  rintro u a b ok hu am bm _ ⟨m,rfl⟩ ac cb
  have h := fits u hu
  apply sum_pos' (fun i _ => jump_nn (mul_nonneg
    ((blocks K w r).pn (project base u) i.1 i.2.1)
    ((blocks K w r).qn (project base u) i.1 i.2.2)) _ _)
  refine ⟨(m,some a,some b),mem_univ _,?_⟩
  rw [jump,ite_eq_left (hit inj base h ok am bm ac.symm cb.symm)]
  exact mul_pos (last_pos base h am ac.symm) (first_pos base h bm cb.symm)


def moved (h : Move s m a b) : State w r := ⟨_,valid_change s h⟩

theorem moved_here (h : Move s m a b) :
    (moved s h).val m = Single.replace (s.val m) a b := by simp [moved,change]

theorem moved_away (h : Move s m a b) (ne : n ≠ m) :
    (moved s h).val n = s.val n := by simp [moved,change,ne]

theorem ceiling_eq (h : Move s m a b) : ceiling (moved s h) m = ceiling s m := by
  ext c
  simp only [ceiling,mem_filter,mem_univ,true_and]
  constructor
  · intro p n lt
    rw [← moved_away s h (show n ≠ m from fun e => by subst n; exact lt_irrefl _ lt)]
    exact p n lt
  intro p n lt
  rw [moved_away s h (show n ≠ m from fun e => by subst n; exact lt_irrefl _ lt)]
  exact p n lt

theorem reverse (h : Move s m a b) : Move (moved s h) m b a := by
  constructor
  · refine mem_filter.mpr ⟨?_,?_⟩
    · rw [moved_here]; exact mem_insert_self _ _
    intro n lt hn
    rw [moved_away s h (show n ≠ m from fun e => by subst n; exact lt_irrefl _ lt)] at hn
    exact h.swap.first.1 (s.property.chain n m lt hn)
  rw [moved_here,ceiling_eq]
  have sub : s.val m ⊆ ceiling s m := fun c hc => mem_filter.mpr
    ⟨mem_univ _,fun n lt => s.property.chain m n lt (mem_insert_of_mem hc)⟩
  let t : Single.State (w m) (ceiling s m) (r m) :=
    ⟨s.val m,s.property.bd m,sub,s.property.size m⟩
  exact Single.reverse t h.swap

theorem undo (h : Move s m a b) : moved _ (reverse s h) = s := by
  apply Subtype.ext
  funext n
  by_cases eq : n = m
  · subst n
    rw [moved_here,moved_here,(Single.cores h.swap).2.2]
  rw [moved_away _ _ eq,moved_away _ _ eq]

end
end SharpPoset.Multi
