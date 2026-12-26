module

public import Multi

@[expose] public section

/-! Section 3. Simultaneously enlarge each marked prefix by its minimal
available incomparable letter. The witness may lie several ranks later. -/
namespace SharpPoset.Multi
open Finset Nesting
open scoped Classical
noncomputable section
variable {P M K : Type} [PartialOrder P] [Fintype P] [Fintype M]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {w : M → P} {r q : M → ℕ} {m n : M} {f g : Word P}

def Ordered (w : M → P) (r : M → ℕ) := ∀ i j, r i < r j → w i < w j

def pool (s : State w r) (m : M) :=
  univ.filter fun a => a ∉ s.val m ∧ ¬ w m ≤ a

omit [Fintype M] in
theorem available (s : State w r) (t : State w q) (lt : r m < q m) :
    (pool s m).Nonempty := by
  by_contra hn
  have sub : t.val m ⊆ s.val m := by
    intro a ha
    by_contra h
    exact hn ⟨a,mem_filter.mpr ⟨mem_univ _,h,(Single.before (t.property.bd m)).earlier a ha⟩⟩
  have := card_le_card sub
  rw [t.property.size,s.property.size] at this
  exact lt.not_ge this

theorem enlarge (s : State w r)
    (inj : Function.Injective r) (ord : Ordered w r) (t : State w q) (later : ∀ m, r m < q m) :
    ∃ u : State w (fun m => r m + 1), ∀ m, ∃ a, a ∉ s.val m ∧ u.val m = insert a (s.val m) := by
  choose v mem best using fun m => exists_min_image (pool s m) (fun a => (preds a).card) (available s t (later m))
  have fresh (m : M) := (mem_filter.mp (mem m)).2.1
  have free (m : M) := (mem_filter.mp (mem m)).2.2
  let pending (m : M) := univ.filter fun i => r i ≤ r m ∧ v i ∉ s.val m
  have ne (m : M) : (pending m).Nonempty :=
    ⟨m,mem_filter.mpr ⟨mem_univ _,le_rfl,fresh m⟩⟩
  choose k active first using fun m => exists_min_image (pending m) r (ne m)
  have le (m : M) := (mem_filter.mp (active m)).2.1
  have out (m : M) := (mem_filter.mp (active m)).2.2
  have sub (i j : M) (h : r i ≤ r j) : s.val i ⊆ s.val j := by
    rcases h.eq_or_lt with eq|lt
    · rw [inj eq]
    exact fun _ ha => s.property.chain i j lt (mem_insert_of_mem ha)
  have bd (m : M) : Boundary (w m) (insert (v (k m)) (s.val m)) := by
    have low : Lower (insert (v (k m)) (s.val m)) := by
      apply lower_insert (s.property.bd m).lower
      intro a lt
      apply sub _ _ (le m)
      by_contra hn
      exact (pred_increase lt).not_ge (best (k m) a (mem_filter.mpr
        ⟨mem_univ _,hn,fun h => free _ (h.trans lt.le)⟩))
    refine ⟨low,lower_insert low _ (fun a lt => mem_insert_of_mem
      ((Single.before (s.property.bd m)).contains a lt)),?_⟩
    intro h
    have weak : w (k m) ≤ w m := by
      rcases (le m).eq_or_lt with eq|lt
      · rw [inj eq]
      exact (ord _ _ lt).le
    exact (mem_insert.mp h).elim (fun eq => free _ (weak.trans eq.le)) (s.property.bd m).fresh
  have chain (i j : M) (lt : r i < r j) : v (k i) ∈ insert (v (k j)) (s.val j) := by
    by_cases inside : v (k i) ∈ s.val j
    · exact mem_insert_of_mem inside
    have l := first j (k i) (mem_filter.mpr ⟨mem_univ _,(le i).trans lt.le,inside⟩)
    have u := first i (k j) (mem_filter.mpr ⟨mem_univ _,l.trans (le i),
      fun h => out j (sub i j lt.le h)⟩)
    rw [inj (u.antisymm l)]
    exact mem_insert_self _ _
  refine ⟨⟨fun m => insert (v (k m)) (s.val m),bd,fun m => ?_,?_⟩,fun m => ⟨_,out m,rfl⟩⟩
  · rw [card_insert_of_notMem (out m),s.property.size]
  intro i j l a ha
  have lt : r i < r j := by omega
  rcases mem_insert.mp ha with eq|ha
  · exact mem_insert_of_mem (s.property.chain i j lt (mem_insert.mpr (.inl eq)))
  rcases mem_insert.mp ha with eq|ha
  · exact eq.symm ▸ chain i j lt
  exact mem_insert_of_mem (s.property.chain i j lt (mem_insert_of_mem ha))


theorem start (inj : Function.Injective r) (ord : Ordered w r)
    [Nonempty (State w r)] [Nonempty (State w (fun m => r m + 1))] :
    ∃ s t, Nested (blocks K w r) (blocks K w (fun m => r m + 1)) s t := by
  obtain ⟨s⟩ := ‹Nonempty (State w r)›
  obtain ⟨t⟩ := ‹Nonempty (State w (fun m => r m + 1))›
  obtain ⟨u,hu⟩ := enlarge s inj ord t (fun _ => Nat.lt_succ_self _)
  refine ⟨s,u,fun m => ?_⟩
  obtain ⟨a,ha,e⟩ := hu m
  exact ⟨a,ha,(congrArg (fun A : Finset P => (A : Set P)) e).trans (coe_insert _ _)⟩

omit [Fintype M] in
theorem shift_inj (inj : Function.Injective r) (n : ℕ) :
    Function.Injective (fun m => r m + n) := fun _ _ e => inj (Nat.add_right_cancel e)

theorem translations (inj : Function.Injective r) (ord : Ordered w r)
    (lo : Fits w r f) {d : ℕ} (hi : Fits w (fun m => r m + d) g) (n : ℕ) (le : n ≤ d) :
    ∃ u : Word P, Fits w (fun m => r m + n) u := by
  induction n with
  | zero => exact ⟨f,lo⟩
  | succ n ih =>
    obtain ⟨u,hu⟩ := ih (by omega)
    let s : State w (fun m => r m + n) := ⟨_,state_of hu⟩
    let t : State w (fun m => r m + d) := ⟨_,state_of hi⟩
    have ordered : Ordered w (fun m => r m + n) := fun i j h => ord i j (Nat.lt_of_add_lt_add_right h)
    obtain ⟨v,_⟩ := enlarge s (shift_inj inj n) ordered t (fun i => Nat.add_lt_add_left le _)
    obtain ⟨z,hz,_⟩ := realize v (shift_inj inj (n+1))
    exact ⟨z,hz⟩


open Single

def Extends (A B : Finset P) := B = A ∨ ∃ d, d ∉ A ∧ B = insert d A

omit [Fintype P] [Fintype M] in
theorem last_compare {A B U V : Finset P} {v : P} (low : Lower A) (high : Lower V)
    (sub : U ⊆ A) (inc : V ⊆ B) (extn : Extends U V) (hv : v ∉ A)
    (eq : B = insert v A) (i : Option P) (ne : i ≠ some v) :
    lawOn K (B \ V) false i ≤ lawOn K (A \ U) false i := by
  by_cases inside : v ∈ V
  · rcases extn with rfl | ⟨d,du,rfl⟩
    · exact (hv (sub inside)).elim
    have e := (mem_insert.mp inside).resolve_right (fun h => hv (sub h))
    subst d
    have same : B \ insert v U = A \ U := by
      ext a
      simp only [mem_sdiff,eq,mem_insert]
      grind
    rw [same]
  have hit : v ∈ B \ V := mem_sdiff.mpr ⟨by rw [eq]; exact mem_insert_self _ _,inside⟩
  have maxv : Single.Allowed (⟨v,hit⟩ : ↥(B \ V)) false := by
    intro c lt
    have l : v < c.val := lt
    have hc := (mem_sdiff.mp c.property).1
    have hc := (congrArg (fun S : Finset P => c.val ∈ S) eq).mp hc
    exact hv (low c.val ((mem_insert.mp hc).resolve_left l.ne.symm) v l.le)
  rcases extn with rfl | ⟨d,du,rfl⟩
  · have rem : (B \ V).erase v = A \ V := by
      ext a
      simp only [mem_erase,mem_sdiff,eq,mem_insert]
      grind
    exact rem ▸ shrink_law (K := K) hit maxv i ne
  have dv : d ≠ v := fun e => inside (e ▸ mem_insert_self d U)
  have hd : d ∈ A \ U := by
    have mem := inc (mem_insert_self d U)
    rw [eq] at mem
    exact mem_sdiff.mpr ⟨(mem_insert.mp mem).resolve_left dv,du⟩
  have mind : Single.Allowed (⟨d,hd⟩ : ↥(A \ U)) true := by
    intro c lt
    have l : c.val < d := lt
    exact (mem_sdiff.mp c.property).2 ((mem_insert.mp
      (high d (mem_insert_self _ _) c.val l.le)).resolve_left l.ne)
  have core : (B \ insert d U).erase v = (A \ U).erase d := by
    ext a
    simp only [mem_erase,mem_sdiff,eq,mem_insert]
    grind
  have count := congrArg Finset.card core
  rw [card_erase_of_mem hit,card_erase_of_mem hd] at count
  have := card_pos.mpr (show (B \ insert d U).Nonempty from ⟨v,hit⟩)
  have := card_pos.mpr (show (A \ U).Nonempty from ⟨d,hd⟩)
  apply unscale (by omega)
  have l := shrink_mass (K := K) hit maxv i ne
  rw [core] at l
  exact l.trans (grow_mass hd mind i)


def priorMarks (s : State w r) (m : M) :=
  univ.filter fun a => ∃ n, r n < r m ∧ a ∈ insert (w n) (s.val n)

theorem prior_sub (s : State w r) (m : M) : priorMarks s m ⊆ s.val m := by
  intro c hc
  obtain ⟨n,l,h⟩ := (mem_filter.mp hc).2
  exact s.property.chain n m l h

theorem prior_low (s : State w r) (m : M) : Lower (priorMarks s m) := by
  intro a ha b le
  obtain ⟨n,l,h⟩ := (mem_filter.mp ha).2
  exact mem_filter.mpr ⟨mem_univ _,n,l,(s.property.bd n).next _ h _ le⟩

theorem left_eq (s : State w r) (m : M) : left s m = s.val m \ priorMarks s m := by
  ext a
  simp [left,priorMarks]

theorem prior_eq (s : State w r) (inj : Function.Injective r) (l : r n < r m)
    (best : ∀ j, r j < r m → r j ≤ r n) :
    priorMarks s m = insert (w n) (s.val n) := by
  ext a
  constructor
  · intro ha
    obtain ⟨j,hj,h⟩ := (mem_filter.mp ha).2
    rcases (best j hj).eq_or_lt with eq|lt
    · rw [inj eq] at h; exact h
    exact mem_insert_of_mem (s.property.chain j n lt h)
  exact fun h => mem_filter.mpr ⟨mem_univ _,n,l,h⟩

theorem ceiling_at (s : State w r) (inj : Function.Injective r) (l : r m < r n)
    (best : ∀ j, r m < r j → r n ≤ r j) : ceiling s m = s.val n := by
  ext a
  constructor
  · exact fun h => (mem_filter.mp h).2 n l
  intro h
  refine mem_filter.mpr ⟨mem_univ _,fun j hj => ?_⟩
  rcases (best j hj).eq_or_lt with eq|lt
  · rw [← inj eq]; exact h
  exact s.property.chain n j lt (mem_insert_of_mem h)

variable {s : State w r} {t : State w (fun m => r m + 1)}

theorem prior_ext (inj : Function.Injective r)
    (add : ∀ j, ∃ d, d ∉ s.val j ∧ t.val j = insert d (s.val j)) (m : M) :
    Extends (priorMarks s m) (priorMarks t m) := by
  by_cases ne : (univ.filter fun j => r j < r m).Nonempty
  · obtain ⟨j,hj,best⟩ := exists_max_image _ r ne
    have l := (mem_filter.mp hj).2
    have top (i : M) (h : r i < r m) := best i (mem_filter.mpr ⟨mem_univ _,h⟩)
    rw [prior_eq s inj l top,prior_eq t (shift_inj inj 1) (Nat.succ_lt_succ l)
      (fun i h => Nat.succ_le_succ (top i (Nat.lt_of_succ_lt_succ h)))]
    obtain ⟨d,hd,e⟩ := add j
    have nd : d ≠ w j := fun eq => (t.property.bd j).fresh
      (by rw [e,eq]; exact mem_insert_self _ _)
    exact .inr ⟨d,by simp [nd,hd],by rw [e,insert_comm]⟩
  have no (j : M) : ¬ r j < r m := fun l => ne ⟨j,mem_filter.mpr ⟨mem_univ _,l⟩⟩
  left
  ext a
  simp [priorMarks,no]

theorem ceiling_ext (inj : Function.Injective r)
    (add : ∀ j, ∃ d, d ∉ s.val j ∧ t.val j = insert d (s.val j)) (m : M) :
    Extends (ceiling s m) (ceiling t m) := by
  by_cases ne : (univ.filter fun j => r m < r j).Nonempty
  · obtain ⟨j,hj,best⟩ := exists_min_image _ r ne
    have l := (mem_filter.mp hj).2
    have bot (i : M) (h : r m < r i) := best i (mem_filter.mpr ⟨mem_univ _,h⟩)
    rw [ceiling_at s inj l bot,ceiling_at t (shift_inj inj 1) (Nat.succ_lt_succ l)
      (fun i h => Nat.succ_le_succ (bot i (Nat.lt_of_succ_lt_succ h)))]
    exact .inr (add j)
  left
  ext a
  simp only [ceiling,mem_filter,mem_univ,true_and,Nat.add_lt_add_iff_right]
  have no (j : M) : ¬ r m < r j := fun l => ne ⟨j,mem_filter.mpr ⟨mem_univ _,l⟩⟩
  simp [no]


def localState (s : State w r) (m : M) : Single.State (w m) (ceiling s m) (r m) :=
  ⟨s.val m,s.property.bd m,fun _ ha => mem_filter.mpr
    ⟨mem_univ _,fun n lt => s.property.chain m n lt (mem_insert_of_mem ha)⟩,s.property.size m⟩

theorem comparable (inj : Function.Injective r) :
    ComparableEnds (blocks K w r) (blocks K w (fun m => r m + 1)) := by
  intro s t nest m v hv eq
  have add (j : M) : ∃ d, d ∉ s.val j ∧ t.val j = insert d (s.val j) := by
    obtain ⟨d,hd,e⟩ := nest j
    change (t.val j : Set P) = insert d (s.val j : Set P) at e
    exact ⟨d,hd,coe_injective (e.trans (coe_insert _ _).symm)⟩
  change v ∉ s.val m at hv
  change (t.val m : Set P) = insert v (s.val m : Set P) at eq
  have e : t.val m = insert v (s.val m) := coe_injective (eq.trans (coe_insert _ _).symm)
  constructor
  · intro i ne
    change lawOn K (left t m) false i ≤ lawOn K (left s m) false i
    rw [left_eq,left_eq]
    exact last_compare (s.property.bd m).lower (prior_low t m)
      (prior_sub s m) (prior_sub t m) (prior_ext inj add m) hv e i ne
  have hx : w m ∈ ceiling s m := mem_filter.mpr
    ⟨mem_univ _,fun n lt => s.property.chain m n lt (mem_insert_self _ _)⟩
  exact Single.suffix (ceiling_low s m) hx (ceiling_ext inj add m)
    (localState s m) (localState t m) hv e


open Chain

/-- The only remaining marginal identity for a positive probability law
on feasible states is detailed balance. -/
theorem equilibrium_of_balance (inj : Function.Injective r) (base : Fits w r g)
    (loose : SharpPoset.Commute.Loose (Set.range w)) (spaced : ∀ i j, r i + 1 ≠ r j)
    (p : State w r → K) (pos : ∀ s, 0 < p s) (total : ∑ s, p s = 1)
    (db : ∀ s t, p s * rates step (intensity (blocks K w r)) s t =
      p t * rates step (intensity (blocks K w r)) t s) :
    Equilibrium step (intensity (blocks K w r)) p := by
  refine ⟨?_,pos,total,db,connected inj base loose spaced⟩
  intro x i
  exact mul_nonneg ((blocks K w r).pn x i.1 i.2.1) ((blocks K w r).qn x i.1 i.2.2)

/-- Coupling of the two block laws once their equilibria are identified. -/
theorem couple (inj : Function.Injective r) (ord : Ordered w r)
    (p : State w r → K) (z : State w (fun m => r m + 1) → K)
    (lower : Equilibrium step (intensity (blocks K w r)) p)
    (upper : Equilibrium step (intensity (blocks K w (fun m => r m + 1))) z) :
    ∃ π : State w r → State w (fun m => r m + 1) → K,
      (∀ x y, 0 ≤ π x y) ∧ (∀ x, ∑ y, π x y = p x) ∧ (∀ y, ∑ x, π x y = z y) ∧
      (∀ x y, 0 < π x y → ∀ m, x.val m ⊆ y.val m) := by
  have nonempty {X : Type} [Fintype X] (a : X → K) (h : ∑ x, a x = 1) : Nonempty X := by
    by_contra! he
    simp at h
  let _ := nonempty p lower.total
  let _ := nonempty z upper.total
  obtain ⟨π,nn,row,col,supp⟩ := block_coupling (blocks K w r)
    (blocks K w (fun m => r m + 1)) p z lower upper (start inj ord) (comparable inj)
  refine ⟨π,nn,row,col,?_⟩
  intro x y h m c hc
  obtain ⟨d,_,eq⟩ := supp x y h m
  change (y.val m : Set P) = insert d (x.val m : Set P) at eq
  change c ∈ (y.val m : Set P)
  rw [eq]
  exact Set.mem_insert_of_mem _ hc

end
end SharpPoset.Multi
