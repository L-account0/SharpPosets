module

public import Nesting
public import Factor

@[expose] public section

/-! Single-mark block states inside a common ambient order. The active
letters form a lower set, allowing comparison with a maximal addition. -/
namespace SharpPoset.Single
open Finset Nesting
open scoped Classical
noncomputable section
variable {P : Type} [PartialOrder P] [Fintype P] {x a b : P} {A B U : Finset P} {n : ℕ}

abbrev State (x : P) (U : Finset P) (n : ℕ) :=
  {A : Finset P // Boundary x A ∧ A ⊆ U ∧ A.card = n}

def tail (x : P) (U A : Finset P) := U \ insert x A

omit [PartialOrder P] [Fintype P] in
theorem tail_mem (c : P) :
    c ∈ tail x U A ↔ c ∈ U ∧ c ≠ x ∧ c ∉ A := by
  simp [tail]

omit [Fintype P] in
theorem before (h : Boundary x A) : Before x (A : Set P) := by
  refine ⟨fun v hv l => h.fresh (h.lower v hv x l),?_,h.lower⟩
  intro v lt
  exact (mem_insert.mp (h.next x (mem_insert_self _ _) v lt.le)).resolve_left lt.ne

omit [Fintype P] in
theorem boundary_of (h : Before x (A : Set P)) : Boundary x A := by
  exact ⟨h.lower,lower_insert h.lower x h.contains,fun hx => h.earlier x hx le_rfl⟩

omit [Fintype P] in
theorem diff_free (h : Boundary x A) (g : Boundary x B)
    (ha : a ∈ A) (hn : a ∉ B) : Unrelated a x := by
  have l := (before h).earlier a ha
  exact ⟨fun le => hn ((before g).contains a (lt_of_le_of_ne le (fun e => l e.ge))),l⟩

omit [Fintype P] in
theorem different (h : Boundary x A) (g : Boundary x B)
    (ha : a ∈ A \ B) (hb : b ∈ B \ A) : Accept x a b := by
  obtain ⟨a₁,a₂⟩ := mem_sdiff.mp ha
  obtain ⟨b₁,b₂⟩ := mem_sdiff.mp hb
  have f := diff_free g h b₁ b₂
  exact ⟨diff_free h g a₁ a₂,⟨f.2,f.1⟩,fun l => a₂ (g.lower b b₁ a l),
    fun l => b₂ (h.lower a a₁ b l)⟩

def replace (A : Finset P) (a b : P) := insert b (A.erase a)

structure LegalSwap (x : P) (U A : Finset P) (a b : P) : Prop where
  last : Last (A : Set P) (some a)
  first : Nesting.First x (A : Set P) (some b)
  active : b ∈ U
  accept : Accept x a b

omit [Fintype P] in
theorem swap_lower (h : Boundary x A) (ok : LegalSwap x U A a b) :
    Lower (replace A a b) := by
  have low : Lower (A.erase a) := by
    intro v hv u le
    obtain ⟨ne,mem⟩ := mem_erase.mp hv
    refine mem_erase.mpr ⟨?_,h.lower v mem u le⟩
    rintro rfl
    exact ok.last.2 v mem (lt_of_le_of_ne le ne.symm)
  apply lower_insert low
  intro u lt
  refine mem_erase.mpr ⟨fun e => ok.accept.2.2.1 (e ▸ lt.le),?_⟩
  exact (ok.first.2.2 u lt).resolve_right (fun e => ok.accept.2.1.1 (e ▸ lt.le))

omit [Fintype P] in
theorem swap_boundary (h : Boundary x A) (ok : LegalSwap x U A a b) :
    Boundary x (replace A a b) := by
  have low := swap_lower h ok
  refine ⟨low,lower_insert low x ?_,?_⟩
  · intro u lt
    exact mem_insert_of_mem (mem_erase.mpr
      ⟨fun e => ok.accept.1.1 (e ▸ lt.le),(before h).contains _ lt⟩)
  intro hx
  rcases mem_insert.mp hx with e | mem
  · exact ok.first.2.1 e.symm
  exact h.fresh (mem_of_mem_erase mem)

omit [Fintype P] in
theorem swap_state (s : State x U n) (ok : LegalSwap x U s.val a b) :
    Boundary x (replace s.val a b) ∧ replace s.val a b ⊆ U ∧
      (replace s.val a b).card = n := by
  refine ⟨swap_boundary s.property.1 ok,insert_subset ok.active
    (Subset.trans (erase_subset _ _) s.property.2.1),?_⟩
  have ha : a ∈ s.val := ok.last.1
  have hb : b ∉ s.val.erase a := fun h => ok.first.1 (mem_of_mem_erase h)
  have pos := card_pos.mpr (show s.val.Nonempty from ⟨a,ha⟩)
  rw [replace,card_insert_of_notMem hb,card_erase_of_mem ha,s.property.2.2]
  have := s.property.2.2
  omega

omit [Fintype P] in
theorem missing (s t : State x U n) (ne : s ≠ t) : (s.val \ t.val).Nonempty := by
  by_contra h
  apply ne
  apply Subtype.ext
  apply eq_of_subset_of_card_le _ (s.property.2.2.trans t.property.2.2.symm).ge
  intro c hc
  by_contra hn
  exact h ⟨c,mem_sdiff.mpr ⟨hc,hn⟩⟩

theorem closer (s t : State x U n) (ne : s ≠ t) :
    ∃ a b, LegalSwap x U s.val a b ∧
      (replace s.val a b \ t.val).card < (s.val \ t.val).card := by
  obtain ⟨a,ha,hi⟩ := exists_max_image _ (fun v : P => (preds v).card) (missing s t ne)
  obtain ⟨b,hb,lo⟩ := exists_min_image _ (fun v : P => (preds v).card) (missing t s ne.symm)
  obtain ⟨aa,at'⟩ := mem_sdiff.mp ha
  obtain ⟨bt,bs⟩ := mem_sdiff.mp hb
  refine ⟨a,b,⟨⟨aa,?_⟩,⟨bs,fun e => t.property.1.fresh (e ▸ bt),?_⟩,
    t.property.2.1 bt,different s.property.1 t.property.1 ha hb⟩,?_⟩
  · intro c hc lt
    exact (pred_increase lt).not_ge (hi c (mem_sdiff.mpr
      ⟨hc,fun h => at' (t.property.1.lower c h a lt.le)⟩))
  · intro c lt
    left
    by_contra hn
    exact (pred_increase lt).not_ge (lo c (mem_sdiff.mpr
      ⟨t.property.1.lower b bt c lt.le,hn⟩))
  · apply card_lt_card
    refine ⟨?_,fun sub => ?_⟩
    · intro c hc
      obtain ⟨h,h'⟩ := mem_sdiff.mp hc
      exact mem_sdiff.mpr ⟨mem_of_mem_erase ((mem_insert.mp h).resolve_left
        (fun e => h' (e.symm ▸ bt))),h'⟩
    · exact notMem_erase _ _ ((mem_insert.mp (mem_sdiff.mp (sub ha)).1).resolve_left
        (fun e => at' (e.symm ▸ bt)))

theorem reach (D : State x U n → Prop)
    (closed : ∀ s t a b, D s → LegalSwap x U s.val a b → t.val = replace s.val a b → D t)
    (s t : State x U n) (hs : D s) : D t := by
  by_cases e : s = t
  · exact e ▸ hs
  obtain ⟨a,b,h,lt⟩ := closer s t e
  let u : State x U n := ⟨_,swap_state s h⟩
  exact reach D closed u t (closed s u a b hs h rfl)
termination_by (s.val \ t.val).card
decreasing_by exact lt

theorem connected {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (R : State x U n → State x U n → K)
    (pos : ∀ s t a b, LegalSwap x U s.val a b → t.val = replace s.val a b → 0 < R s t) :
    Chain.Connected R := by
  rintro D ⟨s,hs⟩ closed t
  exact reach D (fun u v a b hu h e => closed u v hu (pos u v a b h e)) s t hs

omit [Fintype P] in
theorem reverse (s : State x U n) (h : LegalSwap x U s.val a b) :
    LegalSwap x U (replace s.val a b) b a := by
  have ha : a ∈ s.val := h.last.1
  have hb : b ∉ s.val := h.first.1
  have ne : a ≠ b := fun e => hb (e ▸ ha)
  refine ⟨⟨mem_insert_self _ _,?_⟩,⟨?_,fun e => s.property.1.fresh (e ▸ ha),?_⟩,
    s.property.2.1 ha,⟨⟨h.accept.2.1.2,h.accept.2.1.1⟩,
      ⟨h.accept.1.2,h.accept.1.1⟩,h.accept.2.2.2,h.accept.2.2.1⟩⟩
  · intro c hc lt
    have cm := mem_of_mem_erase ((mem_insert.mp hc).resolve_left lt.ne.symm)
    exact hb (s.property.1.lower c cm b lt.le)
  · simp [replace,ne]
  · intro c lt
    exact Or.inl (mem_insert_of_mem (mem_erase.mpr
      ⟨lt.ne,s.property.1.lower a ha c lt.le⟩))

omit [Fintype P] in
theorem cores (h : LegalSwap x U A a b) :
    (replace A a b).erase b = A.erase a ∧
    (tail x U (replace A a b)).erase a = (tail x U A).erase b ∧
    replace (replace A a b) b a = A := by
  have ha : a ∈ A := h.last.1
  have hb : b ∉ A := h.first.1
  have e : (replace A a b).erase b = A.erase a :=
    erase_insert (fun m => hb (mem_of_mem_erase m))
  refine ⟨e,?_,?_⟩
  · ext c
    simp only [mem_erase,tail_mem,replace,mem_insert]
    grind
  · exact (congrArg (insert a) e).trans (insert_erase ha)

/- Local detailed balance for endpoint probabilities expressed as ratios
of extension counts. The common normalising factor cancels. -/
omit [Fintype P] in
theorem exchange_balance {K : Type} [Field K] (e : Finset P → K)
    (nz : ∀ S, e S ≠ 0) (h : LegalSwap x U A a b) :
    e A * e (tail x U A) *
      (e (A.erase a) / e A * (e ((tail x U A).erase b) / e (tail x U A))) =
    e (replace A a b) * e (tail x U (replace A a b)) *
      (e ((replace A a b).erase b) / e (replace A a b) *
        (e ((tail x U (replace A a b)).erase a) / e (tail x U (replace A a b)))) := by
  rw [(cores h).1,(cores h).2.1]
  rw [mul_mul_mul_comm (e A),mul_div_cancel₀ _ (nz _),mul_div_cancel₀ _ (nz _),
    mul_mul_mul_comm (e (replace A a b)),mul_div_cancel₀ _ (nz _),mul_div_cancel₀ _ (nz _)]

end
end SharpPoset.Single
