module

public import Endpoints

@[expose] public section

/-! Single marked rank. Null proposals and failed exchanges stay put. -/
namespace SharpPoset.Single
open Finset Nesting Chain
open scoped Classical
noncomputable section
variable {P K : Type} [PartialOrder P] [Fintype P]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {A U : Finset P} {x a c : P} {n : ℕ} {b : Bool}

def lawOn (K : Type) [Field K] (A : Finset P) (b : Bool) : Option P → K
  | none => if A = ∅ then 1 else 0
  | some v => if h : v ∈ A then endpoint K (⟨v,h⟩ : ↥A) b else 0

omit [Fintype P] in
theorem law_nn (A : Finset P) (b : Bool) (v : Option P) : 0 ≤ lawOn K A b v := by
  cases v <;> simp only [lawOn] <;> split
  · exact zero_le_one
  · exact le_rfl
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · exact le_rfl

omit [Fintype P] in
theorem law_hit (h : 0 < lawOn K A b (some a)) :
    ∃ ha : a ∈ A, Allowed (⟨a,ha⟩ : ↥A) b := by
  simp only [lawOn] at h
  split at h
  · exact ⟨_,(endpoint_pos _).mp h⟩
  · exact (lt_irrefl _ h).elim

theorem law_sum (A : Finset P) (b : Bool) : ∑ v, lawOn K A b v = 1 := by
  by_cases e : A = ∅
  · subst A
    rw [sum_eq_single none]
    · simp [lawOn]
    · rintro (_|a) _ h <;> simp_all [lawOn]
    · simp
  have : Nonempty ↥A := nonempty_coe_sort.mpr (nonempty_iff_ne_empty.mpr e)
  rw [← sum_subset (subset_univ (A.image some)) ?_,sum_image (by
    intro i _ j _ h
    exact Option.some.inj h)]
  · rw [sum_subtype A (p := fun i => i ∈ A) (fun _ => Iff.rfl) (fun i => lawOn K A b (some i))]
    refine Eq.trans (sum_congr rfl ?_) (endpoint_sum (P := ↥A) (K := K) b)
    intro a _
    simp [lawOn,a.property]
  · rintro (_|a) _ h
    · simp [lawOn,e]
    · simp at h
      simp [lawOn,h]

def step (s : State x U n) : Proposal Unit P → State x U n
  | (_,some a,some c) => if h : LegalSwap x U s.val a c then ⟨_,swap_state s h⟩ else s
  | _ => s

omit [Fintype P] in
theorem last_ok (v : Option P) (h : 0 < lawOn K A false v) : Last (A : Set P) v := by
  cases v with
  | none => trivial
  | some a =>
    obtain ⟨ha,l⟩ := law_hit h
    exact ⟨ha,fun u hu => l ⟨u,hu⟩⟩

omit [Fintype P] in
theorem first_ok (low : Lower U) (v : Option P) (h : 0 < lawOn K (tail x U A) true v) :
    Nesting.First x (A : Set P) v := by
  cases v with
  | none => trivial
  | some c =>
    obtain ⟨hc,l⟩ := law_hit h
    obtain ⟨cu,cx,ca⟩ := (tail_mem _).mp hc
    refine ⟨ca,cx,fun u lt => ?_⟩
    by_contra! hn
    exact l ⟨u,(tail_mem _).mpr ⟨low c cu u lt.le,hn.2,hn.1⟩⟩ lt

omit [Fintype P] in
theorem here (low : Lower U) (s : State x U n) (m : Unit) (v w : Option P)
    (hv : 0 < lawOn K s.val false v) (hw : 0 < lawOn K (tail x U s.val) true w) :
    ((step s (m,v,w)).val : Set P) = update x (s.val : Set P) v w := by
  cases v with
  | none => rfl
  | some a =>
    cases w with
    | none => rfl
    | some c =>
      simp only [step,update]
      by_cases ok : Accept x a c
      · have h : LegalSwap x U s.val a c := ⟨last_ok _ hv,first_ok low _ hw,
          ((tail_mem _).mp (law_hit hw).choose).1,ok⟩
        rw [dite_eq_left h,ite_eq_left ok]
        simp [replace,PrefixMoves.move]
      · rw [dite_eq_right (fun h => ok h.accept),ite_eq_right ok]

def blocks (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x : P) (n : ℕ) (low : Lower U) : Blocks (fun _ : Unit => x) (State x U n) K where
  pre s _ := s.val
  valid s _ := before s.property.1
  p s _ := lawOn K s.val false
  q s _ := lawOn K (tail x U s.val) true
  pn _ _ := law_nn _ _
  qn _ _ := law_nn _ _
  pt _ _ := law_sum _ _
  qt _ _ := law_sum _ _
  last _ _ := last_ok
  first _ _ := first_ok low
  step := step
  here := here low
  away _ _ _ _ _ _ _ ne := (ne (Subsingleton.elim _ _)).elim

def weight (K : Type) [Field K] (s : State x U n) :=
  (count s.val : K) * count (tail x U s.val)

def flipPair (P : Type) : Proposal Unit P ≃ Proposal Unit P :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)

variable (low : Lower U)

theorem intensity_eq (s : State x U n) (h : LegalSwap x U s.val a c) :
    intensity (blocks K x n low) s ((),some a,some c) = proposal K h := by
  change lawOn K s.val false (some a) * lawOn K (tail x U s.val) true (some c) = _
  simp only [lawOn,dite_eq_left (show a ∈ s.val from h.last.1),dite_eq_left (tail_hit h),proposal]

theorem back (s t : State x U n) (ne : s ≠ t) (i : Proposal Unit P)
    (e : t = step s i) :
    s = step t (flipPair P i) ∧
    weight K s * intensity (blocks K x n low) s i =
      weight K t * intensity (blocks K x n low) t (flipPair P i) := by
  rcases i with ⟨⟨⟩,_|a,_|c⟩ <;> try exact (ne e.symm).elim
  simp only [step] at e
  split at e
  · rename_i h
    subst t
    let u : State x U n := ⟨_,swap_state s h⟩
    have r : LegalSwap x U u.val c a := reverse s h
    change s = step u ((),some c,some a) ∧
      weight K s * intensity (blocks K x n low) s ((),some a,some c) =
        weight K u * intensity (blocks K x n low) u ((),some c,some a)
    constructor
    · simp only [step,dite_eq_left r]
      exact Subtype.ext (cores h).2.2.symm
    · rw [intensity_eq low s h,intensity_eq low u r]
      exact proposal_balance s h
  · exact (ne e.symm).elim

theorem balance (s t : State x U n) :
    weight K s * rates step (intensity (blocks K x n low)) s t =
    weight K t * rates step (intensity (blocks K x n low)) t s := by
  by_cases ne : s = t
  · subst t; rfl
  unfold rates
  rw [mul_sum,mul_sum]
  apply Fintype.sum_equiv (flipPair P)
  intro i
  unfold jump
  by_cases e : t = step s i
  · obtain ⟨r,h⟩ := back (K := K) low s t ne i e
    rw [ite_eq_left e,ite_eq_left r,h]
  · have hn : s ≠ step t (flipPair P i) :=
      fun r => e (back (K := K) low t s (Ne.symm ne) _ r).1
    rw [ite_eq_right e,ite_eq_right hn,mul_zero,mul_zero]

theorem intensity_nn (s : State x U n) (i : Proposal Unit P) :
    0 ≤ intensity (blocks K x n low) s i :=
  mul_nonneg ((blocks K x n low).pn _ _ _) ((blocks K x n low).qn _ _ _)

theorem kernel_connected : Connected (rates step (intensity (blocks K x n low))) := by
  apply connected
  intro s t a c h eq
  let i : Proposal Unit P := ((),some a,some c)
  have hit : t = step s i := by
    simp only [i,step,dite_eq_left h]
    exact Subtype.ext eq
  apply sum_pos' (fun j _ => jump_nn (intensity_nn low s j) _ _)
  refine ⟨i,mem_univ _,?_⟩
  rw [jump,ite_eq_left hit]
  unfold i
  rw [intensity_eq low s h]
  exact proposal_pos h

omit [Fintype P] in
theorem weight_pos (s : State x U n) : 0 < weight K s :=
  mul_pos (count_pos _) (count_pos _)

def stationary (K : Type) [Field K] (s : State x U n) :=
  weight K s / ∑ t : State x U n, weight K t

theorem equilibrium [Nonempty (State x U n)] :
    Equilibrium step (intensity (blocks K x n low)) (stationary K) := by
  have pos : 0 < ∑ t : State x U n, weight K t :=
    sum_pos (fun _ _ => weight_pos _) univ_nonempty
  refine ⟨intensity_nn low,fun s => div_pos (weight_pos s) pos,?_,?_,kernel_connected low⟩
  · simp only [stationary,div_eq_mul_inv,← sum_mul]
    exact mul_inv_cancel₀ pos.ne'
  · intro s t
    rw [stationary,stationary,div_mul_eq_mul_div,div_mul_eq_mul_div,balance low]


/-- Grow any lower prefix by one minimal missing letter from an upper
witness. The two witnesses need not be nested in advance. -/
theorem start {V : Finset P} (incl : U ⊆ V) (upper : Lower V)
    [Nonempty (State x U n)] [Nonempty (State x V (n+1))] :
    ∃ s t, Nested (blocks K x n low) (blocks K x (n+1) upper) s t := by
  obtain ⟨s⟩ := ‹Nonempty (State x U n)›
  obtain ⟨t⟩ := ‹Nonempty (State x V (n+1))›
  have ne : (t.val \ s.val).Nonempty := by
    by_contra hn
    have sub : t.val ⊆ s.val := by
      intro a ha
      by_contra h
      exact hn ⟨a,mem_sdiff.mpr ⟨ha,h⟩⟩
    have le := card_le_card sub
    rw [s.property.2.2,t.property.2.2] at le
    omega
  obtain ⟨a,ha,minimal⟩ := exists_min_image _ (fun v : P => (preds v).card) ne
  obtain ⟨at',as'⟩ := mem_sdiff.mp ha
  have lo : Lower (insert a s.val) := by
    apply lower_insert s.property.1.lower
    intro v lt
    by_contra hn
    exact (pred_increase lt).not_ge (minimal v (mem_sdiff.mpr
      ⟨t.property.1.lower a at' v lt.le,hn⟩))
  have bd : Boundary x (insert a s.val) := by
    refine ⟨lo,lower_insert lo x (fun v lt =>
      mem_insert_of_mem ((before s.property.1).contains v lt)),?_⟩
    intro hx
    exact (mem_insert.mp hx).elim (fun e => t.property.1.fresh (e.symm ▸ at'))
      s.property.1.fresh
  have sub := insert_subset (t.property.2.1 at') (Subset.trans s.property.2.1 incl)
  refine ⟨s,⟨insert a s.val,bd,sub,by rw [card_insert_of_notMem as',s.property.2.2]⟩,
    fun _ => ⟨a,as',?_⟩⟩
  exact coe_insert _ _

theorem couple {V : Finset P} (incl : U ⊆ V) (upper : Lower V)
    [Nonempty (State x U n)] [Nonempty (State x V (n+1))]
    (ends : ComparableEnds (blocks K x n low) (blocks K x (n+1) upper)) :
    ∃ π : State x U n → State x V (n+1) → K,
      (∀ s t, 0 ≤ π s t) ∧ (∀ s, ∑ t, π s t = stationary K s) ∧
      (∀ t, ∑ s, π s t = stationary K t) ∧
      (∀ s t, 0 < π s t → s.val ⊆ t.val) := by
  obtain ⟨π,nn,row,col,nest⟩ := block_coupling _ _ _ _
    (equilibrium low) (equilibrium upper) (start low incl upper) ends
  refine ⟨π,nn,row,col,?_⟩
  intro s t h a ha
  obtain ⟨v,_,eq⟩ := nest s t h ()
  change (t.val : Set P) = insert v (s.val : Set P) at eq
  change a ∈ (t.val : Set P)
  rw [eq]
  exact Set.mem_insert_of_mem _ ha

end
end SharpPoset.Single
