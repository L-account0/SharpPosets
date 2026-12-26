module

public import Kernel

@[expose] public section

/-! Transfer shuffle comparisons to nested one-mark blocks. -/
namespace SharpPoset.Single
open Finset Nesting
open scoped Classical
noncomputable section
variable {P Q K : Type} [PartialOrder P] [PartialOrder Q]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {A B U V : Finset P} {x a d v : P} {n : ℕ} {b : Bool}

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem endpoint_change [Fintype P] [Fintype Q] (e : P ≃ Q)
    (m : StrictMono e) (r : StrictMono e.symm) (a : P) (b : Bool) :
    endpoint K (e a) b = endpoint K a b := by
  let w := relabelEquiv e m r
  have h : Fintype.card (Extreme (e a) b) = Fintype.card (Extreme a b) := by
    apply Fintype.card_congr
    refine Equiv.subtypeEquiv w ?_
    intro f
    constructor
    · exact fun h u => h (e u)
    · intro h u
      obtain ⟨z,rfl⟩ := e.surjective u
      exact h z
  unfold endpoint
  rw [h,Fintype.card_congr w]

def mass (K : Type) [Field K] (A : Finset P) (b : Bool) (i : Option P) :=
  (A.card : K) * lawOn K A b i

theorem mass_nn (A : Finset P) (b : Bool) (i : Option P) : 0 ≤ mass K A b i :=
  mul_nonneg (Nat.cast_nonneg _) (law_nn _ _ _)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem mass_none (A : Finset P) (b : Bool) : mass K A b none = 0 := by
  by_cases h : A = ∅ <;> simp [mass,lawOn,h]

attribute [-instance] Subtype.instDecidableEq in
theorem shuffle (hd : d ∈ A) (h : Allowed (⟨d,hd⟩ : ↥A) b) (ha : a ∈ A.erase d) :
    mass K A b (some a) ≤ mass K (A.erase d) b (some a) ∧
    mass K (A.erase d) (!b) (some a) ≤ mass K A (!b) (some a) := by
  let e := eraseEquiv hd
  let u : ↥(A.erase d) := ⟨a,ha⟩
  let w := e u
  have change' (z : Bool) : mass K (A.erase d) z (some a) =
      (Fintype.card (Without (⟨d,hd⟩ : ↥A)) : K) * endpoint K w z := by
    rw [← Fintype.card_congr e,Fintype.card_coe,
      endpoint_change e (fun _ _ l => l) (fun _ _ l => l) u z]
    simp only [mass,lawOn,dite_eq_left ha,u]
  have orig (z : Bool) : mass K A z (some a) =
      (Fintype.card ↥A : K) * endpoint K w.val z := by
    rw [Fintype.card_coe]
    simp only [mass,lawOn,dite_eq_left (mem_of_mem_erase ha)]
    rfl
  rw [change',change',orig,orig]
  cases b
  · obtain ⟨l,r⟩ := maximal_endpoints h w
    exact ⟨scaled_le _ _ _ r,scaled_le _ _ _ l⟩
  · obtain ⟨l,r⟩ := minimal_endpoints h w
    exact ⟨scaled_le _ _ _ l,scaled_le _ _ _ r⟩

theorem shrink_mass (hd : d ∈ A) (h : Allowed (⟨d,hd⟩ : ↥A) b)
    (i : Option P) (ne : i ≠ some d) : mass K A b i ≤ mass K (A.erase d) b i := by
  cases i with
  | none => rw [mass_none,mass_none]
  | some a =>
    by_cases ha : a ∈ A
    · exact (shuffle hd h (mem_erase.mpr ⟨fun e => ne (congrArg some e),ha⟩)).1
    · simp only [mass,lawOn,dite_eq_right ha,mul_zero]
      exact mass_nn (K := K) (A.erase d) b (some a)

theorem grow_mass (hd : d ∈ A) (h : Allowed (⟨d,hd⟩ : ↥A) b)
    (i : Option P) : mass K (A.erase d) (!b) i ≤ mass K A (!b) i := by
  cases i with
  | none => rw [mass_none,mass_none]
  | some a =>
    by_cases ha : a ∈ A.erase d
    · exact (shuffle hd h ha).2
    · simp only [mass,lawOn,dite_eq_right ha,mul_zero]
      exact mass_nn (K := K) A (!b) (some a)

theorem unscale (le : B.card ≤ A.card) (i : Option P)
    (h : mass K A b i ≤ mass K B b i) : lawOn K A b i ≤ lawOn K B b i := by
  by_cases z : A.card = 0
  · have e : B.card = 0 := by omega
    rw [card_eq_zero.mp z,card_eq_zero.mp e]
  have pos : (0 : K) < A.card := Nat.cast_pos.mpr (by omega)
  apply le_of_mul_le_mul_left _ pos
  exact h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) (law_nn _ _ _))

theorem shrink_law (hd : d ∈ A) (h : Allowed (⟨d,hd⟩ : ↥A) b)
    (i : Option P) (ne : i ≠ some d) : lawOn K A b i ≤ lawOn K (A.erase d) b i :=
  unscale (card_le_card (erase_subset _ _)) i (shrink_mass hd h i ne)

theorem exchange_first (hv : v ∈ A) (hd : d ∈ B)
    (lo : Allowed (⟨v,hv⟩ : ↥A) true) (hi : Allowed (⟨d,hd⟩ : ↥B) false)
    (e : A.erase v = B.erase d) (i : Option P) (ne : i ≠ some v) :
    lawOn K A true i ≤ lawOn K B true i := by
  have eq := congrArg Finset.card e
  rw [card_erase_of_mem hv,card_erase_of_mem hd] at eq
  have := card_pos.mpr (show A.Nonempty from ⟨v,hv⟩)
  have := card_pos.mpr (show B.Nonempty from ⟨d,hd⟩)
  apply unscale (by omega)
  have l := shrink_mass (K := K) hv lo i ne
  rw [e] at l
  exact l.trans (grow_mass hd hi i)

theorem suffix (low : Lower U) (hx : x ∈ U) (extn : V = U ∨ ∃ d, d ∉ U ∧ V = insert d U)
    (s : State x U n) (t : State x V (n+1)) (hv : v ∉ s.val)
    (e : t.val = insert v s.val) (i : Option P) (ne : i ≠ some v) :
    lawOn K (tail x U s.val) true i ≤ lawOn K (tail x V t.val) true i := by
  have vt : v ∈ t.val := e.symm ▸ mem_insert_self _ _
  have vv := t.property.2.1 vt
  have vx : v ≠ x := fun eq => t.property.1.fresh (eq ▸ vt)
  by_cases vu : v ∈ U
  · have hit : v ∈ tail x U s.val := (tail_mem _).mpr ⟨vu,vx,hv⟩
    have lo : Allowed (⟨v,hit⟩ : ↥(tail x U s.val)) true := by
      intro u lt
      have ut := t.property.1.lower v vt u.val (show u.val < v from lt).le
      rw [e] at ut
      exact ((tail_mem _).mp u.property).2.2
        ((mem_insert.mp ut).resolve_left (show u.val < v from lt).ne)
    rcases extn with rfl | ⟨d,du,rfl⟩
    · have eq : tail x V t.val = (tail x V s.val).erase v := by
        ext a
        simp only [tail_mem,mem_erase,e,mem_insert]
        grind
      rw [eq]
      exact shrink_law hit lo i ne
    · have dx : d ≠ x := fun h => du (h.symm ▸ hx)
      have dv : d ≠ v := fun h => du (h.symm ▸ vu)
      have ds : d ∉ s.val := fun h => du (s.property.2.1 h)
      have hd : d ∈ tail x (insert d U) t.val :=
        (tail_mem _).mpr ⟨mem_insert_self _ _,dx,by simp [e,dv,ds]⟩
      have hi : Allowed (⟨d,hd⟩ : ↥(tail x (insert d U) t.val)) false := by
        intro u lt
        have l : d < u.val := lt
        have mem := (mem_insert.mp ((tail_mem _).mp u.property).1).resolve_left l.ne.symm
        exact du (low u.val mem d l.le)
      refine exchange_first hit hd lo hi ?_ i ne
      ext a
      simp only [mem_erase,tail_mem,e,mem_insert]
      grind
  · rcases extn with rfl | ⟨d,du,rfl⟩
    · exact (vu vv).elim
    have eq := (mem_insert.mp vv).resolve_right vu
    subst d
    have same : tail x (insert v U) t.val = tail x U s.val := by
      ext a
      simp only [tail_mem,e,mem_insert]
      grind
    rw [same]

variable [Fintype P]

theorem comparable (low : Lower U) (upper : Lower V) (hx : x ∈ U)
    (extn : V = U ∨ ∃ d, d ∉ U ∧ V = insert d U) :
    ComparableEnds (blocks K x n low) (blocks K x (n+1) upper) := by
  intro s t _ m v hv eq
  change v ∉ s.val at hv
  change (t.val : Set P) = insert v (s.val : Set P) at eq
  have e : t.val = insert v s.val := coe_injective (eq.trans (coe_insert _ _).symm)
  refine ⟨?_,suffix low hx extn s t hv e⟩
  intro i ne
  have vt : v ∈ t.val := e.symm ▸ mem_insert_self _ _
  have hi : Allowed (⟨v,vt⟩ : ↥t.val) false := by
    intro u lt
    have l : v < u.val := lt
    have mem := (congrArg (fun S : Finset P => u.val ∈ S) e).mp u.property
    exact hv (s.property.1.lower u.val ((mem_insert.mp mem).resolve_left l.ne.symm) v l.le)
  have h := shrink_law (K := K) vt hi i ne
  have del : t.val.erase v = s.val := by rw [e,erase_insert hv]
  rw [del] at h
  exact h

/-- Nested one-mark prefixes at adjacent sizes, on the same active
order or after a single maximal addition. -/
theorem adjacent_prefix (low : Lower U) (upper : Lower V) (hx : x ∈ U)
    (extn : V = U ∨ ∃ d, d ∉ U ∧ V = insert d U)
    [Nonempty (State x U n)] [Nonempty (State x V (n+1))] :
    ∃ π : State x U n → State x V (n+1) → K,
      (∀ s t, 0 ≤ π s t) ∧ (∀ s, ∑ t, π s t = stationary K s) ∧
      (∀ t, ∑ s, π s t = stationary K t) ∧
      (∀ s t, 0 < π s t → s.val ⊆ t.val) := by
  have incl : U ⊆ V := by
    rcases extn with rfl | ⟨d,_,rfl⟩
    · exact Subset.rfl
    · exact subset_insert _ _
  exact couple low incl upper (comparable low upper hx extn)


/-- Compare block statistics under the two actual stationary measures.
The pointwise inequality is needed only on nested pairs. -/
theorem average (low : Lower U) (upper : Lower V) (hx : x ∈ U)
    (extn : V = U ∨ ∃ d, d ∉ U ∧ V = insert d U)
    [Nonempty (State x U n)] [Nonempty (State x V (n+1))]
    (f : State x U n → K) (g : State x V (n+1) → K)
    (h : ∀ s t, s.val ⊆ t.val → f s ≤ g t) :
    ∑ s, stationary K s * f s ≤ ∑ t, stationary K t * g t := by
  obtain ⟨π,nn,row,col,nest⟩ := adjacent_prefix (K := K) (n := n) low upper hx extn
  simp only [← row,← col,sum_mul]
  rw [sum_comm]
  refine sum_le_sum fun t _ => sum_le_sum fun s _ => ?_
  rcases (nn s t).eq_or_lt with e | p
  · rw [← e,zero_mul,zero_mul]
  · exact mul_le_mul_of_nonneg_left (h s t (nest s t p)) p.le


theorem word_boundary (x : P) (f : Word P) : Boundary x (earlier f x) := by
  apply boundary_of
  have mem (a : P) : a ∈ (earlier f x : Set P) ↔ pos f a < pos f x := by
    exact mem_filter.trans (and_iff_right (mem_univ _))
  constructor
  · intro a ha le
    rcases le.eq_or_lt with rfl | lt
    · exact lt_irrefl _ ((mem _).mp ha)
    · exact (pos_lt f lt).asymm ((mem _).mp ha)
  · exact fun a lt => (mem a).mpr (pos_lt f lt)
  · intro a ha u le
    rcases le.eq_or_lt with rfl | lt
    · exact ha
    · exact (mem u).mpr ((pos_lt f lt).trans ((mem a).mp ha))

abbrev Slice (x : P) (n : ℕ) := {f : Word P // pos f x = n}

def project (f : Slice x n) : State x univ n :=
  ⟨earlier f.val x,word_boundary x f.val,subset_univ _,(earlier_card _ _).trans f.property⟩

def projectEquiv (s : State x univ n) :
    {f : Slice x n // project f = s} ≃ Fiber x s.val where
  toFun f := ⟨f.val.val,congrArg Subtype.val f.property⟩
  invFun g := ⟨⟨g.val,(middle_pos g).trans s.property.2.2⟩,Subtype.ext g.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem project_count (s : State x univ n) :
    (Fintype.card {f : Slice x n // project f = s} : K) = weight K s := by
  have e : tail x univ s.val = rest x s.val := by
    ext a
    simp [tail,rest]
  rw [Fintype.card_congr ((projectEquiv s).trans (splitEquiv s.property.1)),
    Fintype.card_prod,Nat.cast_mul,weight,e]
  rfl


omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem project_sum (g : State x univ n → K) :
    ∑ f : Slice x n, g (project f) = ∑ s, weight K s * g s := by
  calc
    _ = ∑ f : Slice x n, ∑ s, if project f = s then g s else 0 := by simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro s _
      rw [← project_count,Fintype.card_subtype,← sum_filter,sum_const,nsmul_eq_mul]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem projected_law (g : State x univ n → K) :
    (∑ f : Slice x n, g (project f)) / Fintype.card (Slice x n) =
      ∑ s, stationary K s * g s := by
  have sz := project_sum (x := x) (n := n) (fun _ => (1 : K))
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at sz
  rw [project_sum,sz]
  simp only [stationary,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro s _
  ring

end
end SharpPoset.Single
