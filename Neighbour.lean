module

public import LastLetter

@[expose] public section

/-! Adjacent-letter events on a fixed reverse rank. True selects the
right neighbour (first of the suffix), false the left neighbour. -/
namespace SharpPoset.Single
open Finset
open scoped Classical
noncomputable section
variable {P K : Type} [PartialOrder P] [Fintype P] [Field K] [LinearOrder K]
  [IsStrictOrderedRing K] {x a d : P} {B : Finset P} {b : Bool} {r n : ℕ}

def Near (x a : P) (b : Bool) (w : Word P) :=
  if b then pos w a = pos w x + 1 else pos w a + 1 = pos w x

def side (x : P) (U B : Finset P) (b : Bool) :=
  if b then tail x U B else B

theorem near_mem (w : Fiber x B) (h : Near x a b w.val) :
    a ∈ side x univ B b := by
  have mem : a ∈ B ↔ pos w.val a < pos w.val x := by
    conv => lhs; rw [← w.property]
    exact mem_filter.trans (and_iff_right (mem_univ _))
  cases b
  · change pos w.val a + 1 = pos w.val x at h
    exact mem.mpr (by omega)
  · change pos w.val a = pos w.val x + 1 at h
    exact (tail_mem _).mpr ⟨mem_univ _,fun e => by subst a; omega,
      fun ha => by have := mem.mp ha; omega⟩

attribute [-instance] Subtype.instDecidableEq in
def leftEvent (h : Boundary x B) (ha : a ∈ B) :
    {w : Fiber x B // Near x a false w.val} ≃
    Extreme (⟨a,ha⟩ : ↥B) false × Word ↥(rest x B) := by
  let u : ↥B := ⟨a,ha⟩
  let E := fun w : Word ↥B =>
    ∀ z, if false = true then pos w u ≤ pos w z else pos w z ≤ pos w u
  let e : {p : Word ↥B × Word ↥(rest x B) // E p.1} ≃ Extreme u false × Word ↥(rest x B) :=
    ⟨fun p => (⟨p.val.1,p.property⟩,p.val.2),fun p => ⟨(p.1.val,p.2),p.1.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  refine Equiv.trans (Equiv.subtypeEquiv (splitEquiv h) ?_) e
  intro w
  change _ ↔ E (leftWord w)
  unfold E
  rw [at_edge]
  have sz := without_card u
  rw [Fintype.card_coe] at sz
  change pos w.val a + 1 = pos w.val x ↔ pos w.val a = Fintype.card (Without u)
  rw [middle_pos]
  omega

def rightEvent (h : Boundary x B) (ha : a ∈ rest x B) :
    {w : Fiber x B // Near x a true w.val} ≃
    Word ↥B × Extreme (⟨a,ha⟩ : ↥(rest x B)) true := by
  let u : ↥(rest x B) := ⟨a,ha⟩
  let E := fun w : Word ↥(rest x B) =>
    ∀ z, if true = true then pos w u ≤ pos w z else pos w z ≤ pos w u
  let e : {p : Word ↥B × Word ↥(rest x B) // E p.2} ≃ Word ↥B × Extreme u true :=
    ⟨fun p => (p.val.1,⟨p.val.2,p.property⟩),fun p => ⟨(p.1,p.2.val),p.2.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  refine Equiv.trans (Equiv.subtypeEquiv (splitEquiv h) ?_) e
  intro w
  change _ ↔ E (rightWord h w)
  unfold E
  rw [at_edge]
  change pos w.val a = pos w.val x + 1 ↔ pos w.val a - (B.card+1) = 0
  have lt : B.card < pos w.val a := right_pos w u
  rw [middle_pos]
  omega

theorem near_count (s : State x univ n) (a : P) (b : Bool) :
    (Fintype.card {w : Fiber x s.val // Near x a b w.val} : K) =
      weight K s * lawOn K (side x univ s.val b) b (some a) := by
  by_cases ha : a ∈ side x univ s.val b
  · have eq : tail x univ s.val = rest x s.val := by ext; simp [tail,rest]
    rw [weight,eq]
    cases b
    · change a ∈ s.val at ha
      rw [Fintype.card_congr (leftEvent s.property.1 ha),Fintype.card_prod,Nat.cast_mul]
      rw [show side x univ s.val false = s.val from rfl,lawOn,dite_eq_left ha,endpoint]
      have nz : (count s.val : K) ≠ 0 := (count_pos _).ne'
      unfold count at *
      rw [mul_comm (Fintype.card (Word ↥s.val) : K) (Fintype.card (Word ↥(rest x s.val)) : K),mul_assoc,mul_div_cancel₀ _ nz,
        mul_comm]
    · change a ∈ tail x univ s.val at ha
      rw [eq] at ha
      rw [Fintype.card_congr (rightEvent s.property.1 ha),Fintype.card_prod,Nat.cast_mul]
      rw [show side x univ s.val true = rest x s.val from eq,lawOn,dite_eq_left ha,endpoint]
      have nz : (count (rest x s.val) : K) ≠ 0 := (count_pos _).ne'
      unfold count at *
      rw [mul_assoc,mul_div_cancel₀ _ nz]
  · have : IsEmpty {w : Fiber x s.val // Near x a b w.val} :=
      ⟨fun w => ha (near_mem w.val w.property)⟩
    simp [lawOn,ha,Fintype.card_eq_zero]

def nearProb (K : Type) [Field K] (x a : P) (b : Bool) (r : ℕ) :=
  (Fintype.card {w : ReverseSlice x r // Near x a b w.val} : K) / u x r

theorem near_average (a : P) (b : Bool) (sz : n + r = Fintype.card P) :
    nearProb K x a b r = ∑ s : State x univ n,
      stationary K s * lawOn K (side x univ s.val b) b (some a) := by
  let L := forward x r n sz
  let F := fun w : Word P => if Near x a b w then (1 : K) else 0
  have num : (Fintype.card {w : ReverseSlice x r // Near x a b w.val} : K) =
      ∑ w : Slice x n, F w.val := by
    rw [← Equiv.sum_comp L (fun w => F w.val),Fintype.card_subtype]
    change _ = ∑ w : ReverseSlice x r, F w.val
    simp only [F,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have den : (u x r : K) = ∑ s : State x univ n, weight K s := by
    rw [u,Fintype.card_congr L]
    simpa using project_sum (x := x) (n := n) (fun _ => (1 : K))
  rw [nearProb,num,den,split_sum]
  rw [div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro s _
  have h := near_count (K := K) s a b
  rw [Fintype.card_subtype] at h
  simp only [F,← sum_filter,sum_const,nsmul_eq_mul,mul_one,h]
  unfold stationary
  ring

theorem near_image {Q : Type} [PartialOrder Q] [Fintype Q] {f : Q → P}
    {U : Finset P} (h : Inclusion f U) (x a : Q) (b : Bool)
    (sz : n + r = Fintype.card Q) :
    nearProb K x a b r = ∑ s : State (f x) U n,
      stationary K s * lawOn K (side (f x) U s.val b) b (some (f a)) := by
  rw [near_average a b sz]
  apply Fintype.sum_equiv (h.states x n)
  intro s
  rw [h.stationary_image]
  have eq : side (f x) U (h.states x n s).val b =
      (side x univ s.val b).image f := by
    cases b
    · rfl
    · exact (h.tails x s.val).symm
  rw [eq,h.law_image]

set_option maxHeartbeats 800000 in
theorem comparable_neighbours (hd : MaximalLetter d) (x a : Without d)
    (rel : ¬ Free x a) (lo : 0 < u x r) (hi : 0 < u x.val r) :
    nearProb K x.val a.val false r ≤ nearProb K x a false r ∧
    nearProb K x a true r ≤ nearProb K x.val a.val true r := by
  obtain ⟨w⟩ := Fintype.card_pos_iff.mp lo
  obtain ⟨z⟩ := Fintype.card_pos_iff.mp hi
  let m := pos w.val x
  have sz : m + r = Fintype.card (Without d) := w.property
  have big : m+1+r = Fintype.card P := by have := without_card d; omega
  have l : Nonempty (State x.val (univ.erase d) m) :=
    ⟨(deletion hd).send (project (forward x r m sz w))⟩
  have h : Nonempty (State x.val univ (m+1)) := ⟨project (forward x.val r (m+1) big z)⟩
  have both (s : State x.val (univ.erase d) m) (t : State x.val univ (m+1))
      (sub : s.val ⊆ t.val) :
      lawOn K t.val false (some a.val) ≤ lawOn K s.val false (some a.val) ∧
      lawOn K (tail x.val (univ.erase d) s.val) true (some a.val) ≤
        lawOn K (tail x.val univ t.val) true (some a.val) := by
    have sc := s.property.2.2
    have tc := t.property.2.2
    obtain ⟨v,vt,vs⟩ := exists_of_ssubset (show s.val ⊂ t.val from
      ⟨sub,fun rev => by have := card_le_card rev; omega⟩)
    have e := (eq_of_subset_of_card_le (insert_subset vt sub)
      (by rw [card_insert_of_notMem vs,sc,tc])).symm
    have ne : some a.val ≠ some v := by
      intro eq
      have av := Option.some.inj eq
      subst v
      have free := diff_free t.property.1 s.property.1 vt vs
      exact rel ⟨free.1,free.2⟩
    have top : Allowed (⟨v,vt⟩ : ↥t.val) false := by
      intro u lt
      have l' : v < u.val := lt
      have mem := (congrArg (fun S : Finset P => u.val ∈ S) e).mp u.property
      exact vs (s.property.1.lower u.val ((mem_insert.mp mem).resolve_left l'.ne.symm) v l'.le)
    have left := shrink_law (K := K) vt top _ ne
    have del : t.val.erase v = s.val := by rw [e,erase_insert vs]
    rw [del] at left
    exact ⟨left,suffix (deletion hd).lower ((deletion hd).mem x)
      (Or.inr ⟨d,notMem_erase _ _,(insert_erase (mem_univ d)).symm⟩) s t vs e _ ne⟩
  rw [near_average a.val false big,near_image (deletion hd) x a false sz,
    near_average a.val true big,near_image (deletion hd) x a true sz]
  have extn : (univ : Finset P) = univ.erase d ∨
      ∃ v, v ∉ univ.erase d ∧ univ = insert v (univ.erase d) :=
    Or.inr ⟨d,notMem_erase _ _,(insert_erase (mem_univ d)).symm⟩
  constructor
  · have cmp := average (n := m) (deletion hd).lower (all_inclusion P).lower
      ((deletion hd).mem x) extn
      (fun s => -lawOn K (side x.val (univ.erase d) s.val false) false (some a.val))
      (fun t => -lawOn K (side x.val univ t.val false) false (some a.val))
      (fun s t sub => neg_le_neg (both s t sub).1)
    simpa only [mul_neg,sum_neg_distrib,neg_le_neg_iff] using cmp
  · exact average (deletion hd).lower (all_inclusion P).lower ((deletion hd).mem x)
      extn _ _ (fun s t sub => (both s t sub).2)

def blockedProb (K : Type) [Field K] (x a : P) (b : Bool) (r : ℕ) :=
  if Free x a then (0 : K) else nearProb K x a b r

theorem near_unique {w : Word P} {c : P} (h : Near x a b w) (g : Near x c b w) : a = c := by
  apply pos_inj w
  cases b <;> simp [Near] at h g <;> omega

theorem partition_swap (s : ℕ) (hr : 0 < u x r)
    (has : ∀ w : ReverseSlice x r, ∃ a, Near x a b w.val)
    (ev : ∀ w : ReverseSlice x r, Available x s w.val ↔ ∃ a, Free x a ∧ Near x a b w.val) :
    swapProb K x r s + ∑ a, blockedProb K x a b r = 1 := by
  let F := fun a (w : ReverseSlice x r) =>
    if Free x a then (0 : K) else if Near x a b w.val then 1 else 0
  have one (w : ReverseSlice x r) :
      (if Available x s w.val then (1 : K) else 0) + ∑ a, F a w = 1 := by
    obtain ⟨a,ha⟩ := has w
    rw [sum_eq_single a]
    · have e : Available x s w.val ↔ Free x a := by
        rw [ev w]
        exact ⟨fun ⟨c,hc,h⟩ => near_unique h ha ▸ hc,fun h => ⟨a,h,ha⟩⟩
      by_cases f : Free x a <;> simp [F,e,ha,f]
    · intro c _ ne
      have hn : ¬ Near x c b w.val := fun h => ne (near_unique h ha)
      simp [F,hn]
    · simp
  have eq (a : P) : blockedProb K x a b r = (∑ w, F a w) * (u x r : K)⁻¹ := by
    by_cases f : Free x a
    · simp [F,blockedProb,f]
    simp only [blockedProb,ite_eq_right f,nearProb,Fintype.card_subtype,F,← sum_filter,
      sum_const,nsmul_eq_mul,mul_one,div_eq_mul_inv]
  have nz : (u x r : K) ≠ 0 := (Nat.cast_pos.mpr hr).ne'
  simp only [eq,← sum_mul]
  rw [swapProb,div_eq_mul_inv,← add_mul,sum_comm]
  have tot := congrArg (fun G : ReverseSlice x r → K => ∑ w, G w) (funext one)
  simp only [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one,card_univ] at tot
  unfold switches Moves
  rw [Fintype.card_subtype,tot]
  exact mul_inv_cancel₀ nz

theorem blocked_nn (x a : P) (b : Bool) (r : ℕ) : 0 ≤ blockedProb K x a b r := by
  unfold blockedProb nearProb
  split
  · exact le_rfl
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem blocked_compare (hd : MaximalLetter d) (x : Without d)
    (lo : 0 < u x r) (hi : 0 < u x.val r) :
    (∑ a : P, blockedProb K x.val a false r) ≤ ∑ a, blockedProb K x a false r ∧
    (∑ a, blockedProb K x a true r) ≤ ∑ a : P, blockedProb K x.val a true r := by
  have split' (b : Bool) : (∑ a : P, blockedProb K x.val a b r) =
      (∑ a : Without d, blockedProb K x.val a.val b r) + blockedProb K x.val d b r := by
    rw [← sum_erase_add _ _ (mem_univ d)]
    congr 1
    exact sum_subtype (univ.erase d) (p := fun a => a ≠ d) (by simp) _
  have zero : blockedProb K x.val d false r = 0 := by
    unfold blockedProb
    split
    · rfl
    · rename_i nf
      have non : IsEmpty {w : ReverseSlice x.val r // Near x.val d false w.val} := by
        constructor
        rintro ⟨w,hw⟩
        change pos w.val d + 1 = pos w.val x.val at hw
        apply nf
        constructor
        · exact fun le => hd _ (lt_of_le_of_ne le (Ne.symm x.property))
        · intro le
          have := pos_lt w.val (lt_of_le_of_ne le x.property)
          omega
      simp [nearProb,Fintype.card_eq_zero]
  have both (a : Without d) :
      blockedProb K x.val a.val false r ≤ blockedProb K x a false r ∧
      blockedProb K x a true r ≤ blockedProb K x.val a.val true r := by
    have e : Free x.val a.val ↔ Free x a := Iff.rfl
    by_cases f : Free x a
    · simp [blockedProb,e,f]
    · simpa only [blockedProb,e,ite_eq_right f] using comparable_neighbours (K := K) hd x a f lo hi
  rw [split' false,zero,add_zero,split' true]
  exact ⟨sum_le_sum (fun a _ => (both a).1),
    (sum_le_sum (fun a _ => (both a).2)).trans (le_add_of_nonneg_right (blocked_nn _ _ _ _))⟩

theorem left_total (hr : 0 < u x r) (hs : 0 < u x (r+1)) :
    swapProb K x r (r+1) + ∑ a, blockedProb K x a false r = 1 := by
  apply partition_swap _ hr _ left_iff
  intro w
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp hs
  have h := w.property
  have g := v.property
  obtain ⟨a,ha⟩ := at_pos w.val (pos w.val x - 1) (by omega)
  exact ⟨a,show pos w.val a + 1 = pos w.val x by omega⟩

theorem right_total (hr : 0 < r) (hs : 0 < u x (r+1)) :
    swapProb K x (r+1) r + ∑ a, blockedProb K x a true (r+1) = 1 := by
  apply partition_swap _ hs _ right_iff
  intro w
  have h := w.property
  exact at_pos w.val (pos w.val x + 1) (by omega)

theorem swaps (hd : MaximalLetter d) (x : Without d)
    (hr : 0 < u x r) (hs : 0 < u x (r+1)) :
    (0 < u x.val r → swapProb K x r (r+1) ≤ swapProb K x.val r (r+1)) ∧
    swapProb K x.val (r+1) r ≤ swapProb K x (r+1) r := by
  have up := append_positive hd hr
  obtain ⟨w⟩ := Fintype.card_pos_iff.mp hr
  have rp := (reverse_bounds w).1
  constructor
  · intro pos
    have l := (blocked_compare (K := K) hd x hr pos).1
    linarith only [l,left_total (K := K) hr hs,left_total (K := K) pos up]
  · have g := (blocked_compare (K := K) hd x hs up).2
    linarith only [g,right_total (K := K) rp hs,right_total (K := K) rp up]

/-- Lemma 4 for a common base order. -/
theorem equal_base (hd : MaximalLetter d) (x : Without d)
    (hr : 0 < u x r) (hs : 0 < u x (r+1)) :
    (u x.val r : K) / u x r ≤ (u x.val (r+1) : K) / u x (r+1) :=
  one_base hd x r hr hs (swaps hd x hr hs).1 (swaps hd x hr hs).2

theorem same_order {a : Without d} (h : Above a)
    (hr : 0 < u a (r+1)) (hs : 0 < u a (r+2)) :
    rankRatio K a r ≤ rankRatio K a (r+1) :=
  same_rank_order h r hr hs (swaps h.top a hr hs).1 (swaps h.top a hr hs).2

end
end SharpPoset.Single
