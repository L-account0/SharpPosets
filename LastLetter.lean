module

public import Lift

@[expose] public section

/-! Section 3, Lemma 4. Conditional last-letter probabilities. -/
namespace SharpPoset.Single
open Finset
open scoped Classical
noncomputable section
variable {P Q K : Type} [PartialOrder P] [Fintype P] [PartialOrder Q] [Fintype Q]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {x d : P} {n r : ℕ} {B U : Finset P}

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem split_sum (x : P) (n : ℕ) (F : Word P → K) :
    ∑ w : Slice x n, F w.val =
      ∑ s : State x univ n, ∑ w : Fiber x s.val, F w.val := by
  calc
    _ = ∑ w : Slice x n, ∑ s : State x univ n,
        if project w = s then F w.val else 0 := by simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro s _
      rw [← sum_filter,sum_subtype _ (p := fun w : Slice x n => project w = s)
        (fun _ => mem_filter.trans (and_iff_right (mem_univ _)))]
      exact Fintype.sum_equiv (projectEquiv s) _ _ (fun _ => rfl)

attribute [-instance] Subtype.instDecidableEq in
def finishEquiv (h : Boundary x B) (hd : d ∈ rest x B) :
    {w : Fiber x B // pos w.val d + 1 = Fintype.card P} ≃
      Word ↥B × Extreme (⟨d,hd⟩ : ↥(rest x B)) false := by
  let a : ↥(rest x B) := ⟨d,hd⟩
  let E := fun w : Word ↥(rest x B) =>
    ∀ u, if false = true then pos w a ≤ pos w u else pos w u ≤ pos w a
  let e : {p : Word ↥B × Word ↥(rest x B) // E p.2} ≃ Word ↥B × Extreme a false :=
    ⟨fun p => (p.val.1,⟨p.val.2,p.property⟩),
     fun p => ⟨(p.1,p.2.val),p.2.property⟩,fun _ => rfl,fun _ => rfl⟩
  refine Equiv.trans (Equiv.subtypeEquiv (splitEquiv h) ?_) e
  intro w
  change _ ↔ E (rightWord h w)
  unfold E
  rw [at_edge]
  have size := without_card a
  rw [Fintype.card_coe] at size
  have := rest_size h
  have bound : B.card < pos w.val d := right_pos w a
  change pos w.val d + 1 = Fintype.card P ↔
    pos w.val d - (B.card + 1) = Fintype.card (Without a)
  omega

def finalTest (K : Type) [Field K] (d : P) (w : Word P) : K :=
  if pos w d + 1 = Fintype.card P then 1 else 0

theorem finish_sum (s : State x univ n) (ne : d ≠ x) :
    ∑ w : Fiber x s.val, finalTest K d w.val =
      weight K s * lawOn K (tail x univ s.val) false (some d) := by
  have e : tail x univ s.val = rest x s.val := by ext; simp [tail,rest]
  rw [weight,e]
  by_cases hd : d ∈ rest x s.val
  · have eq := Fintype.card_congr (finishEquiv s.property.1 hd)
    rw [Fintype.card_subtype,Fintype.card_prod] at eq
    simp only [finalTest,← sum_filter,sum_const,nsmul_eq_mul,mul_one,eq,Nat.cast_mul,
      lawOn,dite_eq_left hd,endpoint]
    have nz : (count (rest x s.val) : K) ≠ 0 := (count_pos _).ne'
    unfold count at *
    rw [mul_assoc,mul_div_cancel₀ _ nz]
  · have mem : d ∈ s.val := by
      by_contra hn
      exact hd ((rest_mem _).mpr ⟨hn,ne⟩)
    simp only [lawOn,dite_eq_right hd,mul_zero]
    apply sum_eq_zero
    intro w _
    have lt : pos w.val d < s.val.card := left_pos w ⟨d,mem⟩
    have := middle_pos w
    have := pos_bound w.val x
    exact ite_eq_right (by omega)

theorem last_average (ne : d ≠ x) (sz : n + r = Fintype.card P) :
    endProb K d x r = ∑ s : State x univ n,
      stationary K s * lawOn K (tail x univ s.val) false (some d) := by
  let L := forward x r n sz
  have num : (Fintype.card (Ends d x r) : K) =
      ∑ w : Slice x n, finalTest K d w.val := by
    rw [← Equiv.sum_comp L (fun w => finalTest K d w.val)]
    unfold Ends
    rw [Fintype.card_subtype]
    change _ = ∑ w : ReverseSlice x r, finalTest K d w.val
    simp only [finalTest,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have den : (u x r : K) = ∑ s : State x univ n, weight K s := by
    rw [u,Fintype.card_congr L]
    simpa using project_sum (x := x) (n := n) (fun _ => (1 : K))
  rw [endProb,num,den,split_sum]
  simp only [finish_sum _ ne,stationary,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro s _
  ring

namespace Inclusion
variable {f : Q → P} (h : Inclusion f U)
include h

omit [Fintype P] [Fintype Q] [LinearOrder K] [IsStrictOrderedRing K] in
theorem law_image (S : Finset Q) (a : Q) (b : Bool) :
    lawOn K (S.image f) b (some (f a)) = lawOn K S b (some a) := by
  by_cases ha : a ∈ S
  · let j : ↥S → ↥(S.image f) := fun u => ⟨_,mem_image_of_mem f u.property⟩
    have bij : Function.Bijective j := by
      refine ⟨fun u v e => Subtype.ext (h.inj (congrArg Subtype.val e)),?_⟩
      rintro ⟨y,hy⟩
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
      exact ⟨⟨u,hu⟩,rfl⟩
    let e := Equiv.ofBijective j bij
    have ord (u v : ↥S) : e u < e v ↔ u < v := by
      change f u.val < f v.val ↔ u.val < v.val
      simp only [lt_iff_le_not_ge,h.order]
    simp only [lawOn,dite_eq_left ha,dite_eq_left ((h.inside _ _).mpr ha)]
    exact endpoint_change e (fun _ _ l => (ord _ _).mpr l)
      (fun _ _ l => (ord _ _).mp (by simpa)) ⟨a,ha⟩ b
  · simp [lawOn,ha,h.inside]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem stationary_image {a : Q} (s : State a univ n) :
    stationary K (h.states a n s) = stationary K s := by
  rw [stationary,stationary,h.weights,← Equiv.sum_comp (h.states a n) (weight K)]
  simp only [h.weights]

theorem last_image {a c : Q} (ne : c ≠ a) (sz : n + r = Fintype.card Q) :
    endProb K c a r = ∑ s : State (f a) U n,
      stationary K s * lawOn K (tail (f a) U s.val) false (some (f c)) := by
  rw [last_average ne sz]
  apply Fintype.sum_equiv (h.states a n)
  intro s
  rw [h.stationary_image]
  change _ = stationary K s * lawOn K (tail (f a) U (s.val.image f)) false (some (f c))
  rw [← h.tails,h.law_image]
end Inclusion

theorem suffix_last {c : P} (hd : MaximalLetter d) (ne : c ≠ d)
    (s : State x (univ.erase d) n) (t : State x univ (n+1))
    (sub : s.val ⊆ t.val) (xd : x ≠ d) :
    lawOn K (tail x univ t.val) false (some c) ≤
      lawOn K (tail x (univ.erase d) s.val) false (some c) := by
  have sz := s.property.2.2
  have tz := t.property.2.2
  obtain ⟨v,vt,vs⟩ := exists_of_ssubset (show s.val ⊂ t.val from
    ⟨sub,fun rev => by have := card_le_card rev; omega⟩)
  have e := (eq_of_subset_of_card_le (insert_subset vt sub)
    (by rw [card_insert_of_notMem vs,sz,tz])).symm
  by_cases vd : v = d
  · have same : tail x univ t.val = tail x (univ.erase d) s.val := by
      ext a
      simp only [tail_mem,mem_erase,e,mem_insert,vd]
      grind
    rw [same]
  have ds : d ∉ s.val := fun h => notMem_erase _ _ (s.property.2.1 h)
  have hit : v ∈ tail x (univ.erase d) s.val :=
    (tail_mem _).mpr ⟨mem_erase.mpr ⟨vd,mem_univ _⟩,fun eq => t.property.1.fresh (eq ▸ vt),vs⟩
  have lo : Allowed (⟨v,hit⟩ : ↥(tail x (univ.erase d) s.val)) true := by
    intro u lt
    have l : u.val < v := lt
    have ut := t.property.1.lower v vt u.val l.le
    rw [e] at ut
    exact ((tail_mem _).mp u.property).2.2 ((mem_insert.mp ut).resolve_left l.ne)
  have top : d ∈ tail x univ t.val :=
    (tail_mem _).mpr ⟨mem_univ _,xd.symm,by simp [e,Ne.symm vd,ds]⟩
  have hi : Allowed (⟨d,top⟩ : ↥(tail x univ t.val)) false := fun a => hd a.val
  have core : (tail x univ t.val).erase d = (tail x (univ.erase d) s.val).erase v := by
    ext a
    simp only [tail_mem,mem_erase,e,mem_insert]
    grind
  have eq := congrArg Finset.card core
  rw [card_erase_of_mem top,card_erase_of_mem hit] at eq
  have := card_pos.mpr (show (tail x univ t.val).Nonempty from ⟨d,top⟩)
  apply unscale (by omega)
  have l := shrink_mass (K := K) top hi (some c) (fun h => ne (Option.some.inj h))
  rw [core] at l
  exact l.trans (grow_mass hit lo _)

theorem last_decreases (hd : MaximalLetter d) (a c : Without d) (ne : c ≠ a)
    (lo : 0 < u a r) (hi : 0 < u a.val r) :
    endProb K c.val a.val r ≤ endProb K c a r := by
  obtain ⟨w⟩ := Fintype.card_pos_iff.mp lo
  obtain ⟨z⟩ := Fintype.card_pos_iff.mp hi
  let m := pos w.val a
  have sz : m + r = Fintype.card (Without d) := w.property
  have big : m+1+r = Fintype.card P := by have := without_card d; omega
  have l : Nonempty (State a.val (univ.erase d) m) :=
    ⟨(deletion hd).send (project (forward a r m sz w))⟩
  have h : Nonempty (State a.val univ (m+1)) := ⟨project (forward a.val r (m+1) big z)⟩
  rw [last_average (fun e => ne (Subtype.ext e)) big,(deletion hd).last_image ne sz]
  have cmp := average (n := m) (deletion hd).lower (all_inclusion P).lower
    ((deletion hd).mem a) (Or.inr ⟨d,notMem_erase _ _,(insert_erase (mem_univ d)).symm⟩)
    (fun s => -lawOn K (tail a.val (univ.erase d) s.val) false (some c.val))
    (fun t => -lawOn K (tail a.val univ t.val) false (some c.val))
    (fun s t sub => neg_le_neg (suffix_last hd c.property s t sub a.property))
  simpa only [mul_neg,sum_neg_distrib,neg_le_neg_iff] using cmp

/- Lemma 4 with two distinct maximal additions. The ambient order
contains both, and deleting e gives the smaller comparison order. -/
attribute [-instance] Subtype.instDecidableEq in
theorem double_maximal {e : P} (ne : d ≠ e) (hd : MaximalLetter d) (he : MaximalLetter e)
    (v : Without (⟨d,ne⟩ : Without e)) (hr : 0 < u v r) (hs : 0 < u v.val (r+1)) :
    (u (commuteDelete d e ne v).val r : K) / u v r ≤
      (u v.val.val (r+1) : K) / u v.val (r+1) := by
  have top : MaximalLetter (⟨d,ne⟩ : Without e) := fun t => hd t.val
  apply two_base top hd v (commuteDelete d e ne v).val r hr hs
  intro pos
  exact last_decreases he v.val ⟨d,ne⟩ (Ne.symm v.property) hs (append_positive (a := (commuteDelete d e ne v).val) hd pos)

attribute [-instance] Subtype.instDecidableEq in
theorem extra_order {e : P} (ne : d ≠ e) (hd : MaximalLetter d) (he : MaximalLetter e)
    (v : Without (⟨d,ne⟩ : Without e)) (above : Above v.val) (r : ℕ)
    (hr : 0 < u v (r+1)) (hs : 0 < u v.val (r+2)) :
    rankRatio K v r ≤ rankRatio K v.val (r+1) := by
  apply extra_rank_order ne hd v above r hr hs
  intro pos
  exact last_decreases he v.val ⟨d,ne⟩ (Ne.symm v.property) hs (append_positive (a := (commuteDelete d e ne v).val) hd pos)

end
end SharpPoset.Single
