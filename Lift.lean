module

public import Compare

@[expose] public section

/-! Transport rank slices to a common order and disintegrate the
one-mark prefix coupling uniformly over each pair of fibres. -/
namespace SharpPoset.Single
open Finset
open scoped Classical
noncomputable section
variable {P Q R K : Type} [PartialOrder P] [PartialOrder Q] [PartialOrder R]
  {U V : Finset P} {n : ℕ}

structure Inclusion (f : Q → P) (U : Finset P) : Prop where
  order : ∀ a b, f a ≤ f b ↔ a ≤ b
  range : ∀ y, y ∈ U ↔ ∃ a, f a = y
  lower : Lower U

namespace Inclusion
variable {f : Q → P} (h : Inclusion f U)
include h

theorem inj : Function.Injective f := by
  intro a b e
  exact le_antisymm ((h.order _ _).mp e.le) ((h.order _ _).mp e.ge)

theorem mem (a : Q) : f a ∈ U := (h.range _).mpr ⟨a,rfl⟩

theorem inside (a : Q) (S : Finset Q) : f a ∈ S.image f ↔ a ∈ S :=
  by simp [mem_image,h.inj.eq_iff]

theorem down (S : Finset Q) : Lower (S.image f) ↔ Lower S := by
  constructor
  · intro l a ha b le
    exact (h.inside b S).mp (l _ (mem_image_of_mem f ha) _ ((h.order _ _).mpr le))
  · intro l a ha b le
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨v,rfl⟩ := (h.range _).mp (h.lower _ (h.mem u) b le)
    exact mem_image_of_mem f (l u hu v ((h.order _ _).mp le))

theorem bd (x : Q) (S : Finset Q) : Boundary (f x) (S.image f) ↔ Boundary x S := by
  have nxt := h.down (insert x S)
  rw [image_insert] at nxt
  exact ⟨fun g => ⟨(h.down _).mp g.lower,nxt.mp g.next,mt (h.inside _ _).mpr g.fresh⟩,
    fun g => ⟨(h.down _).mpr g.lower,nxt.mpr g.next,mt (h.inside _ _).mp g.fresh⟩⟩

variable [Fintype Q] {x : Q}

def send (s : State x univ n) : State (f x) U n :=
  ⟨s.val.image f,(h.bd x _).mpr s.property.1,by
    intro y hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hy
    exact h.mem a,(card_image_of_injective _ h.inj).trans s.property.2.2⟩

def states (x : Q) (n : ℕ) : State x univ n ≃ State (f x) U n := by
  refine Equiv.ofBijective h.send ⟨fun s t e =>
    Subtype.ext (image_injective h.inj (congrArg Subtype.val e)),?_⟩
  intro t
  let S := univ.filter fun a => f a ∈ t.val
  have e : S.image f = t.val := by
    ext y
    constructor
    · intro hy
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp ha).2
    · intro hy
      obtain ⟨a,rfl⟩ := (h.range _).mp (t.property.2.1 hy)
      exact mem_image_of_mem f (mem_filter.mpr ⟨mem_univ _,hy⟩)
  refine ⟨⟨S,(h.bd x _).mp (e.symm ▸ t.property.1),subset_univ _,?_⟩,Subtype.ext e⟩
  exact (card_image_of_injective _ h.inj).symm.trans ((congrArg card e).trans t.property.2.2)

omit [Fintype Q] in
theorem counts (S : Finset Q) : count (S.image f) = count S := by
  let j : ↥S → ↥(S.image f) := fun a => ⟨_,mem_image_of_mem f a.property⟩
  have bij : Function.Bijective j := by
    refine ⟨fun a b e => Subtype.ext (h.inj (congrArg Subtype.val e)),?_⟩
    rintro ⟨y,hy⟩
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    exact ⟨⟨a,ha⟩,rfl⟩
  let e := Equiv.ofBijective j bij
  have ord (a b : ↥S) : e a < e b ↔ a < b := by
    change f a.val < f b.val ↔ a.val < b.val
    simp only [lt_iff_le_not_ge,h.order]
  apply Fintype.card_congr
  refine relabelEquiv e (fun a b l => (ord a b).mpr l) ?_
  intro a b l
  exact (ord _ _).mp (by simpa)

theorem tails (x : Q) (S : Finset Q) :
    (tail x univ S).image f = tail (f x) U (S.image f) := by
  ext y
  constructor
  · intro hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    obtain ⟨_,ax,an⟩ := (tail_mem _).mp ha
    exact (tail_mem _).mpr ⟨h.mem _,fun e => ax (h.inj e),mt (h.inside _ _).mp an⟩
  · intro hy
    obtain ⟨yu,yx,yn⟩ := (tail_mem _).mp hy
    obtain ⟨a,rfl⟩ := (h.range _).mp yu
    exact mem_image_of_mem f ((tail_mem _).mpr
      ⟨mem_univ _,mt (congrArg f) yx,mt (h.inside _ _).mpr yn⟩)

variable [Field K]

theorem weights (s : State x univ n) : weight K (h.states x n s) = weight K s := by
  change (count (s.val.image f) : K) * count (tail (f x) U (s.val.image f)) = _
  rw [← h.tails,h.counts,h.counts]
  rfl

theorem sum [Fintype P] (g : State (f x) U n → K) :
    ∑ w : Slice x n, g (h.send (project w)) = ∑ t, weight K t * g t := by
  rw [project_sum (fun s => g (h.send s))]
  apply Fintype.sum_equiv (h.states x n)
  intro s
  rw [h.weights]
  rfl

theorem total (x : Q) (n : ℕ) [Fintype P] :
    (Fintype.card (Slice x n) : K) = ∑ t : State (f x) U n, weight K t := by
  simpa using h.sum (x := x) (n := n) (fun _ => (1 : K))
end Inclusion

variable [Fintype P] [Fintype Q] [Fintype R]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {f : Q → P} {g : R → P} {x : Q} {y : R}

theorem marginal (h : Inclusion f U) (p : State (f x) U n → K) (w : K) :
    (∑ a : Slice x n, p (h.send (project a)) / (w * weight K (h.send (project a)))) =
    (∑ s, p s) / w := by
  rw [h.sum (fun s => p s / (w * weight K s))]
  simp only [div_eq_mul_inv,mul_inv_rev,sum_mul]
  apply sum_congr rfl
  intro s _
  rw [← mul_assoc,← mul_assoc,mul_comm (weight K s),mul_assoc (p s),
    mul_inv_cancel₀ (weight_pos s).ne',mul_one]

theorem uniform_lift (h : Inclusion f U) (j : Inclusion g V) (eq : f x = g y)
    (extn : V = U ∨ ∃ d, d ∉ U ∧ V = insert d U)
    [Nonempty (Slice x n)] [Nonempty (Slice y (n+1))] :
    ∃ μ : Slice x n → Slice y (n+1) → K,
      (∀ a b, 0 ≤ μ a b) ∧
      (∀ a, ∑ b, μ a b = (Fintype.card (Slice x n) : K)⁻¹) ∧
      (∀ b, ∑ a, μ a b = (Fintype.card (Slice y (n+1)) : K)⁻¹) ∧
      (∀ a b, 0 < μ a b → (earlier a.val x).image f ⊆ (earlier b.val y).image g) := by
  have common : ∀ z : P, f x = z → g y = z →
      ∃ π : State (f x) U n → State (g y) V (n+1) → K,
        (∀ s t, 0 ≤ π s t) ∧ (∀ s, ∑ t, π s t = stationary K s) ∧
        (∀ t, ∑ s, π s t = stationary K t) ∧
        (∀ s t, 0 < π s t → s.val ⊆ t.val) := by
    intro z l r
    have a : Nonempty (State (f x) U n) :=
      Nonempty.map (fun w : Slice x n => h.send (project w)) inferInstance
    have b : Nonempty (State (g y) V (n+1)) :=
      Nonempty.map (fun w : Slice y (n+1) => j.send (project w)) inferInstance
    have mem := h.mem x
    rw [l] at a mem
    rw [r] at b
    rw [l,r]
    exact adjacent_prefix h.lower j.lower mem extn
  obtain ⟨π,nn,row,col,nest⟩ := common _ eq rfl
  let L := fun a : Slice x n => h.send (project a)
  let H := fun b : Slice y (n+1) => j.send (project b)
  refine ⟨fun a b => π (L a) (H b) / (weight K (L a) * weight K (H b)),
    fun a b => div_nonneg (nn _ _) (mul_pos (weight_pos _) (weight_pos _)).le,?_,?_,?_⟩
  · intro a
    rw [marginal j (π (L a)),row,stationary,← h.total]
    rw [div_right_comm,div_self (weight_pos _).ne',one_div]
  · intro b
    simp only [mul_comm _ (weight K (H b))]
    rw [marginal h (fun s => π s (H b)),col,stationary,← j.total]
    rw [div_right_comm,div_self (weight_pos _).ne',one_div]
  · intro a b pos
    dsimp only at pos
    apply nest (L a) (H b)
    exact lt_of_le_of_ne (nn _ _) (fun e => by rw [← e,zero_div] at pos; exact lt_irrefl _ pos)


def forward (x : Q) (r n : ℕ) (e : n + r = Fintype.card Q) :
    ReverseSlice x r ≃ Slice x n where
  toFun w := ⟨w.val,by have := w.property; omega⟩
  invFun w := ⟨w.val,by rw [w.property,e]⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem all_inclusion (P : Type) [PartialOrder P] [Fintype P] :
    Inclusion (id : P → P) univ :=
  ⟨fun _ _ => Iff.rfl,fun y => ⟨fun _ => ⟨y,rfl⟩,fun _ => mem_univ _⟩,
    fun _ _ _ _ => mem_univ _⟩

theorem deletion {d : P} (hd : MaximalLetter d) :
    Inclusion (Subtype.val : Without d → P) (univ.erase d) := by
  refine ⟨fun _ _ => Iff.rfl,?_,?_⟩
  · intro a
    exact ⟨fun m => ⟨⟨a,(mem_erase.mp m).1⟩,rfl⟩,by
      rintro ⟨v,rfl⟩
      exact mem_erase.mpr ⟨v.property,mem_univ _⟩⟩
  · intro a ha b le
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    rintro rfl
    exact hd a (lt_of_le_of_ne le (mem_erase.mp ha).1.symm)

/-- Exchange lemma, part 2. A new maximal letter at fixed reverse rank. -/
theorem maximal_addition {d : P} (hd : MaximalLetter d) (a : Without d) (r : ℕ)
    (lo : 0 < u a r) (hi : 0 < u a.val r) :
    ∃ μ : ReverseSlice a r → ReverseSlice a.val r → K,
      (∀ s t, 0 ≤ μ s t) ∧
      (∀ s, ∑ t, μ s t = (u a r : K)⁻¹) ∧
      (∀ t, ∑ s, μ s t = (u a.val r : K)⁻¹) ∧
      (∀ s t, 0 < μ s t → ∃ v : P, v ∉ (earlier s.val a).image Subtype.val ∧
        earlier t.val a.val = insert v ((earlier s.val a).image Subtype.val)) := by
  obtain ⟨w⟩ := Fintype.card_pos_iff.mp lo
  let m := pos w.val a
  have sz : m + r = Fintype.card (Without d) := w.property
  have big : m + 1 + r = Fintype.card P := by have := without_card d; omega
  let L := forward a r m sz
  let H := forward a.val r (m+1) big
  have l : Nonempty (Slice a m) := ⟨L w⟩
  have h : Nonempty (Slice a.val (m+1)) := Nonempty.map H (Fintype.card_pos_iff.mp hi)
  obtain ⟨π,nn,row,col,nest⟩ := uniform_lift (K := K) (x := a) (y := a.val) (n := m)
    (deletion hd) (all_inclusion P) rfl
    (Or.inr ⟨d,notMem_erase _ _,(insert_erase (mem_univ d)).symm⟩)
  refine ⟨fun s t => π (L s) (H t),fun _ _ => nn _ _,?_,?_,?_⟩
  · intro s
    rw [Equiv.sum_comp H (π (L s)),row,← Fintype.card_congr L]
    rfl
  · intro t
    rw [Equiv.sum_comp L (fun s => π s (H t)),col,← Fintype.card_congr H]
    rfl
  · intro s t p
    have sub := nest (L s) (H t) p
    rw [image_id] at sub
    let S := (earlier s.val a).image Subtype.val
    let T := earlier t.val a.val
    have small : S.card = m := by
      unfold S
      rw [card_image_of_injective _ Subtype.val_injective,earlier_card]
      exact (L s).property
    have large : T.card = m+1 := (earlier_card _ _).trans (H t).property
    have ss : S ⊂ T := ⟨sub,fun rev => by have := card_le_card rev; omega⟩
    obtain ⟨v,hv,hn⟩ := exists_of_ssubset ss
    exact ⟨v,hn,(eq_of_subset_of_card_le (insert_subset hv sub)
      (by change T.card ≤ (insert v S).card; rw [card_insert_of_notMem hn,small,large])).symm⟩

/-- Exchange lemma, part 1 with a single mark. Positions are zero-based. -/
theorem single_shift (x : P) (n : ℕ) [Nonempty (Slice x n)] [Nonempty (Slice x (n+1))] :
    ∃ μ : Slice x n → Slice x (n+1) → K,
      (∀ s t, 0 ≤ μ s t) ∧
      (∀ s, ∑ t, μ s t = (Fintype.card (Slice x n) : K)⁻¹) ∧
      (∀ t, ∑ s, μ s t = (Fintype.card (Slice x (n+1)) : K)⁻¹) ∧
      (∀ s t, 0 < μ s t → ∃ v : P, v ∉ earlier s.val x ∧
        earlier t.val x = insert v (earlier s.val x)) := by
  obtain ⟨μ,nn,row,col,nest⟩ := uniform_lift (K := K) (x := x) (y := x) (n := n)
    (all_inclusion P) (all_inclusion P) rfl (Or.inl rfl)
  refine ⟨μ,nn,row,col,?_⟩
  intro s t p
  have sub := nest s t p
  rw [image_id,image_id] at sub
  have small := (earlier_card s.val x).trans s.property
  have large := (earlier_card t.val x).trans t.property
  obtain ⟨v,hv,hn⟩ := exists_of_ssubset (show earlier s.val x ⊂ earlier t.val x from
    ⟨sub,fun rev => by have := card_le_card rev; omega⟩)
  exact ⟨v,hn,(eq_of_subset_of_card_le (insert_subset hv sub)
    (by rw [card_insert_of_notMem hn,small,large])).symm⟩

end
end SharpPoset.Single
