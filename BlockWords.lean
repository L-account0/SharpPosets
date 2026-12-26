module

public import Balance
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! The fibre of a nested prefix state is a product of block word spaces. -/
namespace SharpPoset.Multi
open Finset
open scoped Classical
noncomputable section
variable {P M : Type} [PartialOrder P] [Fintype P] [Fintype M]
  {w : M → P} {r : M → ℕ} {a b : P} {s : State w r}

omit [Fintype M] in
theorem word_ext (f g : Word P)
    (h : ∀ a b, pos f a < pos f b → pos g a < pos g b) : f = g := by
  apply Subtype.ext
  funext b
  apply Fin.ext
  change pos f b = pos g b
  rw [← earlier_card,← earlier_card]
  congr 1
  ext a
  simp only [earlier,mem_filter,mem_univ,true_and]
  change pos f a < pos f b ↔ pos g a < pos g b
  refine ⟨h a b,fun lt => ?_⟩
  rcases lt_trichotomy (pos f a) (pos f b) with l|e|l
  · exact l
  · exact (lt.ne (congrArg (pos g) (pos_inj f e))).elim
  exact (lt.asymm (h b a l)).elim

abbrev Fibre (s : State w r) := {f : Word P // ∀ m, earlier f (w m) = s.val m}
abbrev Parts (s : State w r) := ∀ i : Index M, Word ↥(groupAt s i)

def split (f : Fibre s) : Parts s := fun i =>
  sortedWord (fun a : ↥(groupAt s i) => pos f.val a.val) (fun _ _ lt => pos_lt f.val lt)

theorem split_lt (f : Fibre s) (i : Index M) (x y : ↥(groupAt s i))
    (lt : pos f.val x.val < pos f.val y.val) : pos (split f i) x < pos (split f i) y :=
  prior_lt _ (key_lt (fun a : ↥(groupAt s i) => pos f.val a.val) lt)

def offset (p : Parts s) (a : P) :=
  pos (p (idx s a)) ⟨a,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

theorem offset_eq (p : Parts s) {i : Index M} (ha : a ∈ groupAt s i) :
    offset p a = pos (p i) ⟨a,ha⟩ := by
  have e := (mem_filter.mp ha).2
  subst i
  rfl

def ordinal (p : Parts s) (a : P) := offset p a + Fintype.card P * level s a

theorem ordinal_lt (p : Parts s) (lt : level s a < level s b) :
    ordinal p a < ordinal p b := by
  have ha : offset p a < Fintype.card P := by
    apply lt_of_lt_of_le (pos_bound (p (idx s a)) _)
    rw [Fintype.card_coe]
    exact card_le_univ _
  have le := Nat.mul_le_mul_left (Fintype.card P) lt
  change Fintype.card P * (level s a + 1) ≤ _ at le
  rw [Nat.mul_succ] at le
  unfold ordinal
  omega

theorem ordinal_local (p : Parts s) (i : Index M) (x y : ↥(groupAt s i))
    (lt : pos (p i) x < pos (p i) y) : ordinal p x.val < ordinal p y.val := by
  have eq : level s x.val = level s y.val :=
    congrArg Fin.val ((mem_filter.mp x.property).2.trans (mem_filter.mp y.property).2.symm)
  rw [ordinal,ordinal,offset_eq p x.property,offset_eq p y.property,eq]
  exact Nat.add_lt_add_right lt _

theorem ordinal_strict (p : Parts s) : StrictMono (ordinal p) := by
  intro x y lt
  rcases (level_mono s lt.le).eq_or_lt with e|l
  · have hx : x ∈ groupAt s (idx s y) := mem_filter.mpr ⟨mem_univ _,Fin.ext e⟩
    have hy : y ∈ groupAt s (idx s y) := mem_filter.mpr ⟨mem_univ _,rfl⟩
    exact ordinal_local p _ ⟨x,hx⟩ ⟨y,hy⟩ (pos_lt _ lt)
  exact ordinal_lt p l

def join (inj : Function.Injective r) (p : Parts s) : Fibre s := by
  refine ⟨sortedWord _ (ordinal_strict p),?_⟩
  intro m
  ext a
  rw [earlier,mem_filter,and_iff_right (mem_univ _)]
  constructor
  · intro lt
    by_contra ha
    by_cases e : a = w m
    · subst a; exact lt_irrefl _ lt
    have l := level_lt s (a := w m) (b := a) inj m
      (by simp [side,(s.property.bd m).fresh,ha,e])
    exact lt.asymm (prior_lt _ (key_lt _ (ordinal_lt p l)))
  intro ha
  have l := level_lt s (a := a) (b := w m) inj m (by simp [side,ha,(s.property.bd m).fresh])
  exact prior_lt _ (key_lt _ (ordinal_lt p l))


theorem level_order (f : Fibre s) (lt : pos f.val a < pos f.val b) :
    level s a ≤ level s b := by
  apply sum_le_sum
  intro m _
  have mem (c : P) : c ∈ s.val m ↔ pos f.val c < pos f.val (w m) := by
    rw [← f.property]
    exact mem_filter.trans (and_iff_right (mem_univ _))
  simp only [side,mem]
  split_ifs <;> first | decide | subst_vars; omega

theorem join_split (inj : Function.Injective r) (f : Fibre s) : join inj (split f) = f := by
  apply Subtype.ext
  symm
  apply word_ext
  intro a b lt
  have h : ordinal (split f) a < ordinal (split f) b := by
    rcases (level_order f lt).eq_or_lt with eq|l
    · have ha : a ∈ groupAt s (idx s b) := mem_filter.mpr ⟨mem_univ _,Fin.ext eq⟩
      have hb : b ∈ groupAt s (idx s b) := mem_filter.mpr ⟨mem_univ _,rfl⟩
      exact ordinal_local (split f) _ ⟨a,ha⟩ ⟨b,hb⟩ (split_lt f _ _ _ lt)
    exact ordinal_lt _ l
  exact prior_lt _ (key_lt _ h)

theorem split_join (inj : Function.Injective r) (p : Parts s) : split (join inj p) = p := by
  funext i
  symm
  apply word_ext
  intro x y lt
  apply split_lt
  exact prior_lt _ (key_lt _ (ordinal_local p i x y lt))

def partition (inj : Function.Injective r) (s : State w r) : Fibre s ≃ Parts s where
  toFun := split
  invFun := join inj
  left_inv := join_split inj
  right_inv := split_join inj

theorem fibre_weight (K : Type) [Field K] (inj : Function.Injective r) (s : State w r) :
    (Fintype.card (Fibre s) : K) = weight K s := by
  rw [Fintype.card_congr (partition inj s)]
  unfold Parts
  rw [Fintype.card_pi,Nat.cast_prod]
  rfl


abbrev Ranked (w : M → P) (r : M → ℕ) := {f : Word P // Fits w r f}

def state (f : Ranked w r) : State w r := ⟨_,state_of f.property⟩

def stateEquiv (s : State w r) : {f : Ranked w r // state f = s} ≃ Fibre s where
  toFun f := ⟨f.val.val,fun m => congrArg (fun t : State w r => t.val m) f.property⟩
  invFun f := by
    have h : Fits w r f.val := by
      intro m
      rw [← earlier_card,f.property,s.property.size]
    exact ⟨⟨f.val,h⟩,Subtype.ext (funext f.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem state_sum (inj : Function.Injective r) (p : State w r → K) :
    ∑ f : Ranked w r, p (state f) = ∑ s, weight K s * p s := by
  calc
    _ = ∑ f : Ranked w r, ∑ s, if state f = s then p s else 0 := by simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro s _
      rw [← fibre_weight K inj,← Fintype.card_congr (stateEquiv s),Fintype.card_subtype,
        ← sum_filter,sum_const,nsmul_eq_mul]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem total (K : Type) [Field K] (w : M → P) (inj : Function.Injective r) :
    (Fintype.card (Ranked w r) : K) = ∑ s : State w r, weight K s := by
  simpa using state_sum inj (fun _ : State w r => (1 : K))

theorem marginal (inj : Function.Injective r) (p : State w r → K) (z : K) :
    (∑ a : Ranked w r, p (state a) / (z * weight K (state a))) = (∑ s, p s) / z := by
  rw [state_sum inj (fun s => p s / (z * weight K s))]
  simp only [div_eq_mul_inv,mul_inv_rev,sum_mul]
  apply sum_congr rfl
  intro s _
  rw [← mul_assoc,← mul_assoc,mul_comm (weight K s),mul_assoc (p s),
    mul_inv_cancel₀ (weight_pos s).ne',mul_one]

/-- Lemma 3(1), with zero-based prescribed positions. -/
theorem marked_shift (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (inj : Function.Injective r) (ord : Ordered w r)
    (loose : SharpPoset.Commute.Loose (Set.range w)) (spaced : ∀ i j, r i + 1 ≠ r j)
    [Nonempty (Ranked w r)] [Nonempty (Ranked w (fun m => r m + 1))] :
    ∃ μ : Ranked w r → Ranked w (fun m => r m + 1) → K,
      (∀ a b, 0 ≤ μ a b) ∧
      (∀ a, ∑ b, μ a b = (Fintype.card (Ranked w r) : K)⁻¹) ∧
      (∀ b, ∑ a, μ a b = (Fintype.card (Ranked w (fun m => r m + 1)) : K)⁻¹) ∧
      (∀ a b, 0 < μ a b → ∀ m, earlier a.val (w m) ⊆ earlier b.val (w m)) := by
  obtain ⟨x⟩ := ‹Nonempty (Ranked w r)›
  obtain ⟨y⟩ := ‹Nonempty (Ranked w (fun m => r m + 1))›
  obtain ⟨π,nn,row,col,nest⟩ := block_laws (K := K) inj ord x.property y.property loose spaced
  refine ⟨fun a b => π (state a) (state b) / (weight K (state a) * weight K (state b)),
    fun a b => div_nonneg (nn _ _) (mul_pos (weight_pos _) (weight_pos _)).le,?_,?_,?_⟩
  · intro a
    rw [marginal (shift_inj inj 1) (π (state a)),row,law,← total K w inj]
    rw [div_right_comm,div_self (weight_pos _).ne',one_div]
  · intro b
    simp only [mul_comm _ (weight K (state b))]
    rw [marginal inj (fun s => π s (state b)),col,law,← total K w (shift_inj inj 1)]
    rw [div_right_comm,div_self (weight_pos _).ne',one_div]
  intro a b pos
  dsimp only at pos
  apply nest (state a) (state b)
  exact lt_of_le_of_ne (nn _ _) (fun e => by rw [← e,zero_div] at pos; exact lt_irrefl _ pos)

end
end SharpPoset.Multi
