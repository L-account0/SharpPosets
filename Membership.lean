module

public import Exterior

@[expose] public section

/-! Section 4. For comparable letters the events are nested. Only two
branches are needed: inclusion of the lower letter and exclusion of
the upper. This avoids dividing by differences of conditional means. -/
namespace SharpPoset
open Finset HallStep
open scoped Classical
noncomputable section
variable {P K : Type} [PartialOrder P] [Fintype P]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem nested_order {a b c d : K} (sep : d < c) (lo : 0 ≤ d) (hi : c ≤ 1)
    (one : d * a ≤ b * c) (zero : (1-a) * (1-d) ≤ (1-c) * (1-b)) :
    c ≤ a ∧ d ≤ b := by
  have ca : c ≤ a := by
    apply (mul_le_mul_iff_right₀ (sub_pos.mpr sep)).mp
    linarith only [mul_le_mul_of_nonneg_left zero (lo.trans sep.le),
      mul_le_mul_of_nonneg_left one (sub_nonneg.mpr hi)]
  refine ⟨ca, ?_⟩
  apply (mul_le_mul_iff_left₀ (lo.trans_lt sep)).mp
  exact (mul_le_mul_of_nonneg_left ca lo).trans one

def freq (y : P) (p : Law (Word P) K) (c : P) := p.mean (letter y c)

def absent (y c : P) (a : Word P) : K := 1 - letter y c a

omit [IsStrictOrderedRing K] in
theorem absent_mean (y c : P) (p : Law (Word P) K) :
    p.mean (absent y c) = 1 - freq y p c := by
  simp only [freq, absent, Law.mean, mul_sub, mul_one, sum_sub_distrib, p.total]

theorem letter_bounds (y c : P) (a : Word P) :
    0 ≤ (letter y c a : K) ∧ (letter y c a : K) ≤ 1 := by
  unfold letter
  split <;> simp

theorem freq_bounds (y c : P) (p : Law (Word P) K) :
    0 ≤ freq y p c ∧ freq y p c ≤ 1 := by
  constructor
  · exact sum_nonneg (fun a _ => mul_nonneg (p.nonneg a) (letter_bounds y c a).1)
  rw [← sub_nonneg, ← absent_mean]
  exact sum_nonneg (fun a _ => mul_nonneg (p.nonneg a)
    (sub_nonneg.mpr (letter_bounds y c a).2))

theorem cut_nested (y c d : P) (hc : ¬ c ≤ y) (h : c < d) (a : Word P)
    (hd : d ∈ cut y a) : c ∈ cut y a := by
  obtain ⟨_,hn,lt⟩ := (mem_cut a d y).mp hd
  exact (mem_cut a c y).mpr ⟨hc, fun hy => hn (hy.trans h.le),
    (a.property.2 h).trans lt⟩

omit [IsStrictOrderedRing K] in
private theorem branch_value (y c : P) (p p' : Law (Word P) K) (X : Word P → K)
    (eq : p'.mass = conditioned p X)
    (nested : ∀ a, X a * letter y c a = letter y c a) :
    freq y p' c = freq y p c / p.mean X := by
  unfold freq Law.mean
  rw [eq, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  unfold conditioned Law.mean
  rw [div_eq_mul_inv, mul_right_comm, mul_assoc (p.mass a), nested]

omit [IsStrictOrderedRing K] in
private theorem branch_absent (y c : P) (p p' : Law (Word P) K) (X : Word P → K)
    (eq : p'.mass = conditioned p X)
    (nested : ∀ a, X a * absent y c a = absent y c a) :
    1 - freq y p' c = (1 - freq y p c) / p.mean X := by
  rw [← absent_mean, ← absent_mean]
  unfold Law.mean
  rw [eq, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  unfold conditioned Law.mean
  rw [div_eq_mul_inv, mul_right_comm, mul_assoc (p.mass a), nested]

def Varies (y : P) (p : Law (Word P) K) (c : P) :=
  0 < freq y p c ∧ freq y p c < 1

def Isolated (y : P) (p : Law (Word P) K) (c : P) :=
  ∀ d, Varies y p d → ¬ c < d ∧ ¬ d < c

omit [IsStrictOrderedRing K] in
private theorem not_below (y c : P) (p : Law (Word P) K) (h : Varies y p c) :
    ¬ c ≤ y := by
  intro le
  have hz : freq y p c = 0 := by
    apply sum_eq_zero
    intro a _
    have hn : c ∉ cut y a := fun hc => ((mem_cut a c y).mp hc).1 le
    simp [letter, hn]
  exact h.1.ne hz.symm

def OnBranch (p q : Law (Word P) K) (X : Word P → K) (y c : P) :=
  ∃ p' q' : Law (Word P) K, p'.mass = conditioned p X ∧ q'.mass = conditioned q X ∧
    freq y q' c ≤ freq y p' c

theorem comparable_order (y c d : P) (p q : Law (Word P) K) (h : c < d)
    (pc : Varies y p c) (pd : Varies y p d)
    (qc : Varies y q c) (qd : Varies y q d) (sep : freq y q d < freq y q c)
    (yes : OnBranch p q (letter y c) y d) (no : OnBranch p q (absent y d) y c) :
    freq y q c ≤ freq y p c ∧ freq y q d ≤ freq y p d := by
  have sub := cut_nested y c d (not_below y c p pc) h
  apply nested_order sep qd.1.le qc.2.le
  · obtain ⟨p',q',ep,eq,le⟩ := yes
    have nest (a : Word P) : (letter y c a : K) * letter y d a = letter y d a := by
      by_cases ha : d ∈ cut y a
      · simp [letter, ha, sub a ha]
      simp [letter, ha]
    rw [branch_value _ _ _ _ _ eq nest, branch_value _ _ _ _ _ ep nest] at le
    exact (div_le_div_iff₀ qc.1 pc.1).mp le
  · obtain ⟨p',q',ep,eq,le⟩ := no
    have nest (a : Word P) : (absent y d a : K) * absent y c a = absent y c a := by
      by_cases ha : d ∈ cut y a
      · simp [absent, letter, ha, sub a ha]
      simp [absent, letter, ha]
    have he := sub_le_sub_left le (1 : K)
    rw [branch_absent _ _ _ _ _ ep nest, branch_absent _ _ _ _ _ eq nest,
      absent_mean, absent_mean] at he
    exact (div_le_div_iff₀ (sub_pos.mpr pd.2) (sub_pos.mpr qd.2)).mp he


def occurs (y : P) (p : Law (Word P) K) (I : Finset P) :=
  ∃ a, 0 < p.mass a ∧ cut y a = I

def splice (A B : Finset P) (c : P) := B ∪ A.filter (fun u => u ≤ c)

/-- Comparable varying letters can be separated by adjoining the part of
one ideal below the lower letter to another ideal. -/
structure Rich (y : P) (p q : Law (Word P) K) : Prop where
  same : ∀ I, occurs y p I ↔ occurs y q I
  join : ∀ A B c, occurs y q A → occurs y q B → occurs y q (splice A B c)

private theorem positive_iff (p : Law (Word P) K) (X : Word P → K)
    (hx : ∀ a, 0 ≤ X a) :
    0 < p.mean X ↔ ∃ a, 0 < p.mass a ∧ 0 < X a := by
  constructor
  · intro h
    by_contra hn
    apply h.not_ge
    apply sum_nonpos
    intro a _
    rcases (p.nonneg a).eq_or_lt with e | pos
    · simp [← e]
    exact mul_nonpos_of_nonneg_of_nonpos pos.le (le_of_not_gt (fun t => hn ⟨a,pos,t⟩))
  · rintro ⟨a,ha,hx'⟩
    exact sum_pos' (fun b _ => mul_nonneg (p.nonneg b) (hx b))
      ⟨a,mem_univ _, mul_pos ha hx'⟩

theorem varies_iff (y c : P) (p : Law (Word P) K) :
    Varies y p c ↔ (∃ I, occurs y p I ∧ c ∈ I) ∧ (∃ J, occurs y p J ∧ c ∉ J) := by
  unfold Varies
  rw [show freq y p c < 1 ↔ 0 < 1 - freq y p c from sub_pos.symm, ← absent_mean]
  unfold freq
  rw [positive_iff p _ (fun a => (letter_bounds y c a).1),
    positive_iff p (absent y c) (fun a => sub_nonneg.mpr (letter_bounds y c a).2)]
  constructor
  · rintro ⟨⟨a,ha,hc⟩,⟨b,hb,hd⟩⟩
    refine ⟨⟨_,⟨a,ha,rfl⟩,?_⟩,⟨_,⟨b,hb,rfl⟩,?_⟩⟩
    · by_contra hn
      simp [letter, hn] at hc
    · intro hm
      simp [absent, letter, hm] at hd
  · rintro ⟨⟨_,⟨a,ha,rfl⟩,hc⟩,⟨_,⟨b,hb,rfl⟩,hd⟩⟩
    exact ⟨⟨a,ha,by simp [letter,hc]⟩,⟨b,hb,by simp [absent,letter,hd]⟩⟩

theorem separated (y c d : P) (p q : Law (Word P) K) (rich : Rich y p q)
    (lt : c < d) (hc : Varies y q c) (hd : Varies y q d) :
    freq y q d < freq y q c := by
  obtain ⟨A,hA,ca⟩ := ((varies_iff y c q).mp hc).1
  obtain ⟨B,hB,db⟩ := ((varies_iff y d q).mp hd).2
  obtain ⟨a,ha,ea⟩ := rich.join A B c hA hB
  have ac : c ∈ cut y a := by rw [ea]; simp [splice,ca]
  have ad : d ∉ cut y a := by rw [ea]; simp [splice,db,lt.not_ge]
  apply sum_lt_sum
  · intro b _
    apply mul_le_mul_of_nonneg_left _ (q.nonneg b)
    by_cases h : d ∈ cut y b
    · simp [letter,h,cut_nested y c d (not_below y c q hc) lt b h]
    simp only [letter, ite_eq_right h]
    split <;> simp
  · exact ⟨a,mem_univ _,by simp [letter,ac,ad,ha]⟩

theorem rich_varies {y : P} {p q : Law (Word P) K} (rich : Rich y p q) (c : P) :
    Varies y p c ↔ Varies y q c := by
  simp only [varies_iff, rich.same]

private theorem restrict_occurs (y : P) (p : Law (Word P) K) (X : Word P → K)
    (nn : ∀ a, 0 ≤ X a) (pos : 0 < p.mean X)
    (B : Finset P → Prop) (test : ∀ a, X a = if B (cut y a) then 1 else 0)
    (I : Finset P) :
    occurs y (restrictLaw p X nn pos) I ↔ occurs y p I ∧ B I := by
  constructor
  · rintro ⟨a,ha,rfl⟩
    change 0 < p.mass a * X a / p.mean X at ha
    rw [test] at ha
    split at ha
    · next h =>
      rw [mul_one] at ha
      exact ⟨⟨a,(p.nonneg a).lt_of_ne (fun e => by simp [← e] at ha),rfl⟩, h⟩
    · simp at ha
  · rintro ⟨⟨a,ha,rfl⟩,hb⟩
    refine ⟨a,?_,rfl⟩
    change 0 < p.mass a * X a / p.mean X
    rw [test,ite_eq_left hb,mul_one]
    exact div_pos ha pos

theorem rich_restrict (y : P) (p q : Law (Word P) K) (rich : Rich y p q)
    (X : Word P → K) (nn : ∀ a, 0 ≤ X a) (hp : 0 < p.mean X) (hq : 0 < q.mean X)
    (B : Finset P → Prop) (test : ∀ a, X a = if B (cut y a) then 1 else 0)
    (stable : ∀ I J c, B I → B J → B (splice I J c)) :
    Rich y (restrictLaw p X nn hp) (restrictLaw q X nn hq) := by
  constructor
  · intro I
    rw [restrict_occurs y p X nn hp B test, restrict_occurs y q X nn hq B test, rich.same]
  · intro I J c
    simp only [restrict_occurs y q X nn hq B test]
    exact fun hi hj => ⟨rich.join I J c hi.1 hj.1, stable I J c hi.2 hj.2⟩

/-- Conditioning paths for the positive-weight membership induction. -/
inductive CutReach (y : P) (p₀ q₀ : Law (Word P) K) :
    Law (Word P) K → Law (Word P) K → Prop where
  | base : CutReach y p₀ q₀ p₀ q₀
  | step {p q} (prev : CutReach y p₀ q₀ p q) (c : P) (X : Word P → K)
      (test : X = letter y c ∨ X = absent y c)
      (nn : ∀ a, 0 ≤ X a) (hp : 0 < p.mean X) (hq : 0 < q.mean X) :
      CutReach y p₀ q₀ (restrictLaw p X nn hp) (restrictLaw q X nn hq)

theorem cut_rich {y : P} {p₀ q₀ p q : Law (Word P) K}
    (rich : Rich y p₀ q₀) (path : CutReach y p₀ q₀ p q) : Rich y p q := by
  induction path with
  | base => exact rich
  | step _ c X test nn hp hq ih =>
    rcases test with rfl | rfl
    · exact rich_restrict y _ _ ih _ nn hp hq (fun I => c ∈ I)
        (fun a => by simp [letter]) (fun _ _ _ _ h => mem_union.mpr (.inl h))
    · apply rich_restrict y _ _ ih _ nn hp hq (fun I => c ∉ I)
      · intro a
        by_cases h : c ∈ cut y a <;> simp [absent,letter,h]
      · intro I J d hi hj
        simp [splice,hi,hj]

private theorem varies_of_drop (y c : P) (p q : Law (Word P) K)
    (rich : Rich y p q) (drop : freq y p c < freq y q c) : Varies y p c := by
  have pos : 0 < q.mean (letter y c) := (freq_bounds y c p).1.trans_lt drop
  obtain ⟨a,ha,hc⟩ := (positive_iff q _ (fun a => (letter_bounds y c a).1)).mp pos
  obtain ⟨b,hb,eq⟩ := (rich.same _).mpr ⟨a,ha,rfl⟩
  refine ⟨(positive_iff p _ (fun a => (letter_bounds y c a).1)).mpr ⟨b,hb,?_⟩,
    drop.trans_le (freq_bounds y c q).2⟩
  unfold letter at hc ⊢
  rw [eq]
  exact hc

theorem membership_of_isolated (y : P) (p₀ q₀ : Law (Word P) K)
    (rich : Rich y p₀ q₀)
    (isolated : ∀ p q, CutReach y p₀ q₀ p q → ∀ c, Varies y p c → Isolated y p c →
      freq y q c ≤ freq y p c)
    (p q : Law (Word P) K) (path : CutReach y p₀ q₀ p q) (c : P) :
    freq y q c ≤ freq y p c := by
  induction n : (atoms p).card using Nat.strong_induction_on generalizing p q c with
  | ind n ih =>
    have r := cut_rich rich path
    have branch (u v : P) (X : Word P → K) (test : X = letter y u ∨ X = absent y u)
        (nn : ∀ a, 0 ≤ X a) (hp : 0 < p.mean X) (hq : 0 < q.mean X)
        (small : p.mean X < 1) : OnBranch p q X y v := by
      have binary (a) : X a = 0 ∨ X a = 1 := by
        rcases test with rfl | rfl <;> by_cases h : u ∈ cut y a <;> simp [absent,letter,h]
      have lt := fewer_atoms p (restrictLaw p X nn hp) X binary small rfl
      exact ⟨_,_,rfl,rfl,ih _ (lt.trans_eq n) _ _ (.step path u X test nn hp hq) v rfl⟩
    have pair (u v : P) (hu : Varies y p u) (hv : Varies y p v) (lt : u < v) :
        freq y q u ≤ freq y p u ∧ freq y q v ≤ freq y p v := by
      have qu := (rich_varies r u).mp hu
      have qv := (rich_varies r v).mp hv
      apply comparable_order y u v p q lt hu hv qu qv (separated y u v p q r lt qu qv)
      · exact branch u v _ (.inl rfl) (fun a => (letter_bounds y u a).1) hu.1 qu.1 hu.2
      · apply branch v u _ (.inr rfl) (fun a => sub_nonneg.mpr (letter_bounds y v a).2)
        · rw [absent_mean]; exact sub_pos.mpr hv.2
        · rw [absent_mean]; exact sub_pos.mpr qv.2
        · rw [absent_mean]; exact sub_lt_self _ hv.1
    by_contra! drop
    have hc := varies_of_drop y c p q r drop
    apply drop.not_ge (isolated p q path c hc ?_)
    intro d hd
    exact ⟨fun h => drop.not_ge (pair c d hc hd h).1,
      fun h => drop.not_ge (pair d c hd hc h).2⟩


def Free (y c : P) := ¬ c ≤ y ∧ ¬ y ≤ c

def CutIdeal (y : P) (I : Finset P) :=
  (∀ a ∈ I, Free y a) ∧ (∀ a ∈ I, ∀ b, Free y b → b ≤ a → b ∈ I)

theorem cut_ideal (y : P) (a : Word P) : CutIdeal y (cut y a) := by
  constructor
  · intro c hc
    obtain ⟨h₁,h₂,_⟩ := (mem_cut a c y).mp hc
    exact ⟨h₁,h₂⟩
  · intro c hc d hd le
    rcases le.eq_or_lt with eq | lt
    · exact eq.symm ▸ hc
    exact cut_nested y d c hd.1 lt a hc

omit [Fintype P] in
theorem splice_ideal {y : P} {A B : Finset P} (ha : CutIdeal y A)
    (hb : CutIdeal y B) (c : P) : CutIdeal y (splice A B c) := by
  constructor
  · intro u hu
    rcases mem_union.mp hu with h | h
    · exact hb.1 u h
    exact ha.1 u (mem_filter.mp h).1
  · intro u hu v hv le
    rcases mem_union.mp hu with h | h
    · exact mem_union.mpr (.inl (hb.2 _ h _ hv le))
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    exact mem_union.mpr (.inr (mem_filter.mpr ⟨ha.2 _ h₁ _ hv le, le.trans h₂⟩))

omit [IsStrictOrderedRing K] in
theorem rich_of_full (y : P) (p q : Law (Word P) K)
    (full : ∀ I, CutIdeal y I → occurs y p I ∧ occurs y q I) : Rich y p q := by
  constructor
  · intro I
    constructor
    · rintro ⟨a,_,rfl⟩
      exact (full _ (cut_ideal y a)).2
    · rintro ⟨a,_,rfl⟩
      exact (full _ (cut_ideal y a)).1
  · rintro _ _ c ⟨a,_,rfl⟩ ⟨b,_,rfl⟩
    exact (full _ (splice_ideal (cut_ideal y a) (cut_ideal y b) c)).2

variable {S : Type} [Fintype S]

private theorem average (p q : Law S K) (L U : S → K) (R : S → S → Prop)
    (e : Diagonal.Edge p.mass q.mass R) (cmp : ∀ a b, R a b → L a ≤ U b) :
    p.mean L ≤ q.mean U := by
  calc
    _ = ∑ a, ∑ b, e.mass a b * L a := by simp only [← sum_mul,e.row,Law.mean]
    _ ≤ ∑ a, ∑ b, e.mass a b * U b := by
      refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
      rcases (e.nn a b).eq_or_lt with hz | pos
      · simp [← hz]
      exact mul_le_mul_of_nonneg_left (cmp a b (e.legal a b pos)) pos.le
    _ = _ := by rw [sum_comm]; simp only [← sum_mul,e.col,Law.mean]

/-- Restoration data for an isolated letter. The auxiliary states can be
cuts or words of the deletion poset, independently of the original type. -/
structure Restoration (y c : P) (p q : Law (Word P) K) (S : Type) [Fintype S] where
  lower : Law S K
  upper : Law S K
  rel : S → S → Prop
  edge : Diagonal.Edge lower.mass upper.mass rel
  Lq : S → K
  Lp : S → K
  Rq : S → K
  Rp : S → K
  left : ∀ a b, rel a b → Lq a ≤ Lp b
  right : ∀ a b, rel a b → Rp b ≤ Rq a
  nnL : ∀ a, 0 ≤ Lq a
  nnR : ∀ a, 0 ≤ Rp a
  posQ : 0 < lower.mean Lq + lower.mean Rq
  posP : 0 < upper.mean Lp + upper.mean Rp
  restoreQ : freq y q c = lower.mean Lq / (lower.mean Lq + lower.mean Rq)
  restoreP : freq y p c = upper.mean Lp / (upper.mean Lp + upper.mean Rp)

theorem restored_order {y c : P} {p q : Law (Word P) K} (r : Restoration y c p q S) :
    freq y q c ≤ freq y p c := by
  have left := average _ _ _ _ _ r.edge r.left
  let rev : Diagonal.Edge r.upper.mass r.lower.mass (fun b a => r.rel a b) :=
    ⟨fun b a => r.edge.mass a b, fun b a => r.edge.nn a b, r.edge.col, r.edge.row,
      fun b a => r.edge.legal a b⟩
  have right := average _ _ r.Rp r.Rq _ rev (fun b a => r.right a b)
  have l : 0 ≤ r.lower.mean r.Lq :=
    sum_nonneg fun a _ => mul_nonneg (r.lower.nonneg a) (r.nnL a)
  have u : 0 ≤ r.upper.mean r.Rp :=
    sum_nonneg fun a _ => mul_nonneg (r.upper.nonneg a) (r.nnR a)
  rw [r.restoreQ, r.restoreP, div_le_div_iff₀ r.posQ r.posP]
  linarith only [mul_le_mul left right u (l.trans left)]


theorem positive_membership (y : P) (p q : Law (Word P) K)
    (full : ∀ I, CutIdeal y I → occurs y p I ∧ occurs y q I)
    (restore : ∀ p' q', CutReach y p q p' q' → ∀ c, Varies y p' c → Isolated y p' c →
      ∃ (D : Type) (_ : Fintype D), Nonempty (Restoration y c p' q' D))
    (c : P) : q.mean (letter y c) ≤ p.mean (letter y c) := by
  refine membership_of_isolated y p q (rich_of_full y p q full) ?_ p q .base c
  intro p' q' path d varies isolated
  obtain ⟨D,inst,⟨r⟩⟩ := restore p' q' path d varies isolated
  exact restored_order r

end
end SharpPoset
