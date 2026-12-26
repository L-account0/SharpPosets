module

public import RestoreMean

@[expose] public section

/-! Section 4. Conditioning by adjoining one comparison to a finite order. -/
namespace SharpPoset
open Finset HallStep
open scoped Classical
noncomputable section
variable {P K : Type} [PartialOrder P] [Fintype P]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K] {x y z u v : P} {i j : ℕ}

def Forced {P : Type} [PartialOrder P] {u v : P} (_ : ¬ v ≤ u) := P

namespace Forced
variable (h : ¬ v ≤ u)

instance : Fintype (Forced h) := inferInstanceAs (Fintype P)

def old : P ≃ Forced h := ⟨fun a => a,fun a => a,fun _ => rfl,fun _ => rfl⟩

instance : PartialOrder (Forced h) where
  le a b := (old h).symm a ≤ (old h).symm b ∨ (old h).symm a ≤ u ∧ v ≤ (old h).symm b
  le_refl _ := .inl le_rfl
  le_trans a b c := by
    rintro (ab | ⟨au,vb⟩) (bc | ⟨bu,vc⟩)
    · exact .inl (ab.trans bc)
    · exact .inr ⟨ab.trans bu,vc⟩
    · exact .inr ⟨au,vb.trans bc⟩
    · exact .inr ⟨au,vc⟩
  le_antisymm a b := by
    rintro (ab | ⟨au,vb⟩) (ba | ⟨bu,va⟩)
    · exact (old h).symm.injective (le_antisymm ab ba)
    · exact (h (va.trans (ab.trans bu))).elim
    · exact (h (vb.trans (ba.trans au))).elim
    · exact (h (vb.trans bu)).elim

omit [Fintype P] in
theorem le (a b : P) : old h a ≤ old h b ↔ a ≤ b ∨ a ≤ u ∧ v ≤ b := Iff.rfl

omit [Fintype P] in
theorem strict : StrictMono (old h) := fun _ _ l =>
  lt_of_le_of_ne ((le h _ _).mpr (.inl l.le)) ((old h).injective.ne l.ne)

omit [Fintype P] in
theorem added : old h u < old h v :=
  lt_of_le_of_ne ((le h _ _).mpr (.inr ⟨le_rfl,le_rfl⟩))
    ((old h).injective.ne (fun e => h e.ge))

def forget (w : Word (Forced h)) : Word P := relabel (old h) (strict h) w

def words : Word (Forced h) ≃ {w : Word P // pos w u < pos w v} where
  toFun w := ⟨forget h w,pos_lt w (added h)⟩
  invFun w := by
    refine ⟨fun a => w.val.val ((old h).symm a),
      w.val.property.1.comp (old h).symm.injective,?_⟩
    intro a b lt
    have ne := (old h).symm.injective.ne lt.ne
    rcases lt.le with ab | ⟨au,vb⟩
    · exact w.val.property.2 (lt_of_le_of_ne ab ne)
    have mono := w.val.property.2.monotone
    exact lt_of_le_of_lt (mono au) (lt_of_lt_of_le
      (show w.val.val u < w.val.val v from w.property) (mono vb))
  left_inv _ := rfl
  right_inv _ := rfl

theorem rank_eq (w : Word (Forced h)) (a : P) :
    rank (forget h w) a = rank w (old h a) := by rw [rank_pos,rank_pos]; rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem weight_eq (w : Word (Forced h)) (g : ℤ → K) (x y z : P) (i j : ℕ) :
    weight x y z g i j (forget h w) =
      weight (old h x) (old h y) (old h z) g i j w := by
  simp only [weight,gaps,rank_eq]
  congr 1

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem sum_words (F : Word P → K) :
    ∑ w : Word (Forced h), F (forget h w) =
      ∑ w : Word P, if pos w u < pos w v then F w else 0 := by
  rw [← sum_filter,sum_subtype _ (p := fun w : Word P => pos w u < pos w v)
    (fun _ => mem_filter.trans (and_iff_right (mem_univ _)))]
  exact Fintype.sum_equiv (words h) _ _ (fun _ => rfl)

theorem regular (reg : Regular x y z i j)
    (hu : x ≤ u → y ≤ u) (hv : v ≤ z → v ≤ y) (vx : ¬ v ≤ x) (zu : ¬ z ≤ u) :
    Regular (old h x) (old h y) (old h z) i j := by
  have xy := (reg.left y).mpr le_rfl
  have yz := (reg.right y).mpr le_rfl
  constructor
  · intro a
    obtain ⟨a,rfl⟩ := (old h).surjective a
    constructor
    · intro l
      rcases (le h _ _).mp l.le with xa | ⟨xu,va⟩
      · exact (le h _ _).mpr (.inl ((reg.left _).mp (lt_of_le_of_ne xa
          (fun e => l.ne (congrArg (old h) e)))))
      exact (le h _ _).mpr (.inr ⟨hu xu,va⟩)
    exact fun m => (strict h xy).trans_le m
  · intro a
    obtain ⟨a,rfl⟩ := (old h).surjective a
    constructor
    · intro l
      rcases (le h _ _).mp l.le with az | ⟨au,vz⟩
      · exact (le h _ _).mpr (.inl ((reg.right _).mp (lt_of_le_of_ne az
          (fun e => l.ne (congrArg (old h) e)))))
      exact (le h _ _).mpr (.inr ⟨au,hv vz⟩)
    exact fun m => m.trans_lt (strict h yz)
  · apply reg.roomL.trans
    rw [← card_image_of_injective _ (old h).injective]
    apply card_le_card
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    obtain ⟨_,by',bx,xb⟩ := mem_filter.mp hb
    refine mem_filter.mpr ⟨mem_univ _,strict h by',?_,?_⟩
    · exact fun l => ((le h _ _).mp l).elim bx (fun m => vx m.2)
    · exact fun l => ((le h _ _).mp l).elim xb (fun m =>
        h (m.2.trans (by'.le.trans (hu m.1))))
  · apply reg.roomR.trans
    rw [← card_image_of_injective _ (old h).injective]
    apply card_le_card
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    obtain ⟨_,yb,bz,zb⟩ := mem_filter.mp hb
    refine mem_filter.mpr ⟨mem_univ _,strict h yb,?_,?_⟩
    · exact fun l => ((le h _ _).mp l).elim bz (fun m =>
        h ((hv m.2).trans (yb.le.trans m.1)))
    · exact fun l => ((le h _ _).mp l).elim zb (fun m => zu m.1)

theorem regular_before (reg : Regular x v z i j) (fr : Free v u) :
    Regular (old h x) (old h v) (old h z) i j := by
  have xv := (reg.left v).mpr le_rfl
  have vz := (reg.right v).mpr le_rfl
  exact regular h reg (fun l => (reg.left u).mp (lt_of_le_of_ne l
    (fun e => fr.1 (e ▸ xv.le)))) (fun _ => le_rfl) xv.not_ge
    (fun l => h (vz.le.trans l))

theorem regular_after (reg : Regular x u z i j) (fr : Free u v) :
    Regular (old h x) (old h u) (old h z) i j := by
  have xu := (reg.left u).mpr le_rfl
  have uz := (reg.right u).mpr le_rfl
  exact regular h reg (fun _ => le_rfl) (fun l => (reg.right v).mp (lt_of_le_of_ne l
    (fun e => fr.2 (e.symm ▸ uz.le)))) (fun l => h (l.trans xu.le)) uz.not_ge

def widthAt (y : P) := (univ.filter fun c => Free y c).card

theorem smaller (c : P) (fr : Free y c) (fixed : ¬ Free (old h y) (old h c)) :
    widthAt (old h y) < widthAt y := by
  unfold widthAt
  rw [← card_image_of_injective _ (old h).injective]
  apply card_lt_card
  constructor
  · intro a ha
    obtain ⟨b,rfl⟩ := (old h).surjective a
    obtain ⟨_,l,r⟩ := mem_filter.mp ha
    exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,
      fun m => l ((le h _ _).mpr (.inl m)),fun m => r ((le h _ _).mpr (.inl m))⟩)
  · intro sub
    exact fixed (mem_filter.mp (sub (mem_image_of_mem (old h)
      (mem_filter.mpr ⟨mem_univ c,fr⟩)))).2

variable (w : ℤ → K) (hw : ∀ t, 0 ≤ w t) (X : Word P → K)
  (ht : ∀ f, X f = if pos f u < pos f v then 1 else 0)

include ht in
omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem branch_sum (x y z : P) (i j : ℕ) (F : Word P → K) :
    ∑ f, weight x y z w i j f * X f * F f =
      ∑ g, weight (old h x) (old h y) (old h z) w i j g * F (forget h g) := by
  have eq := sum_words h (fun f => weight x y z w i j f * F f)
  simp only [weight_eq] at eq
  rw [eq]
  · simp only [ht]
    apply sum_congr rfl
    intro f _
    split <;> simp


include ht in
theorem branch_table (pos : 0 < table x y z w i j) :
    table x y z w i j * (wordLaw x y z w hw i j pos).mean X =
      table (old h x) (old h y) (old h z) w i j := by
  have eq := branch_sum h w X ht x y z i j (fun _ => 1)
  simp only [mul_one] at eq
  rw [Law.mean,mul_sum,← show _ = table (old h x) (old h y) (old h z) w i j from eq]
  apply sum_congr rfl
  intro f _
  rw [← mul_assoc]
  exact congrArg (· * X f) (mul_div_cancel₀ _ pos.ne')

include ht in
theorem branch_freq (pos : 0 < table x y z w i j)
    (nn : ∀ f, 0 ≤ X f) (px : 0 < (wordLaw x y z w hw i j pos).mean X)
    (big : 0 < table (old h x) (old h y) (old h z) w i j)
    (a : P) (fr : Free y a) (fr' : Free (old h y) (old h a)) :
    freq y (restrictLaw (wordLaw x y z w hw i j pos) X nn px) a =
      freq (old h y) (wordLaw (old h x) (old h y) (old h z) w hw i j big) (old h a) := by
  have same (g : Word (Forced h)) :
      letter (K := K) y a (forget h g) = letter (old h y) (old h a) g := by
    have eq : a ∈ cut y (forget h g) ↔ old h a ∈ cut (old h y) g := by
      rw [mem_cut,mem_cut]
      simp only [fr.1,fr.2,fr'.1,fr'.2]
      rfl
    simp only [letter,eq]
  apply mul_left_cancel₀ big.ne'
  unfold freq Law.mean
  rw [mul_sum,mul_sum]
  refine Eq.trans ?_ ((branch_sum h w X ht x y z i j (letter y a)).trans ?_)
  · apply sum_congr rfl
    intro f _
    rw [← mul_assoc,← branch_table h w hw X ht pos]
    simp only [restrictLaw,conditioned]
    rw [mul_assoc (table x y z w i j),mul_div_cancel₀ _ px.ne',← mul_assoc]
    exact congrArg (· * letter y a f) (congrArg (· * X f) (mul_div_cancel₀ _ pos.ne'))
  · apply sum_congr rfl
    intro g _
    rw [same,← mul_assoc]
    exact congrArg (· * letter (old h y) (old h a) g) (mul_div_cancel₀ _ big.ne').symm

end Forced

theorem edge_frequency (y c : P) (p q : Law (Word P) K)
    (e : Diagonal.Edge p.mass q.mass (move y)) : freq y p c ≤ freq y q c := by
  calc
    _ = ∑ a, ∑ b, e.mass a b * letter y c a := by simp only [← sum_mul,e.row,freq,Law.mean]
    _ ≤ ∑ a, ∑ b, e.mass a b * letter y c b := by
      refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
      rcases (e.nn a b).eq_or_lt with hz | pos
      · simp [← hz]
      apply mul_le_mul_of_nonneg_left _ pos.le
      by_cases m : c ∈ cut y a
      · simp [letter,m,(e.legal a b pos).1 m]
      simpa [letter,m] using (letter_bounds (K := K) y c b).1
    _ = _ := by rw [sum_comm]; simp only [← sum_mul,e.col,freq,Law.mean]

namespace Forced
variable (h : ¬ v ≤ u) (w : ℤ → K) (hw : ∀ t, 0 ≤ w t)

theorem on_branch
    (hp : 0 < table x y z w (i+1) j) (hq : 0 < table x y z w i (j+1))
    (X : Word P → K) (ht : ∀ f, X f = if pos f u < pos f v then 1 else 0)
    (nn : ∀ f, 0 ≤ X f)
    (px : 0 < (wordLaw x y z w hw (i+1) j hp).mean X)
    (qx : 0 < (wordLaw x y z w hw i (j+1) hq).mean X)
    (a : P) (fr : Free y a) (fr' : Free (old h y) (old h a))
    (adj : Restore.EdgeAt (old h x) (old h y) (old h z) w i j) :
    OnBranch (wordLaw x y z w hw (i+1) j hp) (wordLaw x y z w hw i (j+1) hq) X y a := by
  have p := (mul_pos hp px).trans_eq (branch_table h w hw X ht hp)
  have q := (mul_pos hq qx).trans_eq (branch_table h w hw X ht hq)
  obtain ⟨e⟩ := adj q p
  refine ⟨restrictLaw _ _ nn px,restrictLaw _ _ nn qx,rfl,rfl,?_⟩
  rw [branch_freq h w hw X ht hq nn qx q a fr fr',branch_freq h w hw X ht hp nn px p a fr fr']
  exact edge_frequency _ _ _ _ e

end Forced

open Forced

def Smaller (y : P) (w : ℤ → K) (i j : ℕ) :=
  ∀ (Q : Type) [PartialOrder Q] [Fintype Q] (a b e : Q), Regular a b e i j →
    widthAt b < widthAt y → Restore.EdgeAt a b e w i j

theorem free_varies (p : Law (Word P) K) (full : ∀ I, CutIdeal y I → occurs y p I)
    (fr : Free y u) : Varies y p u := by
  let I := univ.filter fun a => Free y a ∧ a ≤ u
  have ideal : CutIdeal y I := by
    refine ⟨fun _ m => (mem_filter.mp m).2.1,?_⟩
    intro a ha b fb ba
    exact mem_filter.mpr ⟨mem_univ _,fb,ba.trans (mem_filter.mp ha).2.2⟩
  exact (varies_iff y u p).mpr
    ⟨⟨I,full _ ideal,mem_filter.mpr ⟨mem_univ _,fr,le_rfl⟩⟩,
      ⟨∅,full _ (by simp [CutIdeal]),notMem_empty _⟩⟩

theorem pair_step (reg : Regular x y z i j) (w : ℤ → K) (hw : ∀ t, 0 < w t)
    (pi : 1 ≤ i) (pj : 1 ≤ j) (ih : Smaller y w i j)
    (hp : 0 < table x y z w (i+1) j) (hq : 0 < table x y z w i (j+1))
    (fu : Free y u) (fv : Free y v) (lt : u < v) :
    let p := wordLaw x y z w (fun t => (hw t).le) (i+1) j hp
    let q := wordLaw x y z w (fun t => (hw t).le) i (j+1) hq
    freq y q u ≤ freq y p u ∧ freq y q v ≤ freq y p v := by
  let nn := fun t => (hw t).le
  let p := wordLaw x y z w nn (i+1) j hp
  let q := wordLaw x y z w nn i (j+1) hq
  have fp : ∀ I, CutIdeal y I → occurs y p I :=
    full_support reg w hw _ _ (by omega) le_rfl pj (by omega) hp
  have fq : ∀ I, CutIdeal y I → occurs y q I :=
    full_support reg w hw _ _ pi (by omega) (by omega) le_rfl hq
  have pu := free_varies p fp fu
  have pv := free_varies p fp fv
  have qu := free_varies q fq fu
  have qv := free_varies q fq fv
  have rich := rich_of_full y p q (fun I hi => ⟨fp I hi,fq I hi⟩)
  apply comparable_order y u v p q lt pu pv qu qv (separated y u v p q rich lt qu qv)
  · have test (f : Word P) : letter (K := K) y u f = if pos f u < pos f y then 1 else 0 := by
      have m : u ∈ cut y f ↔ pos f u < pos f y := by
        rw [mem_cut]
        exact ⟨fun l => l.2.2,fun l => ⟨fu.1,fu.2,l⟩⟩
      simp only [letter,m]
    have free : Free (old fu.2 y) (old fu.2 v) := by
      rw [Free,Forced.le,Forced.le]
      exact ⟨fun l => l.elim fv.1 (fun m => lt.not_ge m.1),
        fun l => l.elim fv.2 (fun m => fu.2 m.1)⟩
    exact on_branch fu.2 w nn hp hq _ test (fun f => (letter_bounds y u f).1)
      pu.1 qu.1 v fv free (ih _ _ _ _ (regular_before fu.2 reg fu)
        (Forced.smaller fu.2 u fu (fun f => f.1 (added fu.2).le)))
  · have test (f : Word P) : absent (K := K) y v f = if pos f y < pos f v then 1 else 0 := by
      have ne : pos f y ≠ pos f v := fun e => fv.2 (pos_inj f e).le
      have m : v ∈ cut y f ↔ pos f v < pos f y := by
        rw [mem_cut]
        exact ⟨fun l => l.2.2,fun l => ⟨fv.1,fv.2,l⟩⟩
      rcases lt_or_gt_of_ne ne with l | l <;> simp [absent,letter,m,l,l.asymm]
    have free : Free (old fv.1 y) (old fv.1 u) := by
      rw [Free,Forced.le,Forced.le]
      exact ⟨fun l => l.elim fu.1 (fun m => fv.1 m.2),
        fun l => l.elim fu.2 (fun m => lt.not_ge m.2)⟩
    apply on_branch fv.1 w nn hp hq _ test (fun f =>
      sub_nonneg.mpr (letter_bounds y v f).2) _ _ u fu free
      (ih _ _ _ _ (regular_after fv.1 reg fv) (Forced.smaller fv.1 v fv (fun f => f.2 (added fv.1).le)))
    · rw [absent_mean]; exact sub_pos.mpr pv.2
    · rw [absent_mean]; exact sub_pos.mpr qv.2

theorem deletion_smaller {c : P} (b : Without c) (hc : Free b.val c) :
    widthAt b < widthAt b.val := by
  unfold widthAt
  rw [← card_image_of_injective _ (@Subtype.val_injective P (fun a => a ≠ c))]
  apply card_lt_card
  constructor
  · intro a ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
    have f := (mem_filter.mp hv).2
    exact mem_filter.mpr ⟨mem_univ _,f.1,f.2⟩
  · intro sub
    obtain ⟨v,_,eq⟩ := mem_image.mp (sub (mem_filter.mpr ⟨mem_univ c,hc⟩))
    exact v.property eq

/-- The Section 4 membership induction step. Only smaller numbers of
letters incomparable to the middle mark are used. -/
theorem membership_step (reg : Regular x y z i j) (w : ℤ → K) (hw : ∀ t, 0 < w t)
    (lc : LogConcave w) (pi : 1 ≤ i) (pj : 1 ≤ j) (ih : Smaller y w i j)
    (hp : 0 < table x y z w (i+1) j) (hq : 0 < table x y z w i (j+1)) (c : P) :
    freq y (wordLaw x y z w (fun t => (hw t).le) i (j+1) hq) c ≤
    freq y (wordLaw x y z w (fun t => (hw t).le) (i+1) j hp) c := by
  by_cases fc : Free y c
  · by_cases iso : Restore.Alone y c
    · have xy := (reg.left y).mpr le_rfl
      have yz := (reg.right y).mpr le_rfl
      let a : Without c := ⟨x,fun e => fc.1 (e ▸ xy.le)⟩
      let b : Without c := ⟨y,fun e => fc.1 e.ge⟩
      let d : Without c := ⟨z,fun e => fc.2 (e ▸ yz.le)⟩
      have small := Restore.deletion_regular (a := a) (b := b) (e := d) reg fc
      exact Restore.from_deletion (a := a) (b := b) (e := d) reg iso hw lc pi pj
        (ih _ a b d small (deletion_smaller b fc)) hq hp
    · by_contra! drop
      apply iso
      exact ⟨fc,fun d fd =>
        ⟨fun lt => drop.not_ge (pair_step reg w hw pi pj ih hp hq fc fd lt).1,
          fun lt => drop.not_ge (pair_step reg w hw pi pj ih hp hq fd fc lt).2⟩⟩
  · have eq : letter (K := K) y c = fun _ => 0 := by
      funext f
      have no : c ∉ cut y f := fun m => fc ((cut_ideal y f).1 _ m)
      simp [letter,no]
    simp [freq,eq,Law.mean]

end
end SharpPoset
