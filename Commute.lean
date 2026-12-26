module

public import OneMark
public import Stationary

@[expose] public section

/-! Section 3. Connectivity of a fixed-rank fibre under commuting exchanges. -/
namespace SharpPoset.Commute
open Finset
open scoped Classical
noncomputable section
variable {P : Type} [PartialOrder P] [Fintype P] {f g : Word P} {a b : P}

/-- The earlier letter has no successor up to and including the later one,
and the later letter has no predecessor back to and including the earlier one. -/
structure Clear (f : Word P) (a b : P) : Prop where
  lt : pos f a < pos f b
  right : ∀ c, a < c → pos f b < pos f c
  left : ∀ c, c < b → pos f c < pos f a

def exchange (h : Clear f a b) : Word P := by
  refine ⟨f.val ∘ Equiv.swap a b, f.property.1.comp (Equiv.swap a b).injective, ?_⟩
  intro c d cd
  change pos f (Equiv.swap a b c) < pos f (Equiv.swap a b d)
  have lt := h.lt
  have e := pos_lt f cd
  by_cases ca : c = a
  · subst c
    have := h.right d cd
    rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne cd.ne.symm
      (fun eq => by subst d; omega)]
    assumption
  by_cases db : d = b
  · subst d
    have := h.left c cd
    rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne ca cd.ne]
    assumption
  by_cases cb : c = b
  · subst c
    by_cases da : d = a
    · subst d; omega
    rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne da db]
    omega
  rw [Equiv.swap_apply_of_ne_of_ne ca cb]
  by_cases da : d = a
  · subst d
    rw [Equiv.swap_apply_left]
    omega
  rw [Equiv.swap_apply_of_ne_of_ne da db]
  exact e

theorem exchange_pos (h : Clear f a b) (c : P) :
    pos (exchange h) c = pos f (Equiv.swap a b c) := rfl

def Agrees (f g : Word P) (n : ℕ) :=
  ∀ c, pos g c < n → pos f c = pos g c

theorem advance (fixed : Agrees f g (pos g b)) (late : pos g b < pos f b) :
    ∃ a, pos g b ≤ pos f a ∧ pos f b ≤ pos g a ∧ Clear f a b := by
  let S := (earlier f b).filter fun c => pos f b ≤ pos g c
  have ne : S.Nonempty := by
    by_contra hn
    have sub : earlier f b ⊆ initialSet g (pos f b) := by
      intro c hc
      exact mem_filter.mpr ⟨mem_univ _,lt_of_not_ge fun le => hn ⟨c,mem_filter.mpr ⟨hc,le⟩⟩⟩
    have strict : earlier f b ⊂ initialSet g (pos f b) :=
      ⟨sub,fun h => (lt_irrefl (f.val b)) (mem_filter.mp
        (h (mem_filter.mpr ⟨mem_univ b,late⟩))).2⟩
    have := card_lt_card strict
    rw [earlier_card,initialSet_size _ _ (pos_bound f b).le] at this
    exact lt_irrefl _ this
  obtain ⟨a,ha,maximal⟩ := exists_max_image S (pos f) ne
  obtain ⟨ea,ga⟩ := mem_filter.mp ha
  have ab : pos f a < pos f b := (mem_filter.mp ea).2
  have before (c : P) (hc : pos f c < pos g b) : pos g c = pos f c := by
    obtain ⟨d,hd⟩ := at_pos g (pos f c) (pos_bound f c)
    have eq := fixed d (hd.trans_lt hc)
    exact (pos_inj f (eq.trans hd) : d = c) ▸ hd
  have ba : pos g b ≤ pos f a := le_of_not_gt fun h => by have := before a h; omega
  refine ⟨a,ba,ga,ab,?_,?_⟩
  · intro c ac
    have fc := pos_lt f ac
    have gc := pos_lt g ac
    rcases lt_trichotomy (pos f b) (pos f c) with h|h|h
    · exact h
    · have := pos_inj f h
      subst c
      omega
    exact (fc.not_ge (maximal c (mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,h⟩,by omega⟩))).elim
  intro c cb
  have gc := pos_lt g cb
  exact (fixed c gc).trans_lt (gc.trans_le ba)


/-- Closure under exchanges forces a predicate to contain the entire
fibre. The set of marked letters can be arbitrary for this step. -/
theorem connected (M : Set P) (D : Word P → Prop) (start : D f)
    (same : ∀ c ∈ M, pos f c = pos g c)
    (closed : ∀ (u : Word P) (a b : P) (h : Clear u a b),
      a ∉ M → b ∉ M → D u → D (exchange h)) : D g := by
  have reach (n : ℕ) : ∃ u, D u ∧ (∀ c ∈ M, pos u c = pos g c) ∧ Agrees u g n := by
    induction n with
    | zero => exact ⟨f,start,same,fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ n ih =>
      by_cases hn : n < Fintype.card P
      · obtain ⟨b,hb⟩ := at_pos g n hn
        let S := univ.filter fun u : Word P =>
          D u ∧ (∀ c ∈ M, pos u c = pos g c) ∧ Agrees u g n
        have ne : S.Nonempty := by
          obtain ⟨u,hu⟩ := ih
          exact ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
        obtain ⟨u,hu,best⟩ := exists_min_image S (fun v => pos v b) ne
        obtain ⟨du,marks,prior⟩ := (mem_filter.mp hu).2
        have eq : pos u b = pos g b := by
          rcases lt_trichotomy (pos u b) (pos g b) with lt|eq|late
          · obtain ⟨c,hc⟩ := at_pos g (pos u b) (pos_bound u b)
            have ce := prior c (by omega)
            have := pos_inj u (ce.trans hc)
            subst c
            omega
          · exact eq
          obtain ⟨a,lo,up,h⟩ := advance (by rw [hb]; exact prior) late
          have ab := h.lt
          have am : a ∉ M := fun m => by have := marks a m; omega
          have bm : b ∉ M := fun m => late.ne (marks b m).symm
          have mem : exchange h ∈ S := by
            refine mem_filter.mpr ⟨mem_univ _,closed u a b h am bm du,?_,?_⟩
            · intro c cm
              rw [exchange_pos,Equiv.swap_apply_of_ne_of_ne
                (fun (e : c = a) => am (e ▸ cm)) (fun (e : c = b) => bm (e ▸ cm)),marks c cm]
            intro c hc
            rw [exchange_pos,Equiv.swap_apply_of_ne_of_ne
              (fun (e : c = a) => by subst c; omega) (fun (e : c = b) => by subst c; omega),prior c hc]
          have le := best _ mem
          change pos u b ≤ pos (exchange h) b at le
          rw [exchange_pos,Equiv.swap_apply_right] at le
          exact (ab.not_ge le).elim
        refine ⟨u,du,marks,?_⟩
        intro c hc
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hc) with lt|e
        · exact prior c lt
        exact (pos_inj g (e.trans hb.symm) : c = b).symm ▸ eq
      obtain ⟨u,du,marks,prior⟩ := ih
      exact ⟨u,du,marks,fun c _ => prior c ((pos_bound g c).trans_le (le_of_not_gt hn))⟩
  obtain ⟨u,du,_,e⟩ := reach (Fintype.card P)
  have eq : u = g := Subtype.ext (funext fun c => Fin.ext (e c (pos_bound g c)))
  exact eq ▸ du

/-- No unmarked letter is forced strictly between two marks. -/
def Loose (M : Set P) :=
  ∀ u ∈ M, ∀ v ∈ M, ∀ c, u < c → c < v → c ∈ M

/-- An intervening unmarked letter has an extremal predecessor or
successor in the open interval which is itself unmarked. -/
theorem pivot {M : Set P} (loose : Loose M) (h : Clear f a b)
    (c : P) (free : c ∉ M) (ac : pos f a < pos f c) (cb : pos f c < pos f b) :
    ∃ v, v ∉ M ∧ pos f a < pos f v ∧ pos f v < pos f b ∧
      (Clear f a v ∨ Clear f v b) := by
  let L := univ.filter fun d => pos f a < pos f d ∧ d ≤ c
  let R := univ.filter fun d => pos f d < pos f b ∧ c ≤ d
  obtain ⟨u,hu,minimal⟩ := exists_min_image L (pos f)
    ⟨c,mem_filter.mpr ⟨mem_univ _,ac,le_rfl⟩⟩
  obtain ⟨v,hv,maximal⟩ := exists_max_image R (pos f)
    ⟨c,mem_filter.mpr ⟨mem_univ _,cb,le_rfl⟩⟩
  obtain ⟨au,uc⟩ := (mem_filter.mp hu).2
  obtain ⟨vb,cv⟩ := (mem_filter.mp hv).2
  have ub : pos f u < pos f b := lt_of_le_of_lt (f.property.2.monotone uc) cb
  have av : pos f a < pos f v := lt_of_lt_of_le ac (f.property.2.monotone cv)
  by_cases um : u ∈ M
  · have vm : v ∉ M := by
      intro vm
      exact free (loose u um v vm c (uc.lt_of_ne (fun e => free (e ▸ um)))
        (cv.lt_of_ne (fun e => free (e.symm ▸ vm))))
    refine ⟨v,vm,av,vb,.inr ⟨vb,?_,fun d db => (h.left d db).trans av⟩⟩
    intro d vd
    rcases lt_trichotomy (pos f b) (pos f d) with lt|eq|lt
    · exact lt
    · have := pos_inj f eq
      subst d
      exact (av.not_ge (h.left v vd).le).elim
    exact ((pos_lt f vd).not_ge (maximal d
      (mem_filter.mpr ⟨mem_univ _,lt,cv.trans vd.le⟩))).elim
  refine ⟨u,um,au,ub,.inl ⟨au,fun d ad => ub.trans (h.right d ad),?_⟩⟩
  intro d du
  rcases lt_trichotomy (pos f d) (pos f a) with lt|eq|lt
  · exact lt
  · have := pos_inj f eq
    subst d
    exact (ub.not_ge (h.right u du).le).elim
  exact ((pos_lt f du).not_ge (minimal d
    (mem_filter.mpr ⟨mem_univ _,lt,du.le.trans uc⟩))).elim

variable {v : P}

/-- Split a long exchange through a pivot that can pass to the left. -/
theorem splitLeft (h : Clear f a b) (k : Clear f a v) (vb : pos f v < pos f b) :
    ∃ m : Clear (exchange k) a b, ∃ n : Clear (exchange m) v b,
      exchange n = exchange h ∧
      pos (exchange k) b - pos (exchange k) a < pos f b - pos f a ∧
      pos (exchange m) b - pos (exchange m) v < pos f b - pos f a := by
  have av := k.lt
  have va : v ≠ a := fun e => by subst v; omega
  have ba : b ≠ a := fun e => by subst b; omega
  have bv : b ≠ v := fun e => by subst b; omega
  have A : pos (exchange k) a = pos f v := by rw [exchange_pos,Equiv.swap_apply_left]
  have B : pos (exchange k) b = pos f b := by
    rw [exchange_pos,Equiv.swap_apply_of_ne_of_ne ba bv]
  have V : pos (exchange k) v = pos f a := by rw [exchange_pos,Equiv.swap_apply_right]
  have m : Clear (exchange k) a b := by
    refine ⟨by omega,?_,?_⟩
    · intro d ad
      have := h.right d ad
      rw [exchange_pos k d,Equiv.swap_apply_of_ne_of_ne ad.ne.symm
        (fun e => by subst d; omega)]
      omega
    intro d db
    have := h.left d db
    rw [exchange_pos k d,Equiv.swap_apply_of_ne_of_ne
      (fun e => by subst d; omega) (fun e => by subst d; omega)]
    omega
  have B' : pos (exchange m) b = pos f v := by rw [exchange_pos,Equiv.swap_apply_right,A]
  have V' : pos (exchange m) v = pos f a := by
    rw [exchange_pos,Equiv.swap_apply_of_ne_of_ne va bv.symm,V]
  have n : Clear (exchange m) v b := by
    refine ⟨by omega,?_,?_⟩
    · intro d vd
      have := pos_lt f vd
      rw [exchange_pos m d,Equiv.swap_apply_of_ne_of_ne
        (fun e => by subst d; omega) (fun e => by subst d; have := h.left v vd; omega),
        exchange_pos k d,Equiv.swap_apply_of_ne_of_ne (fun e => by subst d; omega) vd.ne.symm]
      omega
    intro d db
    have low := h.left d db
    have l := m.left d db
    rw [exchange_pos m d,Equiv.swap_apply_of_ne_of_ne (fun e => by subst d; omega) db.ne,
      exchange_pos k d,Equiv.swap_apply_of_ne_of_ne
        (fun e => by subst d; omega) (fun e => by subst d; omega)]
    omega
  refine ⟨m,n,?_,by omega,by omega⟩
  apply Subtype.ext
  funext d
  apply Fin.ext
  change pos (exchange n) d = pos (exchange h) d
  simp only [exchange_pos]
  simp only [Equiv.swap_apply_def]
  grind

theorem splitRight (h : Clear f a b) (k : Clear f v b) (av : pos f a < pos f v) :
    ∃ m : Clear (exchange k) a b, ∃ n : Clear (exchange m) a v,
      exchange n = exchange h ∧
      pos (exchange k) b - pos (exchange k) a < pos f b - pos f a ∧
      pos (exchange m) v - pos (exchange m) a < pos f b - pos f a := by
  have vb := k.lt
  have va : v ≠ a := fun e => by subst v; omega
  have ba : b ≠ a := fun e => by subst b; omega
  have bv : b ≠ v := fun e => by subst b; omega
  have A : pos (exchange k) a = pos f a := by
    rw [exchange_pos,Equiv.swap_apply_of_ne_of_ne va.symm ba.symm]
  have B : pos (exchange k) b = pos f v := by rw [exchange_pos,Equiv.swap_apply_right]
  have V : pos (exchange k) v = pos f b := by rw [exchange_pos,Equiv.swap_apply_left]
  have m : Clear (exchange k) a b := by
    refine ⟨by omega,?_,?_⟩
    · intro d ad
      have := h.right d ad
      rw [exchange_pos k d,Equiv.swap_apply_of_ne_of_ne
        (fun e => by subst d; omega) (fun e => by subst d; omega)]
      omega
    intro d db
    have := h.left d db
    rw [exchange_pos k d,Equiv.swap_apply_of_ne_of_ne (fun e => by subst d; omega) db.ne]
    omega
  have A' : pos (exchange m) a = pos f v := by rw [exchange_pos,Equiv.swap_apply_left,B]
  have V' : pos (exchange m) v = pos f b := by
    rw [exchange_pos,Equiv.swap_apply_of_ne_of_ne va bv.symm,V]
  have n : Clear (exchange m) a v := by
    refine ⟨by omega,?_,?_⟩
    · intro d ad
      have := h.right d ad
      rw [exchange_pos m d,Equiv.swap_apply_of_ne_of_ne ad.ne.symm
        (fun e => by subst d; omega),exchange_pos k d,Equiv.swap_apply_of_ne_of_ne
        (fun e => by subst d; omega) (fun e => by subst d; omega)]
      omega
    intro d dv
    have := pos_lt f dv
    rw [exchange_pos m d,Equiv.swap_apply_of_ne_of_ne
      (fun e => by subst d; have := h.right v dv; omega) (fun e => by subst d; omega),
      exchange_pos k d,Equiv.swap_apply_of_ne_of_ne dv.ne (fun e => by subst d; omega)]
    omega
  refine ⟨m,n,?_,by omega,by omega⟩
  apply Subtype.ext
  funext d
  apply Fin.ext
  change pos (exchange n) d = pos (exchange h) d
  simp only [exchange_pos,Equiv.swap_apply_def]
  grind

theorem local_connected (M : Set P) (loose : Loose M) (D : Word P → Prop)
    (start : D f) (same : ∀ c ∈ M, pos f c = pos g c)
    (closed : ∀ (u : Word P) (a b : P) (h : Clear u a b),
      a ∉ M → b ∉ M → (∀ c, pos u a < pos u c → pos u c < pos u b → c ∈ M) →
      D u → D (exchange h)) : D g := by
  apply connected M D start same
  intro u x y h
  induction dist : pos u y - pos u x using Nat.strong_induction_on generalizing u x y with
  | ind d ih =>
    intro xm ym du
    by_cases localOnly : ∀ c, pos u x < pos u c → pos u c < pos u y → c ∈ M
    · exact closed u x y h xm ym localOnly du
    push Not at localOnly
    obtain ⟨c,xc,cy,cm⟩ := localOnly
    obtain ⟨v,vm,xv,vy,k|k⟩ := pivot loose h c cm xc cy
    · obtain ⟨m,n,e,l,r⟩ := splitLeft h k vy
      rw [← e]
      have first := ih _ (show pos u v - pos u x < d by omega) u x v k rfl xm vm du
      have second := ih _ (lt_of_lt_of_eq l dist) _ x y m rfl xm ym first
      exact ih _ (lt_of_lt_of_eq r dist) _ v y n rfl vm ym second
    obtain ⟨m,n,e,l,r⟩ := splitRight h k xv
    rw [← e]
    have first := ih _ (show pos u y - pos u v < d by omega) u v y k rfl vm ym du
    have second := ih _ (lt_of_lt_of_eq l dist) _ x y m rfl xm ym first
    exact ih _ (lt_of_lt_of_eq r dist) _ x v n rfl xm vm second

def Fixed (M : Set P) (u g : Word P) := ∀ c ∈ M, pos u c = pos g c

theorem spaced_connected (M : Set P) (loose : Loose M) (D : Word P → Prop)
    (start : D f) (same : Fixed M f g)
    (spaced : ∀ c ∈ M, ∀ d ∈ M, pos g c + 1 ≠ pos g d)
    (closed : ∀ (u : Word P) (a b : P) (h : Clear u a b), Fixed M u g →
      a ∉ M → b ∉ M → (pos u b = pos u a + 1 ∨
        ∃ c ∈ M, pos u c = pos u a + 1 ∧ pos u b = pos u c + 1) →
      D u → D (exchange h)) : D g := by
  suffices D g ∧ Fixed M g g from this.1
  apply local_connected M loose (fun u => D u ∧ Fixed M u g) ⟨start,same⟩ same
  rintro u a b h am bm mid ⟨du,fix⟩
  constructor
  · apply closed u a b h fix am bm _ du
    have ab := h.lt
    have bound := pos_bound u b
    by_cases adj : pos u b = pos u a + 1
    · exact .inl adj
    obtain ⟨c,hc⟩ := at_pos u (pos u a + 1) (by omega)
    have cm := mid c (by omega) (by omega)
    refine .inr ⟨c,cm,hc,?_⟩
    by_contra ne
    obtain ⟨d,hd⟩ := at_pos u (pos u c + 1) (by omega)
    have dm := mid d (by omega) (by omega)
    apply spaced c cm d dm
    rw [← fix c cm,← fix d dm,hd]
  intro c cm
  rw [exchange_pos,Equiv.swap_apply_of_ne_of_ne
    (fun (e : c = a) => am (e ▸ cm)) (fun (e : c = b) => bm (e ▸ cm)),fix c cm]

theorem fixed_exchange {M : Set P} (h : Clear f a b) (am : a ∉ M) (bm : b ∉ M)
    (fix : Fixed M f g) : Fixed M (exchange h) g := by
  intro c cm
  rw [exchange_pos,Equiv.swap_apply_of_ne_of_ne
    (fun (e : c = a) => am (e ▸ cm)) (fun (e : c = b) => bm (e ▸ cm)),fix c cm]

theorem internal {M : Set P} (h : Clear f a b) (am : a ∉ M) (bm : b ∉ M)
    (adj : pos f b = pos f a + 1) (c : P) (cm : c ∈ M) :
    earlier (exchange h) c = earlier f c := by
  have ca : c ≠ a := fun e => am (e ▸ cm)
  have cb : c ≠ b := fun e => bm (e ▸ cm)
  have na : pos f c ≠ pos f a := fun e => ca (pos_inj f e)
  have nb : pos f c ≠ pos f b := fun e => cb (pos_inj f e)
  ext d
  simp only [earlier,mem_filter,mem_univ,true_and]
  change pos (exchange h) d < pos (exchange h) c ↔ pos f d < pos f c
  rw [exchange_pos,exchange_pos,Equiv.swap_apply_of_ne_of_ne ca cb]
  by_cases da : d = a
  · subst d; rw [Equiv.swap_apply_left]; omega
  by_cases db : d = b
  · subst d; rw [Equiv.swap_apply_right]; omega
  rw [Equiv.swap_apply_of_ne_of_ne da db]

/-- Project connectivity to any state space determined by the marked prefixes. -/
theorem projected {S K : Type} [Field K] [LinearOrder K]
    (M : Set P) (loose : Loose M) (g : Word P)
    (spaced : ∀ c ∈ M, ∀ d ∈ M, pos g c + 1 ≠ pos g d)
    (π : Word P → S) (onto : ∀ s, ∃ u, Fixed M u g ∧ π u = s)
    (factor : ∀ u v, Fixed M u g → Fixed M v g →
      (∀ c ∈ M, earlier u c = earlier v c) → π u = π v)
    (R : S → S → K)
    (jump : ∀ u a b (h : Clear u a b), Fixed M u g → a ∉ M → b ∉ M →
      ∀ c ∈ M, pos u c = pos u a + 1 → pos u b = pos u c + 1 →
      0 < R (π u) (π (exchange h))) : Chain.Connected R := by
  rintro U ⟨s,hs⟩ closed t
  obtain ⟨u,hu,rfl⟩ := onto s
  obtain ⟨v,hv,rfl⟩ := onto t
  have same : Fixed M u v := fun c cm => (hu c cm).trans (hv c cm).symm
  apply spaced_connected M loose (fun w => U (π w)) hs same
  · intro c cm d dm
    rw [hv c cm,hv d dm]
    exact spaced c cm d dm
  intro w a b h fix am bm step hw
  have fg : Fixed M w g := fun c cm => (fix c cm).trans (hv c cm)
  rcases step with adj|⟨c,cm,ac,cb⟩
  · rw [factor _ _ (fixed_exchange h am bm fg) fg (internal h am bm adj)]
    exact hw
  exact closed _ _ hw (jump w a b h fg am bm c cm ac cb)

end
end SharpPoset.Commute
