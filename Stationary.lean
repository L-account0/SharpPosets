module

public import Transport
public import Diagonal
public import JointRates

@[expose] public section

/-! Finite stationary measures for the block coupling in Section 3.
Eliminate a state with positive exit rate, then restore its incoming flow.
A state with no exits supports a point mass. No irreducibility of the
joint chain is needed. -/
namespace SharpPoset.Chain
open Finset
open scoped Classical
variable {S K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def Balanced (s : Finset S) (R : S → S → K) (p : S → K) :=
  ∀ y ∈ s, (∑ x ∈ s, p x * R x y) = p y * ∑ x ∈ s, R y x

theorem exists_balance (s : Finset S) (ne : s.Nonempty)
    (R : S → S → K) (nn : ∀ x y, 0 ≤ R x y) :
    ∃ p : S → K, (∀ x, 0 ≤ p x) ∧ 0 < ∑ x ∈ s, p x ∧ Balanced s R p := by
  induction s using Finset.induction_on generalizing R with
  | empty => exact (not_nonempty_empty ne).elim
  | insert a s ha ih =>
    let m := ∑ y ∈ s, R a y
    have mn : 0 ≤ m := sum_nonneg fun y _ => nn a y
    rcases mn.eq_or_lt with zero | pos
    · have off (y) (hy : y ∈ s) : R a y = 0 :=
        le_antisymm ((single_le_sum (fun t _ => nn a t) hy).trans zero.ge) (nn a y)
      refine ⟨fun x => if x = a then 1 else 0, fun x => by dsimp only; split <;> simp, ?_, ?_⟩
      · simp
      intro y hy
      rw [sum_insert ha,sum_insert ha]
      have tail : ∑ x ∈ s, (if x = a then (1 : K) else 0) * R x y = 0 := by
        refine sum_eq_zero fun x hx => ?_
        simp [show x ≠ a from fun e => ha (e ▸ hx)]
      rw [tail]
      rcases mem_insert.mp hy with rfl | h
      · simp [show ∑ x ∈ s, R y x = 0 from zero.symm]
      simp [off y h,show y ≠ a from fun e => ha (e ▸ h)]
    have sn : s.Nonempty := by
      by_contra h
      have eq := not_nonempty_iff_eq_empty.mp h
      simp [m,eq] at pos
    let T := fun x y => R x y + R x a / m * R a y
    have tn (x y) : 0 ≤ T x y :=
      add_nonneg (nn _ _) (mul_nonneg (div_nonneg (nn _ _) pos.le) (nn _ _))
    obtain ⟨p,hp,pt,bal⟩ := ih sn T tn
    let w := ∑ x ∈ s, p x * (R x a / m)
    have wn : 0 ≤ w := sum_nonneg fun x _ => mul_nonneg (hp x) (div_nonneg (nn _ _) pos.le)
    let q := fun x => if x = a then w else p x
    have old (x) (hx : x ∈ s) : q x = p x := ite_eq_right (fun e : x = a => ha (e ▸ hx))
    have qa : q a = w := ite_eq_left rfl
    refine ⟨q,fun x => by unfold q; split <;> first | exact wn | exact hp x, ?_, ?_⟩
    · rw [sum_insert ha,qa,sum_congr rfl old]
      exact add_pos_of_nonneg_of_pos wn pt
    intro y hy
    have rows : ∑ x ∈ s, q x * R x y = ∑ x ∈ s, p x * R x y :=
      sum_congr rfl fun x hx => by rw [old x hx]
    rw [sum_insert ha,rows,sum_insert ha,qa]
    rcases mem_insert.mp hy with e | h
    · subst y
      rw [qa,mul_add]
      congr 1
      change _ = w * m
      unfold w
      rw [sum_mul]
      exact sum_congr rfl fun x _ => by rw [mul_assoc,div_mul_cancel₀ _ pos.ne']
    have eq := bal y h
    have out : ∑ x ∈ s, T y x = R y a + ∑ x ∈ s, R y x := by
      unfold T
      rw [sum_add_distrib,← mul_sum,show (∑ x ∈ s, R a x) = m from rfl,
        div_mul_cancel₀ _ pos.ne',add_comm]
    have inc : ∑ x ∈ s, p x * T x y = w * R a y + ∑ x ∈ s, p x * R x y := by
      unfold T w
      simp only [mul_add,sum_add_distrib,sum_mul,mul_assoc,add_comm]
    rw [old y h,← out,← inc]
    exact eq

variable [Fintype S]

def drift (R : S → S → K) (f : S → K) (x : S) := ∑ y, R x y * (f y - f x)

def Stationary (R : S → S → K) (p : S → K) :=
  ∀ f, ∑ x, p x * drift R f x = 0

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem stationary_iff (R : S → S → K) (p : S → K) :
    Stationary R p ↔ Balanced univ R p := by
  have expand (f : S → K) : ∑ x, p x * drift R f x =
      ∑ y, ((∑ x, p x * R x y) - p y * ∑ x, R y x) * f y := by
    unfold drift
    simp only [mul_sub,sum_sub_distrib,sub_mul,← sum_mul]
    simp only [mul_sum,← mul_assoc]
    rw [sum_comm (f := fun x y => p x * R x y * f y)]
    simp only [sum_mul]
  constructor
  · intro stat y _
    have eq := stat (fun a => if a = y then 1 else 0)
    rw [expand] at eq
    simpa [mul_ite,sub_eq_zero] using eq
  intro bal f
  rw [expand]
  exact sum_eq_zero fun y hy => by rw [bal y hy,sub_self,zero_mul]

theorem stationary_on (s : Finset S) (ne : s.Nonempty) (R : S → S → K)
    (nn : ∀ x y, 0 ≤ R x y) (closed : ∀ x ∈ s, ∀ y, 0 < R x y → y ∈ s) :
    ∃ p : S → K, (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1) ∧
      (∀ x, p x ≠ 0 → x ∈ s) ∧ Stationary R p := by
  obtain ⟨p,hp,total,bal⟩ := exists_balance s ne R nn
  let m := ∑ x ∈ s, p x
  let q := fun x => if x ∈ s then p x * m⁻¹ else 0
  have restrict (f : S → K) :
      ∑ x, q x * f x = (∑ x ∈ s, p x * f x) * m⁻¹ := by
    rw [sum_mul]
    have eq : univ.filter (fun x => x ∈ s) = s := by ext; simp
    simp only [q,ite_mul,zero_mul,← sum_filter,eq]
    exact sum_congr rfl fun x _ => mul_right_comm _ _ _
  refine ⟨q,fun x => by
    unfold q
    split
    · exact mul_nonneg (hp x) (inv_nonneg.mpr total.le)
    exact le_rfl, ?_, fun x hx => by by_contra hn; simp [q,hn] at hx, ?_⟩
  · simpa only [mul_one,mul_inv_cancel₀ total.ne',m] using restrict (fun _ => 1)
  apply (stationary_iff R q).mpr
  intro y _
  rw [restrict (fun x => R x y)]
  by_cases hy : y ∈ s
  · have eq : ∑ x ∈ s, R y x = ∑ x, R y x :=
      sum_subset (subset_univ _) (fun x _ hn =>
        le_antisymm (le_of_not_gt (fun h => hn (closed y hy x h))) (nn _ _))
    rw [bal y hy,eq,show q y = p y * m⁻¹ from ite_eq_left hy,mul_right_comm]
  have zero : ∑ x ∈ s, p x * R x y = 0 := by
    apply sum_eq_zero
    intro x hx
    have e := le_antisymm (le_of_not_gt (fun h => hy (closed x hx y h))) (nn x y)
    rw [e,mul_zero]
  rw [zero,show q y = 0 from ite_eq_right hy,zero_mul,zero_mul]

/-- Every nonempty set closed under positive-rate moves is the whole space. -/
def Connected (R : S → S → K) := ∀ U : S → Prop, (∃ a, U a) →
  (∀ a b, U a → 0 < R a b → U b) → ∀ a, U a

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem reversible (R : S → S → K) (p : S → K)
    (db : ∀ x y, p x * R x y = p y * R y x) : Stationary R p := by
  apply (stationary_iff R p).mpr
  intro y _
  rw [mul_sum]
  exact sum_congr rfl fun x _ => db _ _

theorem unique (R : S → S → K) (nn : ∀ x y, 0 ≤ R x y) (conn : Connected R)
    (p q : S → K) (hp : ∀ x, 0 < p x)
    (pt : ∑ x, p x = 1) (qt : ∑ x, q x = 1)
    (ps : Stationary R p) (qs : Stationary R q) : q = p := by
  have ne : (univ : Finset S).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at pt
    exact zero_ne_one pt
  obtain ⟨a,_,best⟩ := exists_min_image univ (fun x => q x / p x) ne
  let c := q a / p a
  let d := fun x => q x - c * p x
  have nonneg (x) : 0 ≤ d x :=
    sub_nonneg.mpr ((le_div_iff₀ (hp x)).mp (best x (mem_univ _)))
  have zero : d a = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ (hp a).ne').symm
  have bal : Balanced univ R d := by
    intro y hy
    simp only [d,sub_mul,sum_sub_distrib,mul_assoc,← mul_sum,
      (stationary_iff R p).mp ps y hy,(stationary_iff R q).mp qs y hy]
  have all (x) : d x = 0 := by
    by_contra hn
    have pos := (nonneg x).lt_of_ne (Ne.symm hn)
    have step (i j) (hi : 0 < d i) (h : 0 < R i j) : 0 < d j := by
      have inc : 0 < ∑ t, d t * R t j :=
        sum_pos' (fun t _ => mul_nonneg (nonneg t) (nn _ _)) ⟨i,mem_univ _,mul_pos hi h⟩
      rw [bal j (mem_univ _)] at inc
      exact pos_of_mul_pos_left inc (sum_nonneg (fun _ _ => nn _ _))
    exact (conn (fun i => 0 < d i) ⟨x,pos⟩ step a).ne zero.symm
  have eq (x) : q x = c * p x := sub_eq_zero.mp (all x)
  have one : c = 1 := by
    have e := sum_congr (s₁ := univ) rfl (fun x _ => eq x)
    rw [qt,← mul_sum,pt,mul_one] at e
    exact e.symm
  funext x
  rw [eq,one,one_mul]

open SharpCrossProducts.JointRates

noncomputable def jump (a : S) (r : K) (b : S) := if b = a then r else 0

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem jump_sum (a x : S) (r : K) (f : S → K) :
    ∑ y, jump a r y * (f y - f x) = r * (f a - f x) := by
  simp [jump,ite_mul]

variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]

noncomputable def rates (L : X → I → X) (p : X → I → K) (x y : X) :=
  ∑ i, jump (L x i) (p x i) y

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem rates_drift (L : X → I → X) (p : X → I → K) (f : X → K) (x : X) :
    drift (rates L p) f x = generator L p f x := by
  simp only [drift,rates,sum_mul]
  rw [sum_comm]
  simp only [jump_sum,generator]

omit [Fintype X] in
theorem rates_nn (L : X → I → X) (p : X → I → K) (nn : ∀ x i, 0 ≤ p x i)
    (x y) : 0 ≤ rates L p x y := by
  apply sum_nonneg
  intro i _
  unfold jump
  split
  · exact nn _ _
  exact le_rfl

variable (L : X → I → X) (U : Y → J → Y)
    (mass : X → Y → I → J → K) (split : X → Y → I → J → Bool)

noncomputable def jointRate (a b : X × Y) : K :=
  ∑ i, ∑ j,
    if split a.1 a.2 i j then
      jump (L a.1 i,a.2) (mass a.1 a.2 i j) b +
      jump (a.1,U a.2 j) (mass a.1 a.2 i j) b
    else jump (L a.1 i,U a.2 j) (mass a.1 a.2 i j) b

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem joint_drift (F : X → Y → K) (x : X) (y : Y) :
    drift (jointRate L U mass split) (fun a => F a.1 a.2) (x,y) =
      joint L U mass split F x y := by
  unfold drift jointRate joint
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  cases h : split x y i j <;> simp [contribution,add_mul,sum_add_distrib,jump,ite_mul]

def Preserved (R : X → Y → Prop) :=
  ∀ x y, R x y → ∀ i j, 0 < mass x y i j →
    if split x y i j then R (L x i) y ∧ R x (U y j) else R (L x i) (U y j)

omit [Fintype S] [IsStrictOrderedRing K] in
theorem jump_nn {r : K} (nn : 0 ≤ r) (a b : S) : 0 ≤ jump a r b := by
  unfold jump
  split <;> first | assumption | exact le_rfl

theorem joint_stationary (R : X → Y → Prop) (start : ∃ x y, R x y)
    (nn : ∀ x y i j, 0 ≤ mass x y i j)
    (safe : Preserved L U mass split R) :
    ∃ π : X → Y → K, (∀ x y, 0 ≤ π x y) ∧ (∑ x, ∑ y, π x y = 1) ∧
      (∀ x y, π x y ≠ 0 → R x y) ∧
      ∀ F, ∑ x, ∑ y, π x y * joint L U mass split F x y = 0 := by
  let s := univ.filter fun a : X × Y => R a.1 a.2
  obtain ⟨x,y,hxy⟩ := start
  have ne : s.Nonempty := ⟨(x,y),mem_filter.mpr ⟨mem_univ _,hxy⟩⟩
  have nonneg (a b) : 0 ≤ jointRate L U mass split a b := by
    refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
    split
    · exact add_nonneg (jump_nn (nn _ _ _ _) _ _) (jump_nn (nn _ _ _ _) _ _)
    exact jump_nn (nn _ _ _ _) _ _
  have closed : ∀ a ∈ s, ∀ b, 0 < jointRate L U mass split a b → b ∈ s := by
    rintro ⟨v,w⟩ ha b pos
    by_contra hb
    have bad (u : X) (t : Y) (ok : R u t) : b ≠ (u,t) :=
      fun e => hb (e.symm ▸ (show (u,t) ∈ s from mem_filter.mpr ⟨mem_univ _,ok⟩))
    apply pos.ne'
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    rcases (nn v w i j).eq_or_lt with hz | h
    · simp [jump,← hz]
    have ok := safe v w (mem_filter.mp ha).2 i j h
    cases he : split v w i j
    · simp only [he,Bool.false_eq_true,ite_false] at ok
      simp [jump,bad _ _ ok]
    simp only [he,ite_true] at ok
    simp [jump,bad _ _ ok.1,bad _ _ ok.2]
  obtain ⟨p,hp,total,supp,stat⟩ := stationary_on s ne _ nonneg closed
  refine ⟨fun x y => p (x,y),fun x y => hp _,?_,fun x y h =>
    (mem_filter.mp (supp (x,y) h)).2,?_⟩
  · rw [← total]
    exact (Finset.sum_product ..).symm
  intro F
  have h := stat (fun a => F a.1 a.2)
  rw [show (∑ a, p a * drift (jointRate L U mass split) (fun a => F a.1 a.2) a) =
      ∑ u, ∑ v, p (u,v) * drift (jointRate L U mass split) (fun a => F a.1 a.2) (u,v)
      from Finset.sum_product ..] at h
  simpa only [joint_drift] using h

/-- A reversible chain with prescribed positive equilibrium weights. -/
structure Equilibrium (step : X → I → X) (p : X → I → K) (w : X → K) : Prop where
  nonneg : ∀ x i, 0 ≤ p x i
  positive : ∀ x, 0 < w x
  total : ∑ x, w x = 1
  balance : ∀ x y, w x * rates step p x y = w y * rates step p y x
  connected : Connected (rates step p)

theorem identify {step : X → I → X} {p : X → I → K} {w : X → K}
    (eq : Equilibrium step p w) (q : X → K) (qt : ∑ x, q x = 1)
    (stat : ∀ f, ∑ x, q x * generator step p f x = 0) : q = w := by
  apply unique _ (rates_nn _ _ eq.nonneg) eq.connected _ q eq.positive eq.total qt
    (reversible _ _ eq.balance)
  intro f
  simpa only [rates_drift] using stat f

/-- State-dependent split transitions give a coupling supported on R.
The two marginal chains are connected. The joint chain need not be. -/
theorem coupling {p : X → I → K} {q : Y → J → K} {w : X → K} {z : Y → K}
    (lower : Equilibrium L p w) (upper : Equilibrium U q z)
    (R : X → Y → Prop) (start : ∃ x y, R x y)
    (nn : ∀ x y i j, 0 ≤ mass x y i j)
    (safe : Preserved L U mass split R)
    (row : ∀ x y, R x y → ∀ i, ∑ j, mass x y i j = p x i)
    (col : ∀ x y, R x y → ∀ j, ∑ i, mass x y i j = q y j) :
    ∃ π : X → Y → K, (∀ x y, 0 ≤ π x y) ∧ (∀ x, ∑ y, π x y = w x) ∧
      (∀ y, ∑ x, π x y = z y) ∧ (∀ x y, 0 < π x y → R x y) := by
  obtain ⟨π,hπ,tot,supp,stat⟩ := joint_stationary L U mass split R start nn safe
  obtain ⟨left,right⟩ := stationary_marginals L U mass split p q π
    (fun x y h => row x y (supp x y h)) (fun x y h => col x y (supp x y h)) stat
  have a := identify lower _ tot left
  have b := identify upper (fun y => ∑ x, π x y) (by rw [sum_comm]; exact tot) right
  exact ⟨π,hπ,fun x => congrFun a x,fun y => congrFun b y,fun x y h => supp x y h.ne'⟩


/-- Match the smaller law on each common letter. Only the exceptional
letter can be unmatched on the first side. -/
theorem match_except (p q : S → K) (v : S)
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (total : ∑ a, p a = ∑ a, q a) (le : ∀ a, a ≠ v → p a ≤ q a) :
    Nonempty (Diagonal.Edge p q (fun a b => a = b ∨ a = v)) := by
  let E := univ.filter (fun e : S × S => e.1 = e.2 ∨ e.1 = v)
  have hall : Transport.Hall E p q := by
    intro A B closed
    by_cases hv : v ∈ A
    · have all : B = univ := eq_univ_of_forall fun b =>
        closed v hv b (mem_filter.mpr ⟨mem_univ _,.inr rfl⟩)
      rw [all,← total]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun a _ _ => hp a)
    have sub : A ⊆ B := fun a ha => closed a ha a (mem_filter.mpr ⟨mem_univ _,.inl rfl⟩)
    exact (sum_le_sum fun a ha => le a (fun e => hv (e ▸ ha))).trans
      (sum_le_sum_of_subset_of_nonneg sub (fun a _ _ => hq a))
  obtain ⟨m,nn,row,col,ok⟩ := Transport.transport E p q hp hq total hall
  exact ⟨⟨m,nn,row,col,fun a b h => (mem_filter.mp (ok a b h)).2⟩⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem tensor_sum (f : I → K) (g : J → K) :
    ∑ a : I × J, f a.1 * g a.2 = (∑ i, f i) * ∑ j, g j := by
  rw [show (∑ a : I × J, f a.1 * g a.2) = ∑ i, ∑ j, f i * g j from sum_product ..]
  simp only [← mul_sum,← sum_mul]

/-- The exceptional last letter occurs upstairs and the exceptional
first letter downstairs. Couple the choices independently. -/
theorem endpoint_proposals (p q p' q' : S → K) (v : S)
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (hp' : ∀ a, 0 ≤ p' a) (hq' : ∀ a, 0 ≤ q' a)
    (tp : ∑ a, p a = ∑ a, p' a) (tq : ∑ a, q a = ∑ a, q' a)
    (last : ∀ a, a ≠ v → p' a ≤ p a) (first : ∀ b, b ≠ v → q b ≤ q' b) :
    Nonempty (Diagonal.Edge (fun a : S × S => p a.1 * q a.2)
      (fun b => p' b.1 * q' b.2)
      (fun a b => (a.1 = b.1 ∨ b.1 = v) ∧ (a.2 = b.2 ∨ a.2 = v))) := by
  obtain ⟨l⟩ := match_except p' p v hp' hp tp.symm last
  obtain ⟨r⟩ := match_except q q' v hq hq' tq first
  refine ⟨⟨fun a b => l.mass b.1 a.1 * r.mass a.2 b.2,
    fun _ _ => mul_nonneg (l.nn _ _) (r.nn _ _),?_,?_,?_⟩⟩
  · intro a
    rw [tensor_sum (fun b => l.mass b a.1) (r.mass a.2),l.col,r.row]
  · intro b
    rw [tensor_sum (l.mass b.1) (fun a => r.mass a b.2),l.row,r.col]
  intro a b h
  exact ⟨(l.legal _ _ (pos_of_mul_pos_left h (r.nn _ _))).imp_left Eq.symm,
    r.legal _ _ (pos_of_mul_pos_right h (l.nn _ _))⟩


variable {M : Type} [Fintype M]

/-- Sum over marks, using the same mark in each chain. A proposal
at a nested pair need only be specified there, not elsewhere. -/
theorem marked_coupling
    (lowerStep : X → M × I → X) (upperStep : Y → M × I → Y)
    (p : X → M × I → K) (q : Y → M × I → K) (w : X → K) (z : Y → K)
    (lower : Equilibrium lowerStep p w) (upper : Equilibrium upperStep q z)
    (R : X → Y → Prop) (start : ∃ x y, R x y)
    (proposal : ∀ x y, R x y → ∀ m : M,
      Nonempty (Diagonal.Edge (fun i => p x (m,i)) (fun j => q y (m,j))
        (fun i j => R (lowerStep x (m,i)) (upperStep y (m,j)) ∨
          (R (lowerStep x (m,i)) y ∧ R x (upperStep y (m,j)))))) :
    ∃ π : X → Y → K, (∀ x y, 0 ≤ π x y) ∧ (∀ x, ∑ y, π x y = w x) ∧
      (∀ y, ∑ x, π x y = z y) ∧ (∀ x y, 0 < π x y → R x y) := by
  let e := fun x y h m => Classical.choice (proposal x y h m)
  let mass := fun x y (a b : M × I) =>
    if h : R x y then
      if a.1 = b.1 then (e x y h a.1).mass a.2 b.2 else 0
    else 0
  let separate := fun x y a b => decide (¬ R (lowerStep x a) (upperStep y b))
  apply coupling lowerStep upperStep mass separate lower upper R start
  · intro x y a b
    unfold mass
    split
    · next h =>
      split
      · exact (e x y h a.1).nn _ _
      exact le_rfl
    exact le_rfl
  · rintro x y h ⟨m,i⟩ ⟨n,j⟩ pos
    by_cases eq : m = n
    · subst n
      have ok := (e x y h m).legal i j (by simpa only [mass,dite_eq_left h,ite_true] using pos)
      by_cases both : R (lowerStep x (m,i)) (upperStep y (m,j))
      · simp [separate,both]
      simp [separate,both,ok.resolve_left both]
    simp [mass,eq] at pos
  · rintro x y h ⟨m,i⟩
    rw [show (∑ b, mass x y (m,i) b) = ∑ n, ∑ j, mass x y (m,i) (n,j)
      from sum_product ..,sum_eq_single m]
    · simpa [mass,h] using (e x y h m).row i
    · intro n _ ne
      simp [mass,Ne.symm ne]
    simp
  rintro x y h ⟨n,j⟩
  rw [show (∑ a, mass x y a (n,j)) = ∑ m, ∑ i, mass x y (m,i) (n,j)
    from sum_product ..,sum_eq_single n]
  · simpa [mass,h] using (e x y h n).col j
  · intro m _ ne
    simp [mass,ne]
  simp

end SharpPoset.Chain
