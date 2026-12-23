import Init
/-! The finite double counts for the vertical-pair argument.
After normalising the times to 0 and 1 we can multiply all coordinates
by a common denominator. No bound depends on that integer. -/
namespace Blocks.Vertical

variable {α β : Type}

def box (A : List α) (B : List β) : List (α × β) :=
  A.flatMap fun a => B.map fun b => (a,b)

theorem mem_box {p : α × β} {A : List α} {B : List β} :
    p ∈ box A B ↔ p.1 ∈ A ∧ p.2 ∈ B := by
  rcases p with ⟨a,b⟩
  simp [box]

theorem len_box (A : List α) (B : List β) :
    (box A B).length = A.length * B.length := by
  induction A with
  | nil => simp [box]
  | cons a xs ih =>
    simp only [box, List.flatMap_cons, List.length_append, List.length_map,
      List.length_cons, Nat.succ_mul] at *
    rw [ih, Nat.add_comm]

theorem uniq_box {A : List α} {B : List β} (ha : A.Nodup) (hb : B.Nodup) :
    (box A B).Nodup := by
  induction A with
  | nil => simp [box]
  | cons a xs ih =>
    obtain ⟨out,rest⟩ := List.nodup_cons.mp ha
    change (B.map (fun b => (a,b)) ++ box xs B).Nodup
    refine List.nodup_append.mpr ⟨?_,ih rest,?_⟩
    · apply List.pairwise_map.mpr
      exact List.Pairwise.imp_of_mem (by intro x y _ _ h e; exact h (congrArg Prod.snd e)) hb
    · intro p hp q hq eq
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hp
      subst q
      exact out (mem_box.mp hq).1

def sumBy (D : List α) (f : α → Nat) := (D.map f).sum

private theorem squares (a b : Nat) : 2*a*b ≤ a*a+b*b := by
  rcases Nat.le_total a b with h|h
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.mul_add,Nat.add_mul]
    grind
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.mul_add,Nat.add_mul]
    grind

private theorem total (D : List α) (f : α → Nat) (m r : Nat) :
    2*m*r*sumBy D f ≤ D.length*m*m + r*r*sumBy D (fun a => f a*f a) := by
  induction D with
  | nil => simp [sumBy]
  | cons a ds ih =>
    have h := squares m (r * f a)
    simp only [sumBy, List.map_cons,List.sum_cons,List.length_cons] at *
    grind

theorem cauchy (D : List α) (f : α → Nat) :
    sumBy D f * sumBy D f ≤ D.length * sumBy D (fun a => f a*f a) := by
  by_cases h : D.length = 0
  · simp [sumBy,List.eq_nil_of_length_eq_zero h]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero h)
  have := total D f (sumBy D f) D.length
  grind

section Count

variable [DecidableEq β] (W : List α) (F : α → β)

def part (j : β) := W.filter fun x => F x == j
theorem part_iff {x : α} {j : β} : x ∈ part W F j ↔ x ∈ W ∧ F x = j := by
  simp [part]

def pairs (R : List β) :=
  R.flatMap fun j => box (part W F j) (part W F j)

theorem pair_iff {R : List β} {p : α × α} :
    p ∈ pairs W F R ↔ p.1 ∈ W ∧ p.2 ∈ W ∧ F p.1 = F p.2 ∧ F p.1 ∈ R := by
  simp only [pairs, List.mem_flatMap, mem_box,part_iff]
  constructor
  · rintro ⟨j,hj,⟨ha,rfl⟩,hb,h⟩
    exact ⟨ha,hb,h.symm,hj⟩
  · rintro ⟨ha,hb,h,hj⟩
    exact ⟨_,hj,⟨ha,rfl⟩,hb,h.symm⟩

theorem unique_pairs {R : List β} (nd : W.Nodup) (nr : R.Nodup) :
    (pairs W F R).Nodup := by
  induction R with
  | nil => simp [pairs]
  | cons j ds ih =>
    have hf : (part W F j).Nodup := nd.sublist List.filter_sublist
    obtain ⟨out,rest⟩ := List.nodup_cons.mp nr
    change (box (part W F j) (part W F j) ++ pairs W F ds).Nodup
    refine List.nodup_append.mpr ⟨uniq_box hf hf,ih rest,?_⟩
    intro p hp q hq eq
    subst q
    have := ((part_iff W F).mp (mem_box.mp hp).1).2
    exact out (this ▸ ((pair_iff W F).mp hq).2.2.2)

theorem pair_bound (R : List β) (nd : W.Nodup) (rangeF : ∀ x ∈ W, F x ∈ R) :
    W.length * W.length ≤ R.length * (pairs W F R).length := by
  let f := fun j => (part W F j).length
  have sub : W ⊆ R.flatMap (part W F) := by
    intro x hx
    exact List.mem_flatMap.mpr ⟨F x,rangeF x hx,(part_iff W F).mpr ⟨hx,rfl⟩⟩
  have h : W.length ≤ sumBy R f := by
    have := nd.length_le_of_subset sub
    rw [List.length_flatMap] at this
    exact this
  refine Nat.le_trans (Nat.mul_le_mul h h) ?_
  simp only [pairs,List.length_flatMap,len_box]
  exact cauchy R f
end Count

/-- The anchor intercept x and the slopes of two maps through x. -/
structure Row where
  x : Int
  y : Int
  z : Int
deriving DecidableEq

def F (p : Row) := (2*p.x+p.y, p.x+p.z)
def h (p : Row) := p.y - p.z
def code (p : Row × Row) := (h p.1,p.1.x,p.2.x+p.2.y)

/-- The right slope of the right-hand row is determined by the code. -/
theorem recover (a b : Row) (eq : F a = F b) :
    b.z = (b.x+b.y) - a.x - h a := by
  simp only [F,Prod.mk.injEq] at eq
  unfold h
  omega

variable {W : List Row}

def Distinct (W : List Row) :=
  ∀ a ∈ W, ∀ b ∈ W, a.z = b.z → a.x = b.x

/-- Only the z slopes need determine their intercepts here. -/
theorem inject (sep : Distinct W) (a b c d : Row) (bW : b ∈ W) (dW : d ∈ W)
    (ab : F a = F b) (cd : F c = F d) (same : code (a,b) = code (c,d)) :
    a = c ∧ b = d := by
  have bz := recover a b ab
  have dz := recover c d cd
  simp only [code,Prod.mk.injEq] at same
  have z : b.z = d.z := by omega
  have x := sep b bW d dW z
  cases a; cases b; cases c; cases d
  simp only [F,Prod.mk.injEq,Row.mk.injEq] at *
  omega

/-- W may be any retained subset. Lists H, A, B and C cover shifts,
values at 0, values at 1 and twice the values at 1/2 respectively. -/
theorem collision (W : List Row) (H A B C : List Int)
    (nd : W.Nodup) (nb : B.Nodup) (nc : C.Nodup) (sep : Distinct W)
    (cover : ∀ a ∈ W, h a ∈ H ∧ a.x ∈ A ∧ a.x+a.y ∈ B ∧ a.x+a.z ∈ B ∧
      2*a.x+a.y ∈ C) :
    W.length * W.length ≤ (C.length * B.length) * (H.length * (A.length * B.length)) := by
  let R := box C B
  have rangeF : ∀ a ∈ W, F a ∈ R := by
    intro a ha
    obtain ⟨_,_,_,hz,hy⟩ := cover a ha
    exact mem_box.mpr ⟨hy,hz⟩
  have inj : ((pairs W F R).map code).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (unique_pairs W F nd (uniq_box nc nb))
    intro p q hp hq ne eq
    obtain ⟨_,bW,ab,_⟩ := (pair_iff W F).mp hp
    obtain ⟨_,dW,cd,_⟩ := (pair_iff W F).mp hq
    have := inject sep p.1 p.2 q.1 q.2 bW dW ab cd eq
    exact ne (Prod.ext this.1 this.2)
  have incl : (pairs W F R).map code ⊆ box H (box A B) := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
    obtain ⟨aW,bW,_,_⟩ := (pair_iff W F).mp hp
    obtain ⟨hu,hx,_⟩ := cover _ aW
    exact mem_box.mpr ⟨hu,mem_box.mpr ⟨hx,(cover _ bW).2.2.1⟩⟩
  have count := inj.length_le_of_subset incl
  simp only [List.length_map,len_box] at count
  have bound := pair_bound W F R nd rangeF
  rw [show R.length = C.length*B.length from len_box _ _] at bound
  exact Nat.le_trans bound (Nat.mul_le_mul_left _ count)

/-- For one nonzero scaled time q, an item (h,v) requests v and v-qh.
It is charged to that ordered pair in the value set, once only. -/
theorem charge (q : Int) (U : List (Int × Int)) (S : List Int) (nq : q ≠ 0)
    (nd : U.Nodup) (valid : ∀ p ∈ U, p.2 ∈ S ∧ p.2-q*p.1 ∈ S) :
    U.length ≤ S.length * S.length := by
  let c := fun p : Int × Int => (p.2,p.2-q*p.1)
  have unique : (U.map c).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nd
    intro a b _ _ ne eq
    simp only [c,Prod.mk.injEq] at eq
    exact ne (Prod.ext (Int.eq_of_mul_eq_mul_left nq (by omega)) eq.1)
  have sub : U.map c ⊆ box S S := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
    exact mem_box.mpr (valid p hp)
  simpa only [List.length_map,len_box] using unique.length_le_of_subset sub

/-- Each shift can be charged at a time attaining its largest intersection.
The input lists need only record those selected requests. -/
theorem budget (T : List Int) (N : Nat) (U : Int → List (Int × Int)) (S : Int → List Int)
    (nonzero : ∀ q ∈ T, q ≠ 0) (size : ∀ q ∈ T, (S q).length ≤ N)
    (nd : ∀ q ∈ T, (U q).Nodup)
    (valid : ∀ q ∈ T, ∀ p ∈ U q, p.2 ∈ S q ∧ p.2-q*p.1 ∈ S q) :
    sumBy T (fun q => (U q).length) ≤ T.length * (N*N) := by
  induction T with
  | nil => simp [sumBy]
  | cons q ts ih =>
    have here : q ∈ q :: ts := by simp
    have cq := charge q (U q) (S q) (nonzero q here) (nd q here) (valid q here)
    have h := Nat.le_trans cq (Nat.mul_le_mul (size q here) (size q here))
    have tail := ih (fun r hr => nonzero r (List.mem_cons_of_mem q hr))
      (fun r hr => size r (List.mem_cons_of_mem q hr))
      (fun r hr => nd r (List.mem_cons_of_mem q hr))
      (fun r hr => valid r (List.mem_cons_of_mem q hr))
    simp only [sumBy,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
    omega
end Blocks.Vertical
