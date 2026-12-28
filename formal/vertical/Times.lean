import Vertical

/-! Finding the common-time configurations in the proof of Theorem 5.
The pairs are ordered. Every configuration uses six fresh times. -/
namespace Blocks.Vertical

abbrev TimePair := Nat × Nat

def linearTime (twice : Bool) (p : TimePair) : Nat :=
  if twice then p.1 + 2*p.2 else p.1 + p.2

def thinFibers (X : List TimePair) (b : Bool) (n : Nat) :=
  (List.range n).flatMap fun j =>
    if (part X (linearTime b) j).length < 10 then part X (linearTime b) j else []

theorem thinLength (X : List TimePair) (b : Bool) (n : Nat) :
    (thinFibers X b n).length ≤ 9*n := by
  induction n with
  | zero => simp [thinFibers]
  | succ n ih =>
    unfold thinFibers at *
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append]
    split
    · omega
    · simp only [List.length_nil]
      omega

theorem fiberRich {X : List TimePair} {b : Bool} {n : Nat} {p : TimePair}
    (mem : p ∈ X) (lt : linearTime b p < n) (out : p ∉ thinFibers X b n) :
    10 ≤ (part X (linearTime b) (linearTime b p)).length := by
  apply Nat.le_of_not_gt
  intro small
  apply out
  apply List.mem_flatMap.mpr
  refine ⟨linearTime b p, List.mem_range.mpr lt, ?_⟩
  rw [ite_eq_left small]
  exact (part_iff _ _).mpr ⟨mem, rfl⟩

private def blocked (D : List Nat) (z : Nat) (b : Bool) : List TimePair :=
  let m := if b then 2 else 1
  let d := z / (1+m)
  (d,d) :: ((D.map fun x => (x,(z-x)/m)) ++ (D.map fun y => (z-m*y,y)))

theorem avoidTimes (X : List TimePair) (D : List Nat) (z : Nat) (b : Bool)
    (nd : X.Nodup) (len : D.length ≤ 4)
    (rich : 10 ≤ (part X (linearTime b) z).length) :
    ∃ p ∈ X, linearTime b p = z ∧ p.1 ≠ p.2 ∧ p.1 ∉ D ∧ p.2 ∉ D := by
  apply Classical.byContradiction
  intro no
  have sub : part X (linearTime b) z ⊆ blocked D z b := by
    rintro ⟨x,y⟩ hp
    obtain ⟨mem, eq⟩ := (part_iff _ _).mp hp
    simp only [linearTime] at eq
    unfold blocked
    dsimp only
    by_cases h : x = y
    · apply List.mem_cons.mpr
      left
      cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, Prod.mk.injEq] at eq ⊢ <;> constructor <;> first | trivial | omega
    apply List.mem_cons.mpr
    right
    apply List.mem_append.mpr
    by_cases hx : x ∈ D
    · left
      apply List.mem_map.mpr
      refine ⟨x,hx,?_⟩
      cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, Prod.mk.injEq] at eq ⊢ <;> constructor <;> first | trivial | omega
    have hy : y ∈ D := Classical.byContradiction fun hy =>
      no ⟨(x,y),mem,(part_iff _ _).mp hp |>.2,h,hx,hy⟩
    right
    apply List.mem_map.mpr
    refine ⟨y,hy,?_⟩
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, Prod.mk.injEq] at eq ⊢ <;> constructor <;> first | trivial | omega
  have ndp : (part X (linearTime b) z).Nodup := nd.filter _
  have small := ndp.length_le_of_subset sub
  simp only [blocked, List.length_cons, List.length_append, List.length_map] at small
  omega

/-- The order on the list is s,u,b,w,a,τ. -/
theorem findSix (T : List Nat) (H : Nat) (nd : T.Nodup)
    (bound : ∀ t ∈ T, t ≤ H)
    (many : T.length + 9*((2*H+1)+(3*H+1)) < T.length*T.length) :
    ∃ s u b w a τ : Nat, a + 2*τ = b + 2*w ∧ a+τ = s+u ∧
      [s,u,b,w,a,τ].Nodup ∧ [s,u,b,w,a,τ] ⊆ T := by
  let X := box T T
  have nx := uniq_box nd nd
  let bad := (T.map fun t => (t,t)) ++
    thinFibers X false (2*H+1) ++ thinFibers X true (3*H+1)
  have pick : ∃ p ∈ X, p ∉ bad := by
    apply Classical.byContradiction
    intro no
    have sub : X ⊆ bad := fun p hp => Classical.byContradiction fun h => no ⟨p,hp,h⟩
    have le := nx.length_le_of_subset sub
    have := thinLength X true (3*H+1)
    have lt := thinLength X false (2*H+1)
    unfold bad at le
    rw [len_box, List.length_append, List.length_append, List.length_map] at le
    omega
  obtain ⟨⟨a,τ⟩,hp,out⟩ := pick
  obtain ⟨ha,ht⟩ := mem_box.mp hp
  have ba := bound a ha
  have bt := bound τ ht
  simp only [bad, List.mem_append, not_or] at out
  have ne : a ≠ τ := by
    rintro rfl
    exact out.1.1 (List.mem_map.mpr ⟨a,ha,rfl⟩)
  have rich := fiberRich hp (b := true) (n := 3*H+1)
    (by simp [linearTime]; omega) out.2
  obtain ⟨⟨b,w⟩,in1,eq1,d1,b1,w1⟩ :=
    avoidTimes X [a,τ] _ true nx (by simp) rich
  obtain ⟨hb,hw⟩ := mem_box.mp in1
  have rich2 := fiberRich hp (b := false) (n := 2*H+1)
    (by simp [linearTime]; omega) out.1.2
  obtain ⟨⟨s,u⟩,in2,eq2,d2,s2,u2⟩ :=
    avoidTimes X [b,w,a,τ] _ false nx (by simp) rich2
  obtain ⟨hs,hu⟩ := mem_box.mp in2
  refine ⟨s,u,b,w,a,τ,eq1.symm,eq2.symm,?_,?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at b1 w1 s2 u2
    simp [d2, s2, u2, d1, b1, w1, ne]
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

inductive Pattern : Nat → List Nat → Prop
  | last (a b : Nat) : Pattern 0 [a,b]
  | step {n : Nat} {xs : List Nat} (s u b w a τ : Nat) :
      a + 2*τ = b + 2*w → a+τ = s+u → Pattern n xs →
      Pattern (n+1) (s::u::b::w::a::τ::xs)

theorem patternLength {r : Nat} {xs : List Nat} (P : Pattern r xs) :
    xs.length = 6*r + 2 := by
  induction P with
  | last => rfl
  | step _ _ _ _ _ _ _ _ _ ih =>
    simp only [List.length_cons]
    omega

/-- Sufficient density after allowing for the removal of six times per round. -/
theorem selectTimes (r L H : Nat) (T : List Nat) (nd : T.Nodup)
    (bound : ∀ t ∈ T, t ≤ H) (two : 2 ≤ L)
    (many : H+1 + 9*((2*H+1)+(3*H+1)) < L*L) (room : L + 6*r ≤ T.length) :
    ∃ xs : List Nat, Pattern r xs ∧ xs.Nodup ∧ xs ⊆ T := by
  induction r generalizing T with
  | zero =>
    match T with
    | [] => simp at room; omega
    | [_] => simp at room; omega
    | a::b::ys =>
      have ne : a ≠ b := fun h =>
        (List.nodup_cons.mp nd).1 (List.mem_cons.mpr (Or.inl h))
      exact ⟨[a,b], .last a b, by simp [ne], by simp⟩
  | succ r ih =>
    have ub : T.length ≤ H+1 := by
      have sub : T ⊆ List.range (H+1) := fun j hj =>
        List.mem_range.mpr (Nat.lt_succ_iff.mpr (bound j hj))
      simpa using nd.length_le_of_subset sub
    have le : L ≤ T.length := by omega
    have sq := Nat.mul_le_mul le le
    obtain ⟨s,u,b,w,a,τ,one,z,ns,inc⟩ := findSix T H nd bound (by omega)
    let D := [s,u,b,w,a,τ]
    let R := T.filter fun t => !(D.contains t)
    have rem : T ⊆ D ++ R := by
      intro j hj
      by_cases h : j ∈ D
      · exact List.mem_append.mpr (Or.inl h)
      · exact List.mem_append.mpr (Or.inr (by simp [R,hj,h]))
    have count := nd.length_le_of_subset rem
    rw [List.length_append, show D.length = 6 from rfl] at count
    have sub : R ⊆ T := fun _ h => (List.mem_filter.mp h).1
    obtain ⟨xs,P,nx,sx⟩ :=
      ih R (nd.filter _) (fun t ht => bound t (sub ht)) (by omega)
    have dis : (D ++ xs).Nodup := by
      apply List.nodup_append.mpr
      refine ⟨ns,nx,?_⟩
      intro j hj k hk eq
      subst k
      have no := (List.mem_filter.mp (sx hk)).2
      simp [hj] at no
    refine ⟨D ++ xs,.step s u b w a τ one z P,dis,?_⟩
    intro t ht
    rcases List.mem_append.mp ht with h|h
    · exact inc h
    · exact sub (sx h)


private def words (H : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | m+1 => (List.range (H+1)).flatMap fun t =>
      (words H m).map fun rest => t :: rest

private theorem equalSum (D : List Nat) (k : Nat) :
    (D.map fun _ => k).sum = D.length * k := by
  induction D with
  | nil => simp
  | cons a xs ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.add_mul, Nat.one_mul,
      Nat.add_comm]

private theorem wordsLength (H m : Nat) : (words H m).length = (H+1)^m := by
  induction m with
  | zero => simp [words]
  | succ m ih =>
    rw [words, List.length_flatMap, Nat.pow_succ]
    simp [ih, equalSum, Nat.mul_comm]

private theorem wordIn (H : Nat) (xs : List Nat) (h : ∀ t ∈ xs, t ≤ H) :
    xs ∈ words H xs.length := by
  induction xs with
  | nil => simp [words]
  | cons a xs ih =>
    rw [List.length_cons, words]
    apply List.mem_flatMap.mpr
    exact ⟨a,List.mem_range.mpr (Nat.lt_succ_iff.mpr (h a (by simp))),
      List.mem_map.mpr ⟨xs,ih (fun t ht => h t (by simp [ht])),rfl⟩⟩

private theorem longest {α β : Type} (f : α → List β) (a : α) (D : List α) :
    ∃ b ∈ a::D, (D.flatMap f).length + (f a).length ≤ (D.length+1)*(f b).length := by
  induction D generalizing a with
  | nil => exact ⟨a,by simp,by simp⟩
  | cons z zs ih =>
    obtain ⟨b,hb,h⟩ := ih z
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    by_cases bigger : (f a).length ≤ (f b).length
    · exact ⟨b,List.mem_cons.mpr (Or.inr hb),by rw [Nat.add_mul, Nat.one_mul]; omega⟩
    · have h' := Nat.mul_le_mul_left (zs.length+1) (Nat.le_of_not_ge bigger)
      exact ⟨a,by simp,by rw [Nat.add_mul, Nat.one_mul]; omega⟩

/-- Select ONE pattern supported on a large sublist of the given indices. -/
theorem commonTimes {α : Type} (V : List α) (T : α → List Nat)
    (r L H : Nat) (nd : V.Nodup) (pos : 0 < V.length)
    (uniq : ∀ p ∈ V, (T p).Nodup) (bound : ∀ p ∈ V, ∀ t ∈ T p, t ≤ H)
    (two : 2 ≤ L) (many : H+1 + 9*((2*H+1)+(3*H+1)) < L*L)
    (room : ∀ p ∈ V, L + 6*r ≤ (T p).length) :
    ∃ (xs : List Nat) (P : List α), Pattern r xs ∧ xs.Nodup ∧ P.Nodup ∧ P ⊆ V ∧
      (∀ p ∈ P, xs ⊆ T p) ∧ V.length ≤ (H+1)^(6*r+2) * P.length := by
  classical
  let f := fun xs : List Nat => V.filter fun p =>
    decide (Pattern r xs ∧ xs.Nodup ∧ xs ⊆ T p)
  let W := words H (6*r+2)
  have covers : V ⊆ W.flatMap f := by
    intro p hp
    obtain ⟨xs,pat,d,sub⟩ := selectTimes r L H (T p) (uniq p hp) (bound p hp)
      two many (room p hp)
    have mem := wordIn H xs (fun t ht => bound p hp t (sub ht))
    rw [patternLength pat] at mem
    exact List.mem_flatMap.mpr ⟨xs,mem,List.mem_filter.mpr
      ⟨hp,decide_eq_true ⟨pat,d,sub⟩⟩⟩
  have count := nd.length_le_of_subset covers
  have coeff : W.length = (H+1)^(6*r+2) := wordsLength _ _
  have winner : ∃ xs, (W.flatMap f).length ≤ W.length * (f xs).length := by
    cases W with
    | nil => exact ⟨[],by simp⟩
    | cons a D =>
      obtain ⟨b,_,h⟩ := longest f a D
      exact ⟨b,by rw [List.flatMap_cons, List.length_append, List.length_cons]; omega⟩
  obtain ⟨xs,h⟩ := winner
  rw [coeff] at h
  have existsMem : ∃ p, p ∈ f xs := by
    have big := Nat.lt_of_lt_of_le pos (Nat.le_trans count h)
    cases e : f xs with
    | nil => simp [e] at big
    | cons a D => exact ⟨a,by simp⟩
  obtain ⟨p,hp⟩ := existsMem
  obtain ⟨pat,d,_⟩ := of_decide_eq_true (List.mem_filter.mp hp).2
  exact ⟨xs,f xs,pat,d,nd.filter _,fun _ hq => (List.mem_filter.mp hq).1,
    fun _ hq => (of_decide_eq_true (List.mem_filter.mp hq).2).2.2,Nat.le_trans count h⟩

end Blocks.Vertical
