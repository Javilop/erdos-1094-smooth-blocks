import Lift
/-! Pair counting for the short-projection gap. The hypotheses on the
anchor and the common multiple are explicit. No prime estimates are used. -/
namespace Blocks

/-- All ordered presentations of each unordered pair are handled by
one slot per pair of positions in the input list. -/
def pairs : List Nat → List (Nat × Nat)
  | [] => []
  | x :: xs => xs.map (fun y => (x,y)) ++ pairs xs

private theorem pairSlots (S : List Nat) :
    2 * (pairs S).length = S.length * (S.length - 1) := by
  induction S with
  | nil => rfl
  | cons x xs ih =>
    rw [pairs, List.length_append, List.length_map, List.length_cons,
      Nat.add_sub_cancel, Nat.mul_add, ih, Nat.succ_mul xs.length xs.length]
    cases n : xs.length with
    | zero => rfl
    | succ y =>
      rw [Nat.add_sub_cancel, Nat.mul_succ (y+1) y]
      omega

private theorem pairMem {x y : Nat} {S : List Nat} (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) :
    (x,y) ∈ pairs S ∨ (y,x) ∈ pairs S := by
  induction S with
  | nil => simp at hx
  | cons a xs ih =>
    rw [pairs]
    rcases List.mem_cons.mp hx with ex | mx
    · subst a
      have my := (List.mem_cons.mp hy).resolve_left (Ne.symm ne)
      exact Or.inl (List.mem_append_left _ (List.mem_map.mpr ⟨y,my,rfl⟩))
    rcases List.mem_cons.mp hy with ey | my
    · subst a
      exact Or.inr (List.mem_append_left _ (List.mem_map.mpr ⟨x,mx,rfl⟩))
    rcases ih mx my with h | h
    · exact Or.inl (List.mem_append_right _ h)
    · exact Or.inr (List.mem_append_right _ h)

/-- Every distinct pair of positions at separation below k can carry
at most one common prime of square greater than k. -/
theorem onePrime {p q d k : Nat} (hp : Atom p) (hq : Atom q)
    (ps : k < p*p) (qs : k < q*q) (pd : p ∣ d) (qd : q ∣ d)
    (pos : 0 < d) (dk : d < k) : p = q := by
  by_cases eq : p = q
  · exact eq
  have cop : p.Coprime q := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_eq_one_iff]
    intro a ap aq
    have pp := Nat.pos_of_dvd_of_pos ap (show 0 < p by have := hp.1; omega)
    by_cases large : 1 < a
    · exact False.elim (eq ((hp.2 a large ap).symm.trans (hq.2 a large aq)))
    · omega
  have le := Nat.le_of_dvd pos (cop.mul_dvd_of_dvd_of_dvd pd qd)
  by_cases pq : p ≤ q
  · have := Nat.mul_le_mul_left p pq
    omega
  · have := Nat.mul_le_mul_right q (Nat.le_of_not_ge pq)
    omega

/-- A common multiple controls every single occurrence. For a prime
not dividing the anchor, no positive q through Q can be free. -/
theorem twice {Q p Y X : Nat} {S : List Nat} (pq : 0 < Q)
    (aligned : ∀ q : Nat, 0 < q → q ≤ Q →
      (∀ x ∈ S, ¬ p*q ∣ x) → p ∣ Y)
    (unique : ∀ x ∈ S, (∀ q : Nat, 0 < q → q ≤ Q → q ∣ x) → x = X)
    (miss : ¬ p ∣ Y) (outside : ¬ p ∣ X) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ p ∣ x ∧ p ∣ y := by
  have each : ∀ q : Nat, 0 < q → q ≤ Q → ∃ x ∈ S, p*q ∣ x := by
    intro q pos cap
    apply Classical.byContradiction
    intro bad
    exact miss (aligned q pos cap (fun x mem dv => bad ⟨x,mem,dv⟩))
  obtain ⟨x,xs,px⟩ := each 1 (by decide) pq
  rw [Nat.mul_one] at px
  apply Classical.byContradiction
  intro bad
  have eq := unique x xs (by
    intro q pos cap
    obtain ⟨y,ys,py⟩ := each q pos cap
    have same : x = y := by
      by_cases ok : x = y
      · exact ok
      exact False.elim (bad ⟨x,xs,y,ys,ok,px,Nat.dvd_trans (Nat.dvd_mul_right _ _) py⟩)
    rw [same]
    exact Nat.dvd_trans (Nat.dvd_mul_left _ _) py)
  exact outside (eq ▸ px)

/-- Primes missed by both anchors have pairwise disjoint pair-slots.
The separation assumption holds for any sublist of k consecutive integers. -/
theorem missedBound {Q Y X k : Nat} {S ps : List Nat} (pq : 0 < Q)
    (separation : ∀ x ∈ S, ∀ y ∈ S, x-y < k)
    (unique : ∀ x ∈ S, (∀ q : Nat, 0 < q → q ≤ Q → q ∣ x) → x = X)
    (aligned : ∀ p ∈ ps, ∀ q : Nat, 0 < q → q ≤ Q →
      (∀ x ∈ S, ¬ p*q ∣ x) → p ∣ Y)
    (test : ∀ p ∈ ps, Atom p ∧ k < p*p ∧ ¬ p ∣ Y ∧ ¬ p ∣ X)
    (distinct : ps.Nodup) :
    2 * ps.length ≤ S.length * (S.length - 1) := by
  let rel : Nat → Nat × Nat → Prop := fun p a =>
    a.1 ∈ S ∧ a.2 ∈ S ∧ a.1 ≠ a.2 ∧ p ∣ a.1 ∧ p ∣ a.2
  have get : ∀ p ∈ ps, ∃ z ∈ pairs S, rel p z := by
    intro p pm
    obtain ⟨_,_,u,v⟩ := test p pm
    obtain ⟨x,xs,y,ys,ne,px,py⟩ := twice pq (aligned p pm) unique u v
    rcases pairMem xs ys ne with h | h
    · exact ⟨(x,y), h, xs,ys,ne,px,py⟩
    · exact ⟨(y,x), h, ys,xs,Ne.symm ne,py,px⟩
  have single : ∀ p ∈ ps, ∀ q ∈ ps, ∀ z, rel p z → rel q z → p=q := by
    intro p pm q qm z rz sz
    obtain ⟨pr,psq,_⟩ := test p pm
    obtain ⟨qr,qsq,_⟩ := test q qm
    obtain ⟨a,b,c,pa,pb⟩ := rz
    obtain ⟨_,_,_,qa,qb⟩ := sz
    by_cases lt : z.1 < z.2
    · exact onePrime pr qr psq qsq (Nat.dvd_sub pb pa) (Nat.dvd_sub qb qa)
        (by omega) (separation _ b _ a)
    · exact onePrime pr qr psq qsq (Nat.dvd_sub pa pb) (Nat.dvd_sub qa qb)
        (by omega) (separation _ a _ b)
  rw [← pairSlots]
  exact Nat.mul_le_mul_left _ (slotCount rel ps (pairs S) distinct get single)
end Blocks

namespace Blocks

/-- If M is the lcm of [1,Q], the hypothesis 'common' is its defining
universal property on the exceptional positions. The default 1 is used
if there is no position divisible by all of [1,Q]. -/
theorem onePosition {Q k M : Nat} {S : List Nat} (large : k < M)
    (separation : ∀ x ∈ S, ∀ y ∈ S, x-y < k)
    (common : ∀ x ∈ S, (∀ q : Nat, 0 < q → q ≤ Q → q ∣ x) → M ∣ x) :
    ∃ X : Nat, (X = 1 ∨ X ∈ S) ∧ ∀ x ∈ S, (∀ q : Nat, 0 < q → q ≤ Q → q ∣ x) → x = X := by
  by_cases some : ∃ x ∈ S, M ∣ x
  · obtain ⟨X,xs,mx⟩ := some
    refine ⟨X,Or.inr xs,?_⟩
    intro x mem dv
    have d := common x mem dv
    have d1 := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub d mx)
      (Nat.lt_trans (separation x mem X xs) large)
    have d2 := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub mx d)
      (Nat.lt_trans (separation X xs x mem) large)
    omega
  · exact ⟨1, Or.inl rfl, fun x xs dv => False.elim (some ⟨x,xs,common x xs dv⟩)⟩

end Blocks
