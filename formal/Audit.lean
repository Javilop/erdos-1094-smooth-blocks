import Gap
open Blocks

example {N : Int} {K d : Nat} (h : SafeMultiples N K d) (hd : 0 < d) (hk : d ≤ K) :
    (N + K) / d - N / d = ↑(K/d : Nat) := exactLength h hd hk

example {N : Int} {K d : Nat} (h : SafeMultiples N K d) (hd : 0 < d) (hk : d ≤ K) :
    Regular (N / d) (K / d) := quotient h hd hk

example {N h : Int} {d m : Nat} (orient : (↑m : Int) ∣ N / d - h) :
    (↑(d*m : Nat) : Int) ∣ N - (d*h + N % d) := liftAnchor orient

example {N B C a b : Int} {M k : Nat}
    (bm : B = N ∨ B = -N - k - 1) (cm : C = N ∨ C = -N - k - 1)
    (pa : 0 ≤ a) (ak : a < k) (pb : 0 ≤ b) (bk : b < k)
    (large : 3*k < M) (u : (↑M : Int) ∣ B - a) (v : (↑M : Int) ∣ C - b) :
    B = C ∧ a = b := oneAnchor bm cm pa ak pb bk large u v

example {Y : Int} {m n q : Nat} (hm : Hole Y m) (hn : Hole Y n)
    (bm : Base m q) (bn : Base n q) : m = n := sameHole hm hn bm bn

example (F : Blocks.Data) {j : Nat} (h : F.Window j) :
    F.a < F.value j ∧ F.value j ≤ F.a + F.k ∧
    F.g*j ∣ F.value j ∧ F.value j < F.g*j*F.P ∧ F.k < F.J * F.value j := F.valueBounds h

example (F : Blocks.Data) {j : Nat} (h : F.Window j) (dv : (↑(F.value j) : Int) ∣ F.Y) :
    ¬Bounded (F.Y + F.value j) F.k := F.oversized h dv

example (F : Blocks.Data) {j : Nat} (h : F.Window j) (bad : ¬ (↑(F.value j) : Int) ∣ F.Y) :
    ∃ q, Atom q ∧ F.Charge j q := F.charge h bad

example (F : Blocks.Data) {js R S : List Nat} (nd : js.Nodup)
    (windows : ∀ j ∈ js, F.Window j) (cover : F.Factors R) (exceptions : F.Exceptions S) :
    js.length ≤ R.length + S.length := F.count nd windows cover exceptions

example (F : Blocks.Data) {R S : List Nat} (cover : F.Factors R) (exceptions : F.Exceptions S)
    (supply : ∀ j : Nat, 0 < j → j ≤ F.J → F.g*j ∣ F.T ∧ (F.g*j).Coprime F.b)
    (top : F.T ≤ F.g * F.J * F.b) :
    F.T ≤ 40 * F.g * F.b * (R.length + S.length + 1) := F.proportional cover exceptions supply top

example (F : Blocks.Data) {H : Nat} {R S : List Nat}
    (scale : F.J = 10 * H) (low : 7 * F.g * H * F.P ≤ F.k)
    (high : F.k ≤ 8 * F.g * H * F.P)
    (cover : F.Factors R) (exceptions : F.Exceptions S)
    (supply : ∀ j : Nat, 0 < j → j ≤ F.J → F.g*j ∣ F.T ∧ (F.g*j).Coprime F.b) :
    7 * H * F.T ≤ 360 * F.k * (R.length + S.length + 1) :=
  F.ratio scale low high cover exceptions supply

example {p q d k : Nat} (hp : Atom p) (hq : Atom q)
    (ps : k < p*p) (qs : k < q*q) (pd : p ∣ d) (qd : q ∣ d)
    (pos : 0 < d) (dk : d < k) : p = q := onePrime hp hq ps qs pd qd pos dk

example {Q k M : Nat} {S : List Nat} (large : k < M)
    (separation : ∀ x ∈ S, ∀ y ∈ S, x-y < k)
    (common : ∀ x ∈ S, (∀ q : Nat, 0 < q → q ≤ Q → q ∣ x) → M ∣ x) :
    ∃ X : Nat, (X = 1 ∨ X ∈ S) ∧ ∀ x ∈ S, (∀ q : Nat, 0 < q → q ≤ Q → q ∣ x) → x = X :=
  onePosition large separation common

example {Q Y X k : Nat} {S ps : List Nat} (pq : 0 < Q)
    (separation : ∀ x ∈ S, ∀ y ∈ S, x-y < k)
    (unique : ∀ x ∈ S, (∀ q : Nat, 0 < q → q ≤ Q → q ∣ x) → x = X)
    (aligned : ∀ p ∈ ps, ∀ q : Nat, 0 < q → q ≤ Q →
      (∀ x ∈ S, ¬ p*q ∣ x) → p ∣ Y)
    (test : ∀ p ∈ ps, Atom p ∧ k < p*p ∧ ¬ p ∣ Y ∧ ¬ p ∣ X)
    (distinct : ps.Nodup) :
    2 * ps.length ≤ S.length * (S.length - 1) :=
  missedBound pq separation unique aligned test distinct

#print axioms Blocks.exactLength
#print axioms Blocks.quotient
#print axioms Blocks.liftAnchor
#print axioms Blocks.oneAnchor
#print axioms Blocks.sameHole
#print axioms Blocks.Data.valueBounds
#print axioms Blocks.Data.oversized
#print axioms Blocks.Data.charge
#print axioms Blocks.Data.count
#print axioms Blocks.Data.proportional
#print axioms Blocks.Data.ratio
#print axioms Blocks.onePrime
#print axioms Blocks.onePosition
#print axioms Blocks.missedBound
