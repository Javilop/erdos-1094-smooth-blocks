import Vertical
open Blocks.Vertical

example {α β : Type} [DecidableEq β] (W : List α) (F : α → β) (R : List β)
    (nd : W.Nodup) (rangeF : ∀ x ∈ W, F x ∈ R) :
    W.length * W.length ≤ R.length * (pairs W F R).length := pair_bound W F R nd rangeF

example (a b : Row) (eq : F a = F b) :
    b.z = (b.x+b.y) - a.x - h a := recover a b eq

example {W : List Row} (sep : Distinct W) (a b c d : Row) (bW : b ∈ W) (dW : d ∈ W)
    (ab : F a = F b) (cd : F c = F d) (same : code (a,b) = code (c,d)) :
    a = c ∧ b = d := inject sep a b c d bW dW ab cd same

example (W : List Row) (H A B C : List Int)
    (nd : W.Nodup) (nb : B.Nodup) (nc : C.Nodup) (sep : Distinct W)
    (cover : ∀ a ∈ W, h a ∈ H ∧ a.x ∈ A ∧ a.x+a.y ∈ B ∧ a.x+a.z ∈ B ∧
      2*a.x+a.y ∈ C) :
    W.length * W.length ≤ (C.length * B.length) * (H.length * (A.length * B.length)) :=
  collision W H A B C nd nb nc sep cover

example (q : Int) (U : List (Int × Int)) (S : List Int) (nq : q ≠ 0)
    (nd : U.Nodup) (valid : ∀ p ∈ U, p.2 ∈ S ∧ p.2-q*p.1 ∈ S) :
    U.length ≤ S.length * S.length := charge q U S nq nd valid

example (T : List Int) (N : Nat) (U : Int → List (Int × Int)) (S : Int → List Int)
    (nonzero : ∀ q ∈ T, q ≠ 0) (size : ∀ q ∈ T, (S q).length ≤ N)
    (nd : ∀ q ∈ T, (U q).Nodup)
    (valid : ∀ q ∈ T, ∀ p ∈ U q, p.2 ∈ S q ∧ p.2-q*p.1 ∈ S q) :
    sumBy T (fun q => (U q).length) ≤ T.length * (N*N) := budget T N U S nonzero size nd valid

#print axioms Blocks.Vertical.pair_bound
#print axioms Blocks.Vertical.recover
#print axioms Blocks.Vertical.inject
#print axioms Blocks.Vertical.collision
#print axioms Blocks.Vertical.charge
#print axioms Blocks.Vertical.budget
