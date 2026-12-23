import Layer
open Blocks.Layer

example (L : Data) (b : Nat) (hb : b ≤ L.U) (zs : List Nat) (nd : zs.Nodup)
    (allowed : ∀ z ∈ zs, z ∈ L.live ∨ z ∈ L.holes)
    (cutoff : ∀ z ∈ zs, z ≤ b)
    (free : ∀ p ∈ L.live, p ≤ b → L.q p ∉ zs) :
    zs.length ≤ L.holes.length + L.a := L.spare b hb zs nd allowed cutoff free

example (L : Data) (b : Nat) :
    (L.cross b).length ≤ L.holes.length + L.a := L.cut b

example (L : Data) (W h : Nat) :
    (L.hits W h).length ≤ L.holes.length + 2*L.a + 1 := L.position W h

example (L : Data) :
    (L.live.map (fun p => p - L.q p)).sum ≤ L.U * (L.holes.length + L.a) := L.movement

example (N M : Nat) (u : Nat → Nat)
    (bounds : ∀ j, 1 ≤ j → j ≤ M → 1 ≤ u j ∧ u j ≤ j)
    (parts : ∀ j, 1 ≤ j → j ≤ M → ∀ d, d ≤ M → d ∣ N+j → d ∣ u j)
    (i : Nat) (hi : 0 < i) (le : i ≤ M) :
    u i = i := labels N M u bounds parts i hi le

#print axioms Blocks.Layer.Data.spare
#print axioms Blocks.Layer.Data.cut
#print axioms Blocks.Layer.Data.position
#print axioms Blocks.Layer.Data.movement
#print axioms Blocks.Layer.labels
