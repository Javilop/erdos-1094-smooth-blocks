import Init
/-! Finite injection argument for one layer. The entries are arbitrary
natural numbers. Primality is not used in the counting argument. -/

namespace Blocks.Layer

/-- Each retained source p has a distinct target q(p) at most p+a.
A target not above the layer cap U is retained or listed as a hole. -/
structure Data where
  live : List Nat
  holes : List Nat
  q : Nat → Nat
  a : Nat
  U : Nat
  distinct : live.Nodup
  cap : ∀ p ∈ live, p ≤ U
  step : ∀ p ∈ live, q p ≤ p+a
  slots : ∀ p ∈ live, q p ≤ U → q p ∈ live ∨ q p ∈ holes
  inj : ∀ p ∈ live, ∀ r ∈ live, q p = q r → p = r

namespace Data
variable (L : Data)

def cross (b : Nat) : List Nat :=
  L.live.filter fun p => decide (L.q p ≤ b ∧ b < p)

def hits (W h : Nat) : List Nat :=
  L.live.filter fun p => decide (L.q p + p*h = W)

private theorem images {xs : List Nat} (nd : xs.Nodup) (sub : xs ⊆ L.live) :
    (xs.map L.q).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ nd
  intro p r hp hr ne eq
  exact ne (L.inj p (sub hp) r (sub hr) eq)

private theorem interval {x s n : Nat} (lo : s ≤ x) (hi : x < s+n) :
    x ∈ List.range' s n := by
  apply List.mem_range'.mpr
  exact ⟨x-s, by omega, by rw [Nat.one_mul]; omega⟩

/-- At most a + #holes distinct slots up to b can be missed by all
retained sources at or below b. With b = U this counts the unused slots. -/
theorem spare (b : Nat) (hb : b ≤ L.U) (zs : List Nat) (nd : zs.Nodup)
    (allowed : ∀ z ∈ zs, z ∈ L.live ∨ z ∈ L.holes)
    (cutoff : ∀ z ∈ zs, z ≤ b)
    (free : ∀ p ∈ L.live, p ≤ b → L.q p ∉ zs) :
    zs.length ≤ L.holes.length + L.a := by
  let lo := L.live.filter (fun p => decide (p ≤ b))
  have mem (p : Nat) : p ∈ lo ↔ p ∈ L.live ∧ p ≤ b := by
    simp [lo]
  have sub : lo ⊆ L.live := fun {p} hp => ((mem p).mp hp).1
  have uniq : (lo.map L.q ++ zs).Nodup := by
    refine List.nodup_append.mpr ⟨L.images (L.distinct.sublist List.filter_sublist) sub,
      nd, ?_⟩
    intro x hx z hz eq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact free p (sub hp) ((mem p).mp hp).2 (eq.symm ▸ hz)
  have incl : lo.map L.q ++ zs ⊆ (lo ++ L.holes) ++ List.range' (b+1) L.a := by
    intro x hx
    have low (xb : x ≤ b) (ok : x ∈ L.live ∨ x ∈ L.holes) : x ∈ lo ++ L.holes := by
      exact List.mem_append.mpr (ok.imp (fun h => (mem x).mpr ⟨h,xb⟩) id)
    apply List.mem_append.mpr
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
      by_cases xb : L.q p ≤ b
      · exact .inl (low xb (L.slots p (sub hp) (Nat.le_trans xb hb)))
      · have := L.step p (sub hp)
        have := ((mem p).mp hp).2
        exact .inr (interval (by omega) (by omega))
    · exact .inl (low (cutoff x hx) (allowed x hx))
  have count := uniq.length_le_of_subset incl
  simp only [List.length_append, List.length_map, List.length_range'] at count
  omega

/-- Downward arrows crossing an arbitrary integer cut. -/
theorem cut (b : Nat) : (L.cross b).length ≤ L.holes.length + L.a := by
  have mem (p : Nat) : p ∈ L.cross b ↔ p ∈ L.live ∧ L.q p ≤ b ∧ b < p := by
    simp [cross]
  by_cases hb : b ≤ L.U
  · have sub : L.cross b ⊆ L.live := fun {p} hp => ((mem p).mp hp).1
    rw [← List.length_map (f := L.q)]
    apply L.spare b hb _ (L.images (L.distinct.sublist List.filter_sublist) sub)
    · intro z hz
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
      exact L.slots p (sub hp) (Nat.le_trans ((mem p).mp hp).2.1 hb)
    · intro z hz
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
      exact ((mem p).mp hp).2.1
    · intro p hp le hz
      obtain ⟨r,hr,eq⟩ := List.mem_map.mp hz
      have := L.inj r (sub hr) p hp eq
      have := ((mem r).mp hr).2.2
      omega
  · have empty : L.cross b = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro p hp
      obtain ⟨live,_,above⟩ := (mem p).mp hp
      have := L.cap p live
      omega
    simp [empty]

/-- At the fixed position W, write h = j-1. For a hit q(p)+hp=W,
either the arrow crosses floor(W/j) or p is within a below that cut. -/
theorem position (W h : Nat) :
    (L.hits W h).length ≤ L.holes.length + 2*L.a + 1 := by
  let b := W / (h+1)
  have incl : L.hits W h ⊆ L.cross b ++ List.range' (b-L.a) (L.a+1) := by
    intro p hp
    obtain ⟨live, hit⟩ := List.mem_filter.mp hp
    have eq : L.q p + p*h = W := of_decide_eq_true hit
    apply List.mem_append.mpr
    by_cases down : L.q p < p
    · have lo : L.q p ≤ b := by
        apply (Nat.le_div_iff_mul_le (by omega : 0 < h+1)).mpr
        have := Nat.mul_le_mul_right h (Nat.le_of_lt down)
        rw [Nat.mul_succ]
        omega
      have hi : b < p := by
        apply (Nat.div_lt_iff_lt_mul (by omega : 0 < h+1)).mpr
        rw [Nat.mul_succ]
        omega
      exact .inl (List.mem_filter.mpr ⟨live, decide_eq_true ⟨lo,hi⟩⟩)
    · have lo : p ≤ b := by
        apply (Nat.le_div_iff_mul_le (by omega : 0 < h+1)).mpr
        rw [Nat.mul_succ]
        omega
      have hi : b < p + L.a + 1 := by
        apply (Nat.div_lt_iff_lt_mul (by omega : 0 < h+1)).mpr
        have := L.step p live
        have := Nat.mul_le_mul_right h (by omega : p ≤ p + L.a + 1)
        rw [Nat.mul_succ]
        omega
      exact .inr (interval (by omega) (by omega))
  have nd : (L.hits W h).Nodup := L.distinct.sublist List.filter_sublist
  have count := nd.length_le_of_subset incl
  rw [List.length_append, List.length_range'] at count
  have := L.cut b
  omega

private theorem stepSum (b : Nat) (xs : List Nat) :
    (xs.map (fun p => min p (b+1) - L.q p)).sum =
    (xs.map (fun p => min p b - L.q p)).sum +
      (xs.filter (fun p => decide (L.q p ≤ b ∧ b < p))).length := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih,
        List.filter_cons]
    split
    · rename_i h
      rw [List.length_cons]
      have := of_decide_eq_true h
      omega
    · rename_i h
      have neg : ¬ (L.q p ≤ b ∧ b < p) := fun hp => h (decide_eq_true hp)
      omega

/-- Summing the crossing bounds controls the total downward displacement.
The subtraction on natural numbers is truncated at zero. -/
theorem movement :
    (L.live.map (fun p => p - L.q p)).sum ≤ L.U * (L.holes.length + L.a) := by
  have bound (b : Nat) :
      (L.live.map (fun p => min p b - L.q p)).sum ≤ b * (L.holes.length + L.a) := by
    induction b with
    | zero =>
      have aux (xs : List Nat) : (xs.map fun p => min p 0 - L.q p).sum = 0 := by
        induction xs with
        | nil => rfl
        | cons p xs ih =>
          rw [List.map_cons, List.sum_cons, ih]
          omega
      rw [aux, Nat.zero_mul]
      exact Nat.le_refl _
    | succ b ih =>
      rw [L.stepSum b L.live, Nat.succ_mul]
      exact Nat.add_le_add ih (L.cut b)
  have last : L.live.map (fun p => p - L.q p) =
      L.live.map (fun p => min p L.U - L.q p) := by
    apply List.map_congr_left
    intro p hp
    rw [Nat.min_eq_left (L.cap p hp)]
  rw [last]
  exact bound L.U

end Data

/-- If each positive label u(j) is at most j and contains every divisor
≤ M of the corresponding quotient N+j, every label is forced. -/
theorem labels (N M : Nat) (u : Nat → Nat)
    (bounds : ∀ j, 1 ≤ j → j ≤ M → 1 ≤ u j ∧ u j ≤ j)
    (parts : ∀ j, 1 ≤ j → j ≤ M → ∀ d, d ≤ M → d ∣ N+j → d ∣ u j)
    (i : Nat) (hi : 0 < i) (le : i ≤ M) :
    u i = i := by
  let j := i - N % i
  have rem := Nat.mod_lt N hi
  have pos : 1 ≤ j := by omega
  have ji : j ≤ i := by omega
  have dvd : i ∣ N+j := by
    refine ⟨N/i + 1, ?_⟩
    rw [Nat.mul_succ]
    have := Nat.mod_add_div N i
    omega
  have jm := Nat.le_trans ji le
  obtain ⟨low, high⟩ := bounds j pos jm
  have := Nat.le_of_dvd low (parts j pos jm i le dvd)
  have eq : j = i := by omega
  rw [← eq]
  omega

end Blocks.Layer
