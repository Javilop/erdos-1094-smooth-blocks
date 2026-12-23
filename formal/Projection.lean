import Init
/-! Divisibility in consecutive blocks. Only Lean's standard library is used.
The integer start is allowed to be negative. Division of integers is Euclidean. -/
namespace Blocks

/-- Products of two positive factors at most K cannot divide x if the product
exceeds K. This follows immediately from the usual smooth-part bound. -/
def Bounded (x : Int) (K : Nat) : Prop :=
  ∀ a b : Nat, 0 < a → a ≤ K → 0 < b → b ≤ K → (↑(a*b : Nat) : Int) ∣ x → a*b ≤ K

def SafeMultiples (N : Int) (K d : Nat) : Prop :=
  ∀ x : Int, N < x → x ≤ N + K → (↑d : Int) ∣ x → Bounded x K

def Regular (N : Int) (K : Nat) : Prop :=
  ∀ x : Int, N < x → x ≤ N + K → Bounded x K

/-- Every arithmetic subsequence of multiples of d has its minimum
possible length. This includes signed starts and divisors equal to K. -/
theorem exactLength {N : Int} {K d : Nat} (h : SafeMultiples N K d) (hd : 0 < d) (hk : d ≤ K) :
    (N + K) / d - N / d = ↑(K/d : Nat) := by
  have pos : (0 : Int) < d := by omega
  have nk : N / d * d ≤ N := Int.ediv_mul_le _ (by omega)
  have kd : (↑(K/d : Nat) : Int) * d ≤ K := by
    rw [Int.natCast_ediv]
    exact Int.ediv_mul_le _ (by omega)
  have lower : N / d + ↑(K/d : Nat) ≤ (N + K) / d := by
    rw [Int.le_ediv_iff_mul_le pos, Int.add_mul]
    omega
  by_cases hd1 : d = 1
  · subst d
    simp
    omega
  by_cases upper : (N + K) / d ≤ N / d + ↑(K/d : Nat)
  · omega
  let g := K/d + 1
  have big : K < g*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  have gk : g ≤ K := by
    have := Nat.div_lt_self (by omega : 0 < K) (by omega : 1 < d)
    unfold g
    omega
  have gn : 0 < g := Nat.succ_pos _
  have gp : (0 : Int) < g := by omega
  let z := N / d / g + 1
  have lt : N / d < z * g := Int.lt_ediv_add_one_mul_self _ gp
  have le : z * g ≤ N / d + g := by
    unfold z
    rw [Int.add_mul, Int.one_mul]
    exact Int.add_le_add_right (Int.ediv_mul_le _ (by omega)) _
  have top : z * g ≤ (N + K) / d := by unfold g at *; omega
  have xlo : N < z * g * d := (Int.ediv_lt_iff_lt_mul pos).mp lt
  have xhi : z * g * d ≤ N + K := (Int.le_ediv_iff_mul_le pos).mp top
  have bad := h _ xlo xhi (Int.dvd_mul_left _ _) g d (by omega) gk hd hk (by
    rw [Int.natCast_mul, Int.mul_assoc]
    exact Int.dvd_mul_left _ _)
  omega

/-- No additional divisibility assumption is needed on the quotient block. -/
theorem quotient {N : Int} {K d : Nat} (h : SafeMultiples N K d) (hd : 0 < d) (hk : d ≤ K) :
    Regular (N / d) (K / d) := by
  intro x lo hi a b ha ak hb bk ab
  have pos : (0 : Int) < d := by omega
  have l := (Int.ediv_lt_iff_lt_mul pos).mp lo
  have t := exactLength h hd hk
  have u := (Int.le_ediv_iff_mul_le pos).mp (show x ≤ (N + K) / d by omega)
  have ad := (Nat.le_div_iff_mul_le hd).mp ak
  have bK := Nat.le_trans bk (Nat.div_le_self _ _)
  have prod : (↑(a*d*b : Nat) : Int) ∣ x * d := by
    rw [Nat.mul_right_comm, Int.natCast_mul]
    exact Int.mul_dvd_mul ab (Int.dvd_refl _)
  have final := h _ l u (Int.dvd_mul_left _ _) (a*d) b (Nat.mul_pos ha hd) ad hb bK prod
  rw [Nat.mul_right_comm] at final
  exact (Nat.le_div_iff_mul_le hd).mpr final

/-- Lift an aligned quotient start. Using the remainder in [0,d) gives
an exact shift, including when N is negative. -/
theorem liftAnchor {N h : Int} {d m : Nat}
    (orient : (↑m : Int) ∣ N / d - h) :
    (↑(d*m : Nat) : Int) ∣ N - (d*h + N % d) := by
  rw [Int.natCast_mul]
  have hw : N - (d*h + N % d) = d * (N / d - h) := by
    rw [Int.mul_sub, Int.mul_ediv_self]
    omega
  rw [hw]
  exact Int.mul_dvd_mul (Int.dvd_refl _) orient

end Blocks

namespace Blocks

/-- Two anchored projection starts above the same modulus fix both the
orientation and the offset. Offsets strictly below k suffice. -/
theorem oneAnchor {N B C a b : Int} {M k : Nat}
    (bm : B = N ∨ B = -N - k - 1) (cm : C = N ∨ C = -N - k - 1)
    (pa : 0 ≤ a) (ak : a < k) (pb : 0 ≤ b) (bk : b < k)
    (large : 3*k < M) (u : (↑M : Int) ∣ B - a) (v : (↑M : Int) ∣ C - b) :
    B = C ∧ a = b := by
  have vanish : ∀ t : Int, (↑M : Int) ∣ t → -(↑M : Int) < t → t < M → t = 0 := by
    intro t div lo hi
    have d : M ∣ t.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr div)
    have := Nat.eq_zero_of_dvd_of_lt d (by omega)
    omega
  by_cases eq : B = C
  · have := vanish _ (Int.dvd_sub u v) (by omega) (by omega)
    omega
  · have sum : B + C = -(↑k : Int) - 1 := by omega
    have := vanish _ (Int.dvd_add u v) (by omega) (by omega)
    omega

end Blocks
