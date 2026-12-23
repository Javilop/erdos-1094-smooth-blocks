import Projection
/-! Local finite obstruction in the proportional lift.
No factorization theorem is assumed. An inclusion-minimal divisor missing
from the aligned integer identifies the prime responsible for the loss. -/

namespace Blocks

def Atom (q : Nat) : Prop := 1 < q ∧ ∀ d : Nat, 1 < d → d ∣ q → d = q

/-- A positive divisor obstruction minimal for divisibility. -/
structure Hole (Y : Int) (m : Nat) : Prop where
  pos : 0 < m
  missing : ¬ (↑m : Int) ∣ Y
  proper : ∀ u : Nat, u ∣ m → u < m → (↑u : Int) ∣ Y

/-- Every nontrivial divisor contains this same prime. -/
structure Base (m q : Nat) : Prop where
  atom : Atom q
  absorbs : ∀ u : Nat, 1 < u → u ∣ m → q ∣ u

theorem findHole {Y : Int} {v : Nat} (pv : 0 < v) (bad : ¬ (↑v : Int) ∣ Y) :
    ∃ m : Nat, m ∣ v ∧ Hole Y m := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    by_cases ok : ∀ u : Nat, u ∣ v → u < v → (↑u : Int) ∣ Y
    · exact ⟨v, Nat.dvd_refl v, pv, bad, ok⟩
    · apply Classical.byContradiction
      intro fail
      apply ok
      intro u uv lt
      apply Classical.byContradiction
      intro miss
      have pu := Nat.pos_of_dvd_of_pos uv pv
      obtain ⟨m, hm, hall⟩ := ih u lt pu miss
      exact fail ⟨m, Nat.dvd_trans hm uv, hall⟩

private theorem factor {x d : Nat} (dv : d ∣ x) (lt : d < x) :
    ∃ q : Nat, 1 < q ∧ q ∣ x ∧ x = d*q := by
  obtain ⟨q,hq⟩ := dv
  refine ⟨q,?_,hq ▸ Nat.dvd_mul_left q d,hq⟩
  apply Nat.lt_of_mul_lt_mul_left (a := d)
  rw [Nat.mul_one, ← hq]
  exact lt

theorem findBase {Y : Int} {m : Nat} (H : Hole Y m) : ∃ q, Base m q := by
  let r := m.gcd Y.natAbs
  have pm := H.pos
  have pr : 0 < r := Nat.gcd_pos_of_pos_left _ pm
  have rm : r ∣ m := Nat.gcd_dvd_left _ _
  have small : r < m := by
    have le := Nat.le_of_dvd pm rm
    have ne : r ≠ m := by
      intro eq
      apply H.missing
      rw [← Int.dvd_natAbs, Int.natCast_dvd_natCast, ← eq]
      exact Nat.gcd_dvd_right _ _
    omega
  obtain ⟨q,big,qm,eq⟩ := factor rm small
  have common : ∀ u : Nat, 1 < u → u ∣ m → q ∣ u := by
    intro u hu um
    have dv : m/u ∣ m := ⟨u, (Nat.div_mul_cancel um).symm⟩
    have dy := H.proper (m/u) dv (Nat.div_lt_self pm hu)
    rw [← Int.dvd_natAbs, Int.natCast_dvd_natCast] at dy
    have dr : m/u ∣ r := Nat.dvd_gcd dv dy
    apply Nat.dvd_of_mul_dvd_mul_left pr
    rw [← eq, ← Nat.div_mul_cancel um]
    exact Nat.mul_dvd_mul dr (Nat.dvd_refl _)
  exact ⟨q, ⟨big, fun u hu uq =>
    Nat.dvd_antisymm uq (common u hu (Nat.dvd_trans uq qm))⟩, common⟩

theorem sameHole {Y : Int} {m n q : Nat} (hm : Hole Y m) (hn : Hole Y n)
    (bm : Base m q) (bn : Base n q) : m = n := by
  have mp := hm.pos
  have np := hn.pos
  have mg : m.gcd n ∣ m := Nat.gcd_dvd_left _ _
  have ng : m.gcd n ∣ n := Nat.gcd_dvd_right _ _
  have m1 : m.gcd n < m → q ∣ m / m.gcd n := by
    intro lt
    obtain ⟨r,big,div,eq⟩ := factor mg lt
    have rq : q ∣ r := bm.absorbs r big div
    have h := Nat.mul_left_cancel (Nat.gcd_pos_of_pos_left n mp)
      (Eq.trans (Nat.mul_div_cancel' mg) eq)
    rwa [h]
  have n1 : m.gcd n < n → q ∣ n / m.gcd n := by
    intro lt
    obtain ⟨r,big,div,eq⟩ := factor ng lt
    have rq : q ∣ r := bn.absorbs r big div
    have h := Nat.mul_left_cancel (Nat.gcd_pos_of_pos_left n mp)
      (Eq.trans (Nat.mul_div_cancel' ng) eq)
    rwa [h]
  have cp := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ mp) (n:=n)
  have both : m.gcd n = m ∨ m.gcd n = n := by
    have l := Nat.le_of_dvd mp mg
    have r := Nat.le_of_dvd np ng
    by_cases a : m.gcd n = m
    · exact Or.inl a
    by_cases b : m.gcd n = n
    · exact Or.inr b
    have := Nat.gcd_eq_one_iff.mp cp q (m1 (by omega)) (n1 (by omega))
    have := bm.atom.1
    omega
  rcases both with a | b
  · rw [a] at ng
    have le := Nat.le_of_dvd np ng
    by_cases eq : m=n
    · exact eq
    exact False.elim (hm.missing (hn.proper m ng (by omega)))
  · rw [b] at mg
    have le := Nat.le_of_dvd mp mg
    by_cases eq : m=n
    · exact eq
    exact False.elim (hn.missing (hm.proper n mg (by omega)))

/-- The arithmetic data after fixing one witness and its common divisors.
J is the largest index (10H in the application). The signed block is
Y + a + 1, ..., Y + a + k, and the witness entry is Y + T. -/
structure Data where
  Y : Int
  k : Nat
  a : Nat
  g : Nat
  P : Nat
  b : Nat
  T : Nat
  J : Nat
  pos : 0 < g
  high : P ≤ b
  cap : b ≤ k
  nine : b ≤ 9 * P
  short : g * J < P
  interior : T ≤ k
  lower : 40 * a ≤ T
  budget : 40 * k ≤ J * T
  hit : (↑b : Int) ∣ Y + T
  miss : ¬ (↑b : Int) ∣ Y
  aligned : ∀ u : Nat, 0 < u → u < P → (↑u : Int) ∣ Y
  rough : ∀ u : Nat, 1 < u → u ∣ b → J < u

namespace Data
variable (F : Data)

def value (j : Nat) := F.T - F.g * j * F.b

/-- Conditions on an index before the exceptional prime powers are removed. -/
structure Window (j : Nat) : Prop where
  positive : 0 < j
  limit : j ≤ F.J
  divides : F.g * j ∣ F.T
  coprime : (F.g * j).Coprime F.b
  above : F.T < 40 * F.value j
  below : 20 * F.value j < F.T

private theorem identity {j : Nat} (h : F.Window j) :
    F.value j + F.g * j * F.b = F.T := by
  have high := h.above
  unfold value at *
  omega

/-- The shifted label is in the block. Its quotient by g*j is
strictly below P; hence a missing divisor must meet g*j. -/
theorem valueBounds {j : Nat} (h : F.Window j) :
    F.a < F.value j ∧ F.value j ≤ F.a + F.k ∧
    F.g*j ∣ F.value j ∧ F.value j < F.g*j*F.P ∧ F.k < F.J * F.value j := by
  have eq := F.identity h
  have hi := h.above
  have lo := h.below
  have nb := Nat.mul_le_mul_left (F.g*j) F.nine
  rw [Nat.mul_left_comm] at nb
  have hj := h.positive
  have jp : 0 < F.J := Nat.lt_of_lt_of_le hj h.limit
  have cost := F.budget
  have gap := Nat.mul_lt_mul_of_pos_left hi jp
  rw [Nat.mul_left_comm] at gap
  have a := F.lower
  have endT := F.interior
  exact ⟨by omega, by omega, Nat.dvd_sub h.divides (Nat.dvd_mul_right _ _),
         by omega, by omega⟩

private theorem forced {j : Nat} (h : F.Window j) :
    (↑F.b : Int) ∣ F.Y + F.value j := by
  have eq : F.Y + F.value j =
      (F.Y + F.T) - ↑(F.g * j * F.b : Nat) := by
    have := F.identity h
    omega
  rw [eq]
  exact Int.dvd_sub F.hit (Int.natCast_dvd_natCast.mpr (Nat.dvd_mul_left _ _))

/-- If the label divides the anchor, the shifted entry violates the smooth
bound. The extra factor need not itself be a prime. -/
theorem oversized {j : Nat} (h : F.Window j) (dv : (↑(F.value j) : Int) ∣ F.Y) :
    ¬Bounded (F.Y + F.value j) F.k := by
  let v := F.value j
  have bv : (↑F.b : Int) ∣ F.Y + v := F.forced h
  have bad : ¬ F.b ∣ v := by
    intro vv
    have := Int.dvd_sub bv (Int.natCast_dvd_natCast.mpr vv)
    rw [Int.add_sub_cancel] at this
    exact F.miss this
  have bp : 0 < F.b := Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.zero_le _) F.short) F.high
  have gb := Nat.gcd_dvd_left F.b v
  have gne : F.b.gcd v ≠ F.b := by
    intro eq
    have := Nat.gcd_dvd_right F.b v
    rw [eq] at this
    exact bad this
  obtain ⟨u,big,ub,eq⟩ := factor gb
    (Nat.lt_of_le_of_ne (Nat.le_of_dvd bp gb) gne)
  have ul := Nat.le_trans (Nat.le_of_dvd bp ub) F.cap
  have large := F.rough _ big ub
  have mult : F.b.lcm v = u*v := by
    rw [Nat.lcm, Nat.mul_comm F.b v, Nat.mul_div_assoc _ gb, Nat.mul_comm]
    have := Nat.mul_left_cancel (Nat.gcd_pos_of_pos_left v bp)
      (Eq.trans (Nat.mul_div_cancel' gb) eq)
    rw [this]
  have av : (↑v : Int) ∣ F.Y + v := Int.dvd_add dv (Int.dvd_refl _)
  have di : (↑(u*v : Nat) : Int) ∣ F.Y + v := by
    rw [← mult, ← Int.dvd_natAbs, Int.natCast_dvd_natCast]
    rw [← Int.dvd_natAbs, Int.natCast_dvd_natCast] at av bv
    exact Nat.lcm_dvd bv av
  have p := F.valueBounds h
  have vp : 0 < v := Nat.lt_of_le_of_lt (Nat.zero_le _) p.1
  have vk : v ≤ F.k := Nat.le_trans (Nat.sub_le _ _) F.interior
  intro small
  have bound := small u v (by omega) ul vp vk di
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_right v (Nat.le_of_lt large)) bound)
    p.2.2.2.2

end Data
/-- A finite family of requests has cardinality at most the number of
available slots if each request has a slot and no slot fits two requests. -/
theorem slotCount {α : Type} [DecidableEq α] (rel : Nat → α → Prop)
    (js : List Nat) (slots : List α) (nd : js.Nodup)
    (get : ∀ j ∈ js, ∃ u ∈ slots, rel j u)
    (single : ∀ i ∈ js, ∀ j ∈ js, ∀ u, rel i u → rel j u → i = j) :
    js.length ≤ slots.length := by
  induction js generalizing slots with
  | nil => simp
  | cons i js ih =>
    obtain ⟨avoid,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨u,us,iu⟩ := get i (List.mem_cons_self ..)
    have rest : ∀ j ∈ js, ∃ v ∈ slots.erase u, rel j v := by
      intro j hj
      obtain ⟨v,vs,jv⟩ := get j (List.mem_cons_of_mem _ hj)
      have ne : v ≠ u := by
        intro eq
        subst v
        have ij := single i (List.mem_cons_self ..) j (List.mem_cons_of_mem _ hj) u iu jv
        exact avoid (ij ▸ hj)
      exact ⟨v,(List.mem_erase_of_ne ne).mpr vs,jv⟩
    have le := ih (slots.erase u) tail rest (fun a ha b hb =>
      single a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
    have pos : 0 < slots.length := List.length_pos_of_mem us
    rw [List.length_erase_of_mem us] at le
    simp only [List.length_cons]
    omega

namespace Data
variable (F : Data)

/-- A failed alignment at an index is charged to a prime in g*j. -/
def Charge (j q : Nat) : Prop :=
  ∃ m : Nat, Hole F.Y m ∧ Base m q ∧ m ∣ F.value j ∧ q ∣ F.g*j

theorem charge {j : Nat} (h : F.Window j)
    (bad : ¬ (↑(F.value j) : Int) ∣ F.Y) : ∃ q, Atom q ∧ F.Charge j q := by
  obtain ⟨vp,_,ev,lt,_⟩ := F.valueBounds h
  obtain ⟨m,vm,hm⟩ := findHole (Nat.lt_of_le_of_lt (Nat.zero_le _) vp) bad
  obtain ⟨q,hq⟩ := findBase hm
  have pm := hm.pos
  have ml : F.P ≤ m := by
    by_cases mm : m < F.P
    · exact False.elim (hm.missing (F.aligned m pm mm))
    · omega
  have kg := Nat.gcd_dvd_left m (F.g*j)
  have cp : ¬(m.Coprime (F.g*j)) := by
    intro ok
    obtain ⟨w,eq⟩ := ev
    rw [eq] at lt vm vp
    have ww := Nat.lt_of_mul_lt_mul_left lt
    have mw := ok.dvd_of_dvd_mul_left vm
    have wp := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) vp)
    have := Nat.le_of_dvd wp mw
    omega
  have pos := Nat.gcd_pos_of_pos_left (F.g*j) pm
  rw [Nat.coprime_iff_gcd_eq_one] at cp
  have qg := Nat.dvd_trans (hq.absorbs _ (by omega) kg) (Nat.gcd_dvd_right _ _)
  exact ⟨q,hq.atom,m,hm,hq,vm,qg⟩

private theorem slotUnique {i j q : Nat} (hi : F.Window i) (hj : F.Window j)
    (ci : F.Charge i q) (cj : F.Charge j q) : i = j := by
  obtain ⟨m,hm,bm,mi,qi⟩ := ci
  obtain ⟨n,hn,bn,nj,_⟩ := cj
  have eq := sameHole hm hn bm bn
  subst n
  have pm := hm.pos
  have ml : F.P ≤ m := by
    by_cases mm : m < F.P
    · exact False.elim (hm.missing (F.aligned m pm mm))
    · omega
  have cp : m.Coprime F.b := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_eq_one_iff]
    intro a am ab
    have pa := Nat.pos_of_dvd_of_pos am pm
    by_cases one : a = 1
    · exact one
    have qa := bm.absorbs _ (by omega) am
    have nq := Nat.gcd_eq_one_iff.mp hi.coprime q qi (Nat.dvd_trans qa ab)
    have := bm.atom.1
    omega
  have upper_i := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left F.g hi.limit) F.short
  have upper_j := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left F.g hj.limit) F.short
  have eqi := F.identity hi
  have eqj := F.identity hj
  have sub1 : m ∣ (F.g*i - F.g*j)*F.b := by
    rw [Nat.sub_mul, show F.g*i*F.b - F.g*j*F.b = F.value j - F.value i by omega]
    exact Nat.dvd_sub nj mi
  have sub2 : m ∣ (F.g*j - F.g*i)*F.b := by
    rw [Nat.sub_mul, show F.g*j*F.b - F.g*i*F.b = F.value i - F.value j by omega]
    exact Nat.dvd_sub mi nj
  have z1 := Nat.eq_zero_of_dvd_of_lt (cp.dvd_of_dvd_mul_right sub1) (by omega)
  have z2 := Nat.eq_zero_of_dvd_of_lt (cp.dvd_of_dvd_mul_right sub2) (by omega)
  exact Nat.mul_left_cancel F.pos (by omega)

private theorem labelUnique {i j : Nat} (hi : F.Window i) (hj : F.Window j)
    (eq : F.value i = F.value j) : i = j := by
  have pi := F.identity hi
  have pj := F.identity hj
  have bp := Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_lt_of_le F.short F.high)
  apply Nat.mul_left_cancel F.pos
  apply Nat.mul_right_cancel bp
  omega

def Factors (R : List Nat) : Prop :=
  ∀ q : Nat, Atom q → (q ≤ F.J ∨ q ∣ F.g) → q ∈ R

def Exceptions (S : List Nat) : Prop :=
  ∀ v : Nat, F.a < v → v ≤ F.a + F.k → ¬Bounded (F.Y + v) F.k → v ∈ S

private theorem factorSlot {R : List Nat} (cover : F.Factors R) {j q : Nat}
    (h : F.Window j) (pr : Atom q) (dv : q ∣ F.g*j) : q ∈ R := by
  apply cover q pr
  by_cases qg : q ∣ F.g
  · exact Or.inr qg
  have cp : q.Coprime F.g := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_eq_one_iff]
    intro a aq ag
    have := Nat.pos_of_dvd_of_pos aq (show 0 < q from Nat.lt_trans (by decide) pr.1)
    by_cases large : 1 < a
    · have eq := pr.2 a large aq
      exact False.elim (qg (eq ▸ ag))
    · omega
  exact Or.inl (Nat.le_trans (Nat.le_of_dvd h.positive (cp.dvd_of_dvd_mul_left dv)) h.limit)

/-- Each candidate index consumes either an exception or a distinct prime.
Neither input list needs to be sorted or free of repetitions. -/
theorem count {js R S : List Nat} (nd : js.Nodup)
    (windows : ∀ j ∈ js, F.Window j) (cover : F.Factors R) (exceptions : F.Exceptions S) :
    js.length ≤ R.length + S.length := by
  let slots : List (Nat ⊕ Nat) := R.map Sum.inl ++ S.map Sum.inr
  let rel : Nat → Nat ⊕ Nat → Prop := fun j u =>
    match u with
    | .inl q => F.Charge j q
    | .inr v => F.value j = v
  have get : ∀ j ∈ js, ∃ u ∈ slots, rel j u := by
    intro j hj
    have w := windows j hj
    by_cases good : (↑(F.value j) : Int) ∣ F.Y
    · obtain ⟨low,high,_⟩ := F.valueBounds w
      have mem := exceptions _ low high (F.oversized w good)
      exact ⟨Sum.inr (F.value j), by simp [slots, mem], rfl⟩
    · obtain ⟨q,pr,ch⟩ := F.charge w good
      have dv : q ∣ F.g*j := by
        obtain ⟨m,_,_,_,qj⟩ := ch
        exact qj
      have mem := F.factorSlot cover w pr dv
      exact ⟨Sum.inl q, by simp [slots, mem], ch⟩
  have single : ∀ i ∈ js, ∀ j ∈ js, ∀ u, rel i u → rel j u → i = j := by
    intro i hi j hj u a b
    cases u with
    | inl q => exact F.slotUnique (windows i hi) (windows j hj) (q:=q) a b
    | inr v =>
      change F.value i = v at a
      change F.value j = v at b
      exact F.labelUnique (windows i hi) (windows j hj) (a.trans b.symm)
  simpa [slots] using slotCount rel js slots nd get single

/-- All indices in the chosen strip are genuine candidates once the
uniform divisibility and coprimality hypotheses have been established. -/
private theorem windowAt {j : Nat} (pos : 0 < j) (limit : j ≤ F.J)
    (ed : F.g * j ∣ F.T) (cp : (F.g*j).Coprime F.b)
    (lo : 38 * F.T < 40 * F.g * F.b * j)
    (hi : 40 * F.g * F.b * j < 39 * F.T) : F.Window j := by
  have eq : 40 * F.g * F.b * j = 40 * (F.g * j * F.b) := by
    rw [Nat.mul_right_comm (40 * F.g), Nat.mul_assoc 40 F.g j, Nat.mul_assoc]
  refine ⟨pos, limit, ed, cp, ?_, ?_⟩ <;> unfold value <;> omega

/-- Quantitative version. It includes the integer rounding at both
strict edges of the interval. The output bounds the witness label T. -/
theorem proportional {R S : List Nat} (cover : F.Factors R) (exceptions : F.Exceptions S)
    (supply : ∀ j : Nat, 0 < j → j ≤ F.J → F.g*j ∣ F.T ∧ (F.g*j).Coprime F.b)
    (top : F.T ≤ F.g * F.J * F.b) :
    F.T ≤ 40 * F.g * F.b * (R.length + S.length + 1) := by
  by_cases done : F.T ≤ 40 * F.g * F.b * (R.length + S.length + 1)
  · exact done
  let w := 40 * F.g * F.b
  let t := R.length + S.length
  let u := 38*F.T / w
  have bp := Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_lt_of_le F.short F.high)
  have wp : 0 < w := Nat.mul_pos (Nat.mul_pos (by decide) F.pos) bp
  have left : 38*F.T < w * (u+1) := by
    rw [Nat.mul_comm w]
    exact (Nat.div_lt_iff_lt_mul wp).mp (Nat.lt_succ_self (38*F.T / w))
  have bound : w*u ≤ 38*F.T := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  have small : w * (t+1) < F.T := Nat.lt_of_not_ge done
  have final : w * (u+(t+1)) < 39*F.T := by rw [Nat.mul_add]; omega
  have upper : F.T * 40 ≤ w * F.J := by
    rw [Nat.mul_comm]
    have eq : w*F.J = 40 * (F.g * F.J * F.b) := by
      unfold w
      rw [Nat.mul_right_comm (40 * F.g), Nat.mul_assoc 40 F.g F.J, Nat.mul_assoc]
    rw [eq]
    exact Nat.mul_le_mul_left 40 top
  have windows : ∀ j ∈ List.range' (u+1) (t+1), F.Window j := by
    intro j hj
    obtain ⟨i,hi,ji⟩ := List.mem_range'.mp hj
    rw [Nat.one_mul] at ji
    have jp : 0 < j := by rw [ji]; exact Nat.lt_of_lt_of_le (Nat.succ_pos _) (Nat.le_add_right _ _)
    have jl : 38*F.T < w*j :=
      Nat.lt_of_lt_of_le left (Nat.mul_le_mul_left _ (by omega))
    have jr : w*j < 39*F.T :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) final
    have lim : j ≤ F.J := Nat.le_of_mul_le_mul_left (by omega : w*j ≤ w*F.J) wp
    exact F.windowAt jp lim (supply j jp lim).1 (supply j jp lim).2 jl jr
  have fail := F.count (List.nodup_range' ..) windows cover exceptions
  rw [List.length_range'] at fail
  unfold t at fail
  omega

end Data
end Blocks

namespace Blocks.Data

/-- After inserting 7*g*H*P ≤ k ≤ 8*g*H*P and J = 10*H,
all slots together force the following bound. -/
theorem ratio (F : Data) {H : Nat} {R S : List Nat}
    (scale : F.J = 10 * H) (low : 7 * F.g * H * F.P ≤ F.k)
    (high : F.k ≤ 8 * F.g * H * F.P)
    (cover : F.Factors R) (exceptions : F.Exceptions S)
    (supply : ∀ j : Nat, 0 < j → j ≤ F.J → F.g*j ∣ F.T ∧ (F.g*j).Coprime F.b) :
    7 * H * F.T ≤ 360 * F.k * (R.length + S.length + 1) := by
  have top : F.T ≤ F.g * F.J * F.b := by
    calc
      F.T ≤ F.k := F.interior
      _ ≤ 8 * F.g * H * F.P := high
      _ ≤ 10 * F.g * H * F.P :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
      _ = F.g * F.J * F.P := by rw [scale, Nat.mul_comm 10 F.g, Nat.mul_assoc F.g]
      _ ≤ F.g * F.J * F.b := Nat.mul_le_mul_left _ F.high
  have ct := F.proportional cover exceptions supply top
  let t := R.length + S.length + 1
  calc
    7 * H * F.T ≤ 7 * H * (40 * F.g * F.b * t) := Nat.mul_le_mul_left _ ct
    _ ≤ 7 * H * (40 * F.g * (9*F.P) * t) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ F.nine))
    _ = 360 * (7 * F.g * H * F.P) * t := by
      rw [← Nat.mul_assoc (40 * F.g), Nat.mul_right_comm 40 F.g 9,
          show 40 * 9 = 360 by decide]
      ac_rfl
    _ ≤ 360 * F.k * (R.length + S.length + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ low)
end Blocks.Data
