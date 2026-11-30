/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 or MIT license; see LICENSE.
SPDX-License-Identifier: MIT
-/
module
public import Init

/-!
# Disproof of Kamenetsky's Conjecture on OEIS A173419

OEIS sequence [A173419](https://oeis.org/A173419) (introduced by Charles R. Greathouse IV, 2010)
gives the length `a(n)` of the shortest straight-line program computing `n` starting from `1`
using addition, subtraction, and multiplication: `x_0 = 1`, `x_m = n`, and for each `1 ≤ k ≤ m`,
`x_k = x_i + x_j`, `x_k = x_i - x_j`, or `x_k = x_i * x_j` for some `0 ≤ i, j < k`.

In December 2019, Dmitry Kamenetsky conjectured on OEIS A173419 that `a(p) ≥ a(p - 1)` for
every prime `p`. Rosario Patanè (arXiv:2609.28512, September 2026) disproved this conjecture,
identifying all four counterexample primes below `5000`, the smallest being `p = 3359` with
`a(3359) = 7 < 8 = a(3358)`.

This file provides a self-contained, kernel-verified disproof via the smallest counterexample
`p = 3359`:
1. `IsPrime 3359`.
2. `HasComputation 7 3359`, witnessed by `(1, 2, 4, 16, 15, 225, 3375, 3359)`, giving `A173419 3359 ≤ 7`.
3. `¬ HasComputation 7 3358`, proved by sign-invariance (`Int.natAbs` reduction to strictly
   positive duplicate-free chains) together with a verified kernel-reduced exhaustive search
   over all reachable 5-step states plus a 2-step backwards-reachability bound, giving
   `A173419 3358 ≥ 8`.
We also verify the exact values `A173419 3359 = 7` and `A173419 3358 = 8`.
-/

/-- `IsPrime p` holds iff `p ≥ 2` and the only natural divisors of `p` are `1` and `p`. -/
@[expose] public def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- `HasComputation m target` holds iff there exists a straight-line program
    `x 0, x 1, ..., x m` in `Int` starting at `x 0 = 1` and ending at `x m = target`,
    where each step `x k` (`1 ≤ k ≤ m`) is `x i + x j`, `x i - x j`, or `x i * x j`
    for some `0 ≤ i, j < k`. -/
@[expose] public def HasComputation (m : Nat) (target : Int) : Prop :=
  ∃ x : Nat → Int,
    x 0 = 1 ∧
    x m = target ∧
    ∀ k : Nat, 1 ≤ k → k ≤ m →
      ∃ i j : Nat, i < k ∧ j < k ∧
        (x k = x i + x j ∨ x k = x i - x j ∨ x k = x i * x j)

/-- `IsA173419 n m` holds iff `m` is the length of a shortest straight-line program
    computing `n` from `1` using addition, subtraction, and multiplication (OEIS A173419). -/
@[expose] public def IsA173419 (n m : Nat) : Prop :=
  HasComputation m (n : Int) ∧ ∀ k : Nat, HasComputation k (n : Int) → m ≤ k

public theorem hasComputation_nat (n : Nat) : ∃ m : Nat, HasComputation m (n : Int) :=
  Nat.casesOn (motive := fun n => ∃ m : Nat, HasComputation m (n : Int)) n
    ⟨1, fun k => if k = 0 then (1 : Int) else 0, rfl, rfl, fun k hk1 hk2 =>
      let hk : k = 1 := Nat.le_antisymm hk2 hk1
      ⟨0, 0, hk1, hk1, Or.inr (Or.inl (Eq.subst (motive := fun t => (if t = 0 then (1 : Int) else 0) = (1 : Int) - 1) hk.symm rfl))⟩⟩
    (fun m =>
      ⟨m, fun k => Int.ofNat (k + 1), rfl, rfl, fun k hk1 _ =>
        ⟨k - 1, 0, Nat.sub_lt hk1 (Nat.succ_pos 0), hk1,
          Or.inl (congrArg (fun t => Int.ofNat (t + 1)) (Nat.sub_add_cancel hk1).symm)⟩⟩)

public theorem exists_min_nat_le {P : Nat → Prop} :
    ∀ d m : Nat, m ≤ d → P m → ∃ r : Nat, P r ∧ ∀ k : Nat, P k → r ≤ k :=
  Nat.rec (motive := fun d => ∀ m : Nat, m ≤ d → P m → ∃ r : Nat, P r ∧ ∀ k : Nat, P k → r ≤ k)
    (fun _ hm hpm => ⟨0, Eq.subst (motive := P) (Nat.eq_zero_of_le_zero hm) hpm, fun _ _ => Nat.zero_le _⟩)
    (fun d ih m hm hpm =>
      Or.elim (Classical.em (∃ j : Nat, j ≤ d ∧ P j))
        (fun h => Exists.elim h fun j h1 => ih j h1.1 h1.2)
        (fun hex =>
          ⟨m, hpm, fun k hpk =>
            Or.elim (Nat.lt_or_ge k (d + 1))
              (fun hlt => False.elim (hex ⟨k, Nat.le_of_lt_succ hlt, hpk⟩))
              (fun hge => Nat.le_trans hm hge)⟩))

/-- Every natural number `n` has a well-defined minimum straight-line program length. -/
public theorem exists_isA173419 (n : Nat) : ∃ m : Nat, IsA173419 n m :=
  Exists.elim (hasComputation_nat n) fun m hm => exists_min_nat_le m m (Nat.le_refl m) hm

/-- OEIS A173419: the minimum number of addition, subtraction, or multiplication steps
    required to compute `n` starting from `1`. -/
@[expose] public noncomputable def A173419 (n : Nat) : Nat :=
  Classical.choose (exists_isA173419 n)

/-! ## Proof Infrastructure -/

private theorem a173419_spec (n : Nat) : IsA173419 n (A173419 n) :=
  Classical.choose_spec (exists_isA173419 n)

private theorem a173419_le {n m : Nat} (h : HasComputation m (n : Int)) : A173419 n ≤ m :=
  (a173419_spec n).2 m h

private theorem hasComputation_a173419 (n : Nat) : HasComputation (A173419 n) (n : Int) :=
  (a173419_spec n).1

private theorem nat_beq_false {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with
  | false => rfl
  | true => exact False.elim (h (Nat.eq_of_beq_eq_true hb))

private theorem nat_beq_self (a : Nat) : Nat.beq a a = true := by
  cases hb : Nat.beq a a with
  | true => rfl
  | false => exact False.elim (Nat.ne_of_beq_eq_false hb rfl)

/-! ### Step 1: Primality of 3359 -/

private def noDivRange (n lo : Nat) : Nat → Bool
  | 0 => true
  | d + 1 =>
    match Nat.ble lo (d + 1) with
    | false => true
    | true =>
      match Nat.beq (Nat.mod n (d + 1)) 0 with
      | true => false
      | false => noDivRange n lo d

private theorem noDivRange_sound (n lo : Nat) (hlo_pos : 1 ≤ lo) :
    ∀ hi : Nat, noDivRange n lo hi = true → ∀ d : Nat, lo ≤ d → d ≤ hi → n % d ≠ 0 := by
  intro hi
  induction hi with
  | zero => intro _ d hlo hhi; omega
  | succ hi ih =>
    intro hok d hlo hhi
    unfold noDivRange at hok
    have hble : Nat.ble lo (hi + 1) = true := Nat.ble_eq.mpr (by omega)
    rw [hble] at hok
    cases hmod : Nat.beq (Nat.mod n (hi + 1)) 0 with
    | true =>
      rw [hmod] at hok
      cases hok
    | false =>
      rw [hmod] at hok
      by_cases hdeq : d = hi + 1
      · subst hdeq
        intro heq
        have hmod' : Nat.mod n (hi + 1) = 0 := heq
        rw [hmod'] at hmod
        exact Bool.noConfusion hmod
      · exact ih hok d hlo (by omega)

private theorem noDiv3359_ok : noDivRange 3359 2 58 = true := rfl

private theorem isPrime_3359 : IsPrime 3359 := by
  refine ⟨by omega, ?_⟩
  intro d hd
  obtain ⟨q, hq⟩ := hd
  have hd_pos : 1 ≤ d := by
    cases d with
    | zero => simp at hq
    | succ _ => omega
  have hq_pos : 1 ≤ q := by
    cases q with
    | zero => simp at hq
    | succ _ => omega
  by_cases hd58 : d ≤ 58
  · by_cases hd1 : d = 1
    · exact Or.inl hd1
    · have hmod0 : 3359 % d = 0 := by rw [hq]; exact Nat.mul_mod_right d q
      exact False.elim (noDivRange_sound 3359 2 (by omega) 58 noDiv3359_ok d (by omega) hd58 hmod0)
  · have hq58 : q ≤ 58 := by
      by_cases hq59 : 59 ≤ q
      · have hmul : 59 * 59 ≤ d * q := Nat.mul_le_mul (by omega) hq59
        omega
      · omega
    by_cases hq1 : q = 1
    · rw [hq1, Nat.mul_one] at hq
      exact Or.inr hq.symm
    · have hmod0 : 3359 % q = 0 := by rw [hq]; exact Nat.mul_mod_left d q
      exact False.elim (noDivRange_sound 3359 2 (by omega) 58 noDiv3359_ok q (by omega) hq58 hmod0)

/-! ### Step 2: Explicit Straight-Line Programs for 3359 (7 steps) and 3358 (8 steps) -/

private def chain3359 : Nat → Int
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 16
  | 4 => 15
  | 5 => 225
  | 6 => 3375
  | 7 => 3359
  | _ => 3358

private theorem chain3359_step (k : Nat) (hk1 : 1 ≤ k) (hk8 : k ≤ 8) :
    ∃ i j : Nat, i < k ∧ j < k ∧
      (chain3359 k = chain3359 i + chain3359 j ∨
       chain3359 k = chain3359 i - chain3359 j ∨
       chain3359 k = chain3359 i * chain3359 j) := by
  match k with
  | 1 => exact ⟨0, 0, by omega, by omega, Or.inl rfl⟩
  | 2 => exact ⟨1, 1, by omega, by omega, Or.inl rfl⟩
  | 3 => exact ⟨2, 2, by omega, by omega, Or.inr (Or.inr rfl)⟩
  | 4 => exact ⟨3, 0, by omega, by omega, Or.inr (Or.inl rfl)⟩
  | 5 => exact ⟨4, 4, by omega, by omega, Or.inr (Or.inr rfl)⟩
  | 6 => exact ⟨5, 4, by omega, by omega, Or.inr (Or.inr rfl)⟩
  | 7 => exact ⟨6, 3, by omega, by omega, Or.inr (Or.inl rfl)⟩
  | 8 => exact ⟨7, 0, by omega, by omega, Or.inr (Or.inl rfl)⟩

private theorem hasComputation_7_3359 : HasComputation 7 (3359 : Int) :=
  ⟨chain3359, rfl, rfl, fun k hk1 hk7 => chain3359_step k hk1 (by omega)⟩

private theorem hasComputation_8_3358 : HasComputation 8 (3358 : Int) :=
  ⟨chain3359, rfl, rfl, fun k hk1 hk8 => chain3359_step k hk1 hk8⟩

/-! ### Step 3: Monotonicity of `HasComputation` -/

private theorem hasComputation_succ {m : Nat} {t : Int} (h : HasComputation m t) :
    HasComputation (m + 1) t := by
  obtain ⟨x, hx0, hxm, hstep⟩ := h
  have hnot : ¬ (m + 1 ≤ m) := by omega
  refine ⟨fun k => if k ≤ m then x k else x m, ?_, ?_, ?_⟩
  · simp [hx0]
  · simp [hnot, hxm]
  · intro k hk1 hkm
    by_cases hk : k ≤ m
    · obtain ⟨i, j, hi, hj, hop⟩ := hstep k hk1 hk
      refine ⟨i, j, hi, hj, ?_⟩
      have him : i ≤ m := by omega
      have hjm : j ≤ m := by omega
      simpa [hk, him, hjm] using hop
    · have hkeq : k = m + 1 := by omega
      subst hkeq
      refine ⟨m, 0, by omega, by omega, Or.inr (Or.inr ?_)⟩
      simp [hnot, hx0]

private theorem hasComputation_le {k m : Nat} {t : Int} (h : HasComputation k t) (hkm : k ≤ m) :
    HasComputation m t := by
  induction m with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    exact h
  | succ m ih =>
    by_cases hle : k ≤ m
    · exact hasComputation_succ (ih hle)
    · have hkeq : k = m + 1 := by omega
      subst hkeq
      exact h

/-! ### Step 4: Sign-Invariance and Zero/Duplicate Elimination -/

private def absDiff (a b : Nat) : Nat :=
  match Nat.ble b a with
  | true => Nat.sub a b
  | false => Nat.sub b a

private theorem absDiff_eq_of_ge {a b : Nat} (h : b ≤ a) : absDiff a b = a - b := by
  unfold absDiff
  rw [Nat.ble_eq.mpr h]
  rfl

private theorem absDiff_eq_of_lt {a b : Nat} (h : a < b) : absDiff a b = b - a := by
  unfold absDiff
  have hfalse : Nat.ble b a = false := by
    cases hb : Nat.ble b a with
    | false => rfl
    | true =>
      have := Nat.ble_eq.mp hb
      omega
  rw [hfalse]
  rfl

private theorem absDiff_symm (a b : Nat) : absDiff a b = absDiff b a := by
  by_cases h : b ≤ a
  · by_cases heq : a = b
    · subst heq; rfl
    · rw [absDiff_eq_of_ge h, absDiff_eq_of_lt (by omega)]
  · rw [absDiff_eq_of_lt (by omega), absDiff_eq_of_ge (by omega)]

private def IsStepVal (a b v : Nat) : Prop :=
  v = a + b ∨ v = absDiff a b ∨ v = a * b

private theorem isStepVal_symm {a b v : Nat} (h : IsStepVal a b v) : IsStepVal b a v := by
  rcases h with rfl | rfl | rfl
  · exact Or.inl (Nat.add_comm a b)
  · exact Or.inr (Or.inl (absDiff_symm a b))
  · exact Or.inr (Or.inr (Nat.mul_comm a b))

private theorem natAbs_add_cases (a b : Int) :
    (a + b).natAbs = a.natAbs + b.natAbs ∨ (a + b).natAbs = absDiff a.natAbs b.natAbs := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      left
      show (Int.ofNat (m + n)).natAbs = m + n
      rfl
    | negSucc n =>
      right
      have hm : Int.ofNat m = (m : Int) := rfl
      have hn : Int.negSucc n = -((n + 1 : Nat) : Int) := rfl
      rw [hm, hn]
      simp only [Int.natAbs_natCast, Int.natAbs_neg]
      by_cases h : n + 1 ≤ m
      · rw [absDiff_eq_of_ge h]
        omega
      · rw [absDiff_eq_of_lt (by omega)]
        omega
  | negSucc m =>
    cases b with
    | ofNat n =>
      right
      have hm : Int.negSucc m = -((m + 1 : Nat) : Int) := rfl
      have hn : Int.ofNat n = (n : Int) := rfl
      rw [hm, hn]
      simp only [Int.natAbs_natCast, Int.natAbs_neg]
      by_cases h : n ≤ m + 1
      · rw [absDiff_eq_of_ge h]
        omega
      · rw [absDiff_eq_of_lt (by omega)]
        omega
    | negSucc n =>
      left
      omega

private theorem natAbs_step {a b v : Int}
    (h : v = a + b ∨ v = a - b ∨ v = a * b) :
    IsStepVal a.natAbs b.natAbs v.natAbs := by
  rcases h with rfl | rfl | rfl
  · rcases natAbs_add_cases a b with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
  · have hsub : a - b = a + (-b) := by omega
    rw [hsub]
    rcases natAbs_add_cases a (-b) with h1 | h2
    · rw [Int.natAbs_neg] at h1
      exact Or.inl h1
    · rw [Int.natAbs_neg] at h2
      exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Int.natAbs_mul a b))

private theorem isStepVal_zero_left {b v : Nat} (h : IsStepVal 0 b v) : v = 0 ∨ v = b := by
  rcases h with rfl | rfl | rfl
  · exact Or.inr (Nat.zero_add b)
  · by_cases hb : b = 0
    · subst hb; exact Or.inl rfl
    · rw [absDiff_eq_of_lt (by omega)]; exact Or.inr (Nat.sub_zero b)
  · exact Or.inl (Nat.zero_mul b)

private inductive ReachStrict : Nat → List Nat → Nat → Prop where
  | here {s T} : T ∈ s → ReachStrict 0 s T
  | step {k s v T} :
      0 < v →
      v ∉ s →
      (∃ a ∈ s, ∃ b ∈ s, IsStepVal a b v) →
      ReachStrict k (v :: s) T →
      ReachStrict (k + 1) s T

private theorem hasComputation_imp_reachStrict {m T : Nat}
    (hcomp : HasComputation m (T : Int)) (hT : 0 < T) :
    ∃ r : Nat, r ≤ m ∧ ReachStrict r [1] T := by
  obtain ⟨x, hx0, hxm, hstep⟩ := hcomp
  have haux : ∀ d k : Nat, ∀ s : List Nat,
      k + d = m →
      (∀ i : Nat, i ≤ k → x i = 0 ∨ (x i).natAbs ∈ s) →
      ∃ r : Nat, r ≤ d ∧ ReachStrict r s T := by
    intro d
    induction d with
    | zero =>
      intro k s hkm hinv
      have hk : k = m := by omega
      rcases hinv k (Nat.le_refl k) with h0 | hmem
      · rw [hk, hxm] at h0
        omega
      · rw [hk, hxm] at hmem
        exact ⟨0, Nat.le_refl 0, ReachStrict.here (by simpa using hmem)⟩
    | succ d ih =>
      intro k s hkm hinv
      let v := (x (k + 1)).natAbs
      by_cases hv0 : v = 0
      · have hinv' : ∀ i : Nat, i ≤ k + 1 → x i = 0 ∨ (x i).natAbs ∈ s := by
          intro i hi
          by_cases hik : i ≤ k
          · exact hinv i hik
          · have hieq : i = k + 1 := by omega
            subst hieq
            left
            exact Int.natAbs_eq_zero.mp hv0
        obtain ⟨r, hrd, hreach⟩ := ih (k + 1) s (by omega) hinv'
        exact ⟨r, by omega, hreach⟩
      · by_cases hvs : v ∈ s
        · have hinv' : ∀ i : Nat, i ≤ k + 1 → x i = 0 ∨ (x i).natAbs ∈ s := by
            intro i hi
            by_cases hik : i ≤ k
            · exact hinv i hik
            · have hieq : i = k + 1 := by omega
              subst hieq
              exact Or.inr hvs
          obtain ⟨r, hrd, hreach⟩ := ih (k + 1) s (by omega) hinv'
          exact ⟨r, by omega, hreach⟩
        · obtain ⟨i, j, hik, hjk, hop⟩ := hstep (k + 1) (by omega) (by omega)
          have hsv : IsStepVal (x i).natAbs (x j).natAbs v := natAbs_step hop
          have hi_mem : (x i).natAbs ∈ s := by
            rcases hinv i (by omega) with hi0 | him
            · rw [hi0] at hsv
              rcases isStepVal_zero_left hsv with h0 | hveq
              · exact False.elim (hv0 h0)
              · rcases hinv j (by omega) with hj0 | hjm
                · rw [hj0] at hveq
                  exact False.elim (hv0 hveq)
                · rw [← hveq] at hjm
                  exact False.elim (hvs hjm)
            · exact him
          have hj_mem : (x j).natAbs ∈ s := by
            rcases hinv j (by omega) with hj0 | hjm
            · have hsv' := isStepVal_symm hsv
              rw [hj0] at hsv'
              rcases isStepVal_zero_left hsv' with h0 | hveq
              · exact False.elim (hv0 h0)
              · rw [← hveq] at hi_mem
                exact False.elim (hvs hi_mem)
            · exact hjm
          have hinv' : ∀ t : Nat, t ≤ k + 1 → x t = 0 ∨ (x t).natAbs ∈ v :: s := by
            intro t ht
            by_cases htk : t ≤ k
            · rcases hinv t htk with ht0 | htm
              · exact Or.inl ht0
              · exact Or.inr (List.mem_cons_of_mem v htm)
            · have hteq : t = k + 1 := by omega
              subst hteq
              exact Or.inr List.mem_cons_self
          obtain ⟨r, hrd, hreach⟩ := ih (k + 1) (v :: s) (by omega) hinv'
          exact ⟨r + 1, by omega,
            ReachStrict.step (by omega) hvs ⟨(x i).natAbs, hi_mem, (x j).natAbs, hj_mem, hsv⟩ hreach⟩
  refine haux m 0 [1] (by omega) ?_
  intro i hi
  have hi0 : i = 0 := by omega
  subst hi0
  right
  rw [hx0]
  exact List.mem_cons_self

/-! ### Step 5: Pure Kernel-Reduced Exhaustive Checker Infrastructure -/

private def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => match Nat.beq x y with | true => true | false => memNat x ys

private theorem memNat_iff (x : Nat) : ∀ s : List Nat, memNat x s = true ↔ x ∈ s := by
  intro s
  induction s with
  | nil => simp [memNat]
  | cons y ys ih =>
    unfold memNat
    cases h : Nat.beq x y with
    | true =>
      have hxy : x = y := Nat.eq_of_beq_eq_true h
      subst hxy
      simp
    | false =>
      have hxy : x ≠ y := Nat.ne_of_beq_eq_false h
      simp [ih, hxy]

private theorem memNat_false_iff (x : Nat) (s : List Nat) : memNat x s = false ↔ x ∉ s := by
  cases hm : memNat x s with
  | true =>
    have := (memNat_iff x s).mp hm
    simp [this]
  | false =>
    simp only [true_iff]
    intro hmem
    have := (memNat_iff x s).mpr hmem
    rw [hm] at this
    exact Bool.noConfusion this

private def insertFresh (s : List Nat) (acc : List Nat) (v : Nat) : List Nat :=
  match Nat.beq v 0 with
  | true => acc
  | false =>
    match memNat v s with
    | true => acc
    | false =>
      match memNat v acc with
      | true => acc
      | false => v :: acc

private theorem mem_insertFresh_of_mem {s acc : List Nat} {v x : Nat} (hx : x ∈ acc) :
    x ∈ insertFresh s acc v := by
  unfold insertFresh
  cases Nat.beq v 0 <;> simp only []
  · cases memNat v s <;> simp only []
    · cases memNat v acc <;> simp only []
      · exact List.mem_cons_of_mem v hx
      · exact hx
    · exact hx
  · exact hx

private theorem mem_insertFresh_self {s acc : List Nat} {v : Nat} (hv0 : 0 < v) (hvs : v ∉ s) :
    v ∈ insertFresh s acc v := by
  unfold insertFresh
  have hbeq0 : Nat.beq v 0 = false := nat_beq_false (by omega)
  have hmems : memNat v s = false := (memNat_false_iff v s).mpr hvs
  rw [hbeq0, hmems]
  cases ha : memNat v acc with
  | true => exact (memNat_iff v acc).mp ha
  | false => exact List.mem_cons_self

private def addPairsFor (s : List Nat) (a : Nat) : List Nat → List Nat → List Nat
  | [], acc => acc
  | b :: bs, acc =>
      let acc := insertFresh s acc (Nat.add a b)
      let acc := insertFresh s acc (absDiff a b)
      let acc := insertFresh s acc (Nat.mul a b)
      addPairsFor s a bs acc

private theorem mem_addPairsFor_of_mem {s : List Nat} {a : Nat} :
    ∀ bs acc : List Nat, ∀ x : Nat, x ∈ acc → x ∈ addPairsFor s a bs acc := by
  intro bs
  induction bs with
  | nil => intro acc x hx; exact hx
  | cons b bs ih =>
    intro acc x hx
    exact ih _ x (mem_insertFresh_of_mem (mem_insertFresh_of_mem (mem_insertFresh_of_mem hx)))

private theorem mem_addPairsFor_step {s : List Nat} {a : Nat} :
    ∀ bs acc : List Nat, ∀ b v : Nat,
      0 < v → v ∉ s → b ∈ bs → IsStepVal a b v → v ∈ addPairsFor s a bs acc := by
  intro bs
  induction bs with
  | nil => intro _ _ _ _ _ h; cases h
  | cons b' bs ih =>
    intro acc b v hv0 hvs hb hstep
    unfold addPairsFor
    rcases List.mem_cons.mp hb with rfl | hbs
    · rcases hstep with rfl | rfl | rfl
      · exact mem_addPairsFor_of_mem bs _ _
          (mem_insertFresh_of_mem (mem_insertFresh_of_mem (mem_insertFresh_self hv0 hvs)))
      · exact mem_addPairsFor_of_mem bs _ _
          (mem_insertFresh_of_mem (mem_insertFresh_self hv0 hvs))
      · exact mem_addPairsFor_of_mem bs _ _
          (mem_insertFresh_self hv0 hvs)
    · exact ih _ b v hv0 hvs hbs hstep

private def nextValsAux (s : List Nat) : List Nat → List Nat → List Nat
  | [], acc => acc
  | a :: rest, acc =>
      let acc := addPairsFor s a (a :: rest) acc
      nextValsAux s rest acc

private theorem mem_nextValsAux_of_mem {s : List Nat} :
    ∀ t acc : List Nat, ∀ x : Nat, x ∈ acc → x ∈ nextValsAux s t acc := by
  intro t
  induction t with
  | nil => intro acc x hx; exact hx
  | cons a rest ih =>
    intro acc x hx
    exact ih _ x (mem_addPairsFor_of_mem (a :: rest) acc x hx)

private theorem mem_nextValsAux_step {s : List Nat} :
    ∀ t acc : List Nat, ∀ a b v : Nat,
      0 < v → v ∉ s → a ∈ t → b ∈ t → IsStepVal a b v → v ∈ nextValsAux s t acc := by
  intro t
  induction t with
  | nil => intro _ _ _ _ _ _ ha; cases ha
  | cons x rest ih =>
    intro acc a b v hv0 hvs ha hb hstep
    unfold nextValsAux
    rcases List.mem_cons.mp ha with rfl | hare
    · exact mem_nextValsAux_of_mem rest _ v
        (mem_addPairsFor_step (a :: rest) acc b v hv0 hvs hb hstep)
    · rcases List.mem_cons.mp hb with rfl | hbre
      · exact mem_nextValsAux_of_mem rest _ v
          (mem_addPairsFor_step (b :: rest) acc a v hv0 hvs (List.mem_cons_of_mem b hare)
            (isStepVal_symm hstep))
      · exact ih _ a b v hv0 hvs hare hbre hstep

private def nextVals (s : List Nat) : List Nat :=
  nextValsAux s s []

private theorem nextVals_complete {s : List Nat} {a b v : Nat}
    (hv0 : 0 < v) (hvs : v ∉ s) (ha : a ∈ s) (hb : b ∈ s) (hstep : IsStepVal a b v) :
    v ∈ nextVals s :=
  mem_nextValsAux_step s [] a b v hv0 hvs ha hb hstep

private def allCheckNat (f : Nat → Bool) : List Nat → Bool
  | [] => true
  | v :: vs =>
      match f v with
      | true => allCheckNat f vs
      | false => false

private theorem allCheckNat_sound {f : Nat → Bool} :
    ∀ vs : List Nat, allCheckNat f vs = true → ∀ v : Nat, v ∈ vs → f v = true := by
  intro vs
  induction vs with
  | nil => intro _ _ h; cases h
  | cons x xs ih =>
    intro hok v hv
    unfold allCheckNat at hok
    cases hfx : f x with
    | false => rw [hfx] at hok; cases hok
    | true =>
      rw [hfx] at hok
      rcases List.mem_cons.mp hv with rfl | hxs
      · exact hfx
      · exact ih hok v hxs

/-! ### Step 6: Arithmetic Lemmas for 3358 and 1679 -/

private theorem not_sq_3358 (v : Nat) : v * v ≠ 3358 := by
  by_cases hv : v ≤ 57
  · have hmul : v * v ≤ 57 * 57 := Nat.mul_le_mul hv hv
    omega
  · have hmul : 58 * 58 ≤ v * v := Nat.mul_le_mul (by omega) (by omega)
    omega

private theorem not_sq_3359 (v : Nat) : v * v ≠ 3359 := by
  by_cases hv : v ≤ 57
  · have hmul : v * v ≤ 57 * 57 := Nat.mul_le_mul hv hv
    omega
  · have hmul : 58 * 58 ≤ v * v := Nat.mul_le_mul (by omega) (by omega)
    omega

private theorem noDiv1679_ok : noDivRange 1679 30 57 = true := rfl

private theorem mul_eq_1679_bound {a b : Nat} (ha : a ≤ 57) (hb : b ≤ 57) : a * b ≠ 1679 := by
  intro h
  have ha30 : 30 ≤ a := by
    by_cases hlt : a ≤ 29
    · have hmul : a * b ≤ 29 * 57 := Nat.mul_le_mul hlt hb
      omega
    · omega
  have hmod0 : 1679 % a = 0 := by rw [← h]; exact Nat.mul_mod_right a b
  exact noDivRange_sound 1679 30 (by omega) 57 noDiv1679_ok a ha30 ha hmod0

private def checkSmallDivs3358 : Nat → Bool
  | 0 => true
  | d + 1 =>
    let ok :=
      match Nat.beq (Nat.mod 3358 (d + 1)) 0 with
      | false => true
      | true =>
        match Nat.beq (d + 1) 1 with
        | true => true
        | false =>
          match Nat.beq (d + 1) 2 with
          | true => true
          | false =>
            match Nat.beq (d + 1) 23 with
            | true => true
            | false => Nat.beq (d + 1) 46
    match ok with
    | true => checkSmallDivs3358 d
    | false => false

private theorem checkSmallDivs3358_ok : checkSmallDivs3358 58 = true := rfl

private theorem checkSmallDivs3358_sound :
    ∀ hi : Nat, checkSmallDivs3358 hi = true →
      ∀ d : Nat, 1 ≤ d → d ≤ hi → 3358 % d = 0 →
        d = 1 ∨ d = 2 ∨ d = 23 ∨ d = 46 := by
  intro hi
  induction hi with
  | zero => intro _ d hd1 hd0; omega
  | succ hi ih =>
    intro hok d hd1 hdhi hmod
    unfold checkSmallDivs3358 at hok
    by_cases hdeq : d = hi + 1
    · subst hdeq
      have hmod' : Nat.mod 3358 (hi + 1) = 0 := hmod
      rw [hmod'] at hok
      dsimp only at hok
      cases h1 : Nat.beq (hi + 1) 1 with
      | true => exact Or.inl (Nat.eq_of_beq_eq_true h1)
      | false =>
        rw [h1] at hok
        cases h2 : Nat.beq (hi + 1) 2 with
        | true => exact Or.inr (Or.inl (Nat.eq_of_beq_eq_true h2))
        | false =>
          rw [h2] at hok
          cases h23 : Nat.beq (hi + 1) 23 with
          | true => exact Or.inr (Or.inr (Or.inl (Nat.eq_of_beq_eq_true h23)))
          | false =>
            rw [h23] at hok
            cases h46 : Nat.beq (hi + 1) 46 with
            | true => exact Or.inr (Or.inr (Or.inr (Nat.eq_of_beq_eq_true h46)))
            | false =>
              rw [h46] at hok
              cases hok
    · have hrec : checkSmallDivs3358 hi = true := by
        cases h0 : Nat.beq (Nat.mod 3358 (hi + 1)) 0 with
        | false => rw [h0] at hok; exact hok
        | true =>
          rw [h0] at hok
          cases h1 : Nat.beq (hi + 1) 1 with
          | true => rw [h1] at hok; exact hok
          | false =>
            rw [h1] at hok
            cases h2 : Nat.beq (hi + 1) 2 with
            | true => rw [h2] at hok; exact hok
            | false =>
              rw [h2] at hok
              cases h23 : Nat.beq (hi + 1) 23 with
              | true => rw [h23] at hok; exact hok
              | false =>
                rw [h23] at hok
                cases h46 : Nat.beq (hi + 1) 46 with
                | true => rw [h46] at hok; exact hok
                | false => rw [h46] at hok; cases hok
      exact ih hrec d hd1 (by omega) hmod

private theorem mul_eq_3358_cases {v c : Nat} (h : v * c = 3358) :
    (v = 3358 ∧ c = 1) ∨ (v = 1679 ∧ c = 2) ∨
    (v = 146 ∧ c = 23) ∨ (v = 73 ∧ c = 46) ∨
    (v = 46 ∧ c = 73) ∨ (v = 23 ∧ c = 146) ∨
    (v = 2 ∧ c = 1679) ∨ (v = 1 ∧ c = 3358) := by
  have hv1 : 1 ≤ v := by cases v <;> simp_all
  have hc1 : 1 ≤ c := by cases c <;> simp_all
  by_cases hv58 : v ≤ 58
  · have hmod : 3358 % v = 0 := by rw [← h]; exact Nat.mul_mod_right v c
    rcases checkSmallDivs3358_sound 58 checkSmallDivs3358_ok v hv1 hv58 hmod with
      rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))))
  · have hc58 : c ≤ 58 := by
      by_cases hc59 : 59 ≤ c
      · have hmul : 59 * 59 ≤ v * c := Nat.mul_le_mul (by omega) hc59
        omega
      · omega
    have hmod : 3358 % c = 0 := by rw [← h]; exact Nat.mul_mod_left v c
    rcases checkSmallDivs3358_sound 58 checkSmallDivs3358_ok c hc1 hc58 hmod with
      rfl | rfl | rfl | rfl
    · exact Or.inl ⟨by omega, rfl⟩
    · exact Or.inr (Or.inl ⟨by omega, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩)))

/-! ### Step 7: Soundness of the Fast 3358 Checker -/

private def ListMaxBound (M : Nat) (s : List Nat) : Prop :=
  ∀ x : Nat, x ∈ s → x ≤ M

private theorem listMaxBound_cons {M v : Nat} {s : List Nat} (hM : ListMaxBound M s) :
    ListMaxBound (match Nat.ble M v with | true => v | false => M) (v :: s) := by
  intro x hx
  rcases List.mem_cons.mp hx with hxv | hxs
  · subst hxv
    cases hb : Nat.ble M x with
    | true => exact Nat.le_refl x
    | false =>
      have : ¬ (M ≤ x) := fun hle => by rw [Nat.ble_eq.mpr hle] at hb; exact Bool.noConfusion hb
      dsimp only
      omega
  · have hxM := hM x hxs
    cases hb : Nat.ble M v with
    | true =>
      have hMv := Nat.ble_eq.mp hb
      dsimp only
      omega
    | false => exact hxM

private theorem isStepVal_le_57sq {a b v : Nat} (ha : a ≤ 57) (hb : b ≤ 57) (h : IsStepVal a b v) :
    v ≤ 3249 := by
  rcases h with rfl | rfl | rfl
  · omega
  · by_cases hba : b ≤ a
    · rw [absDiff_eq_of_ge hba]; omega
    · rw [absDiff_eq_of_lt (by omega)]; omega
  · have hmul : a * b ≤ 57 * 57 := Nat.mul_le_mul ha hb
    omega

private def isSpecialDiv3358 (c : Nat) : Bool :=
  match Nat.beq c 23 with
  | true => true
  | false =>
    match Nat.beq c 46 with
    | true => true
    | false =>
      match Nat.beq c 73 with
      | true => true
      | false =>
        match Nat.beq c 146 with
        | true => true
        | false =>
          match Nat.beq c 1679 with
          | true => true
          | false => Nat.beq c 3358

private def hasSpecialDiv3358 : List Nat → Bool
  | [] => false
  | c :: cs =>
      match isSpecialDiv3358 c with
      | true => true
      | false => hasSpecialDiv3358 cs

private theorem hasSpecialDiv3358_of_mem {s : List Nat} {c : Nat}
    (hc : c ∈ s) (hsp : isSpecialDiv3358 c = true) :
    hasSpecialDiv3358 s = true := by
  induction s with
  | nil => cases hc
  | cons x xs ih =>
    unfold hasSpecialDiv3358
    rcases List.mem_cons.mp hc with rfl | hxs
    · rw [hsp]
    · cases isSpecialDiv3358 x with
      | true => rfl
      | false => exact ih hxs

private theorem hasSpecialDiv3358_cons (v : Nat) (s : List Nat) :
    hasSpecialDiv3358 (v :: s) =
      (match hasSpecialDiv3358 s with | true => true | false => isSpecialDiv3358 v) := by
  show (match isSpecialDiv3358 v with | true => true | false => hasSpecialDiv3358 s) = _
  cases isSpecialDiv3358 v <;> cases hasSpecialDiv3358 s <;> rfl

private def hitFast3358 (s : List Nat) (loAdd v : Nat) : Bool :=
  match Nat.ble 1679 v with
  | false => false
  | true =>
    match Nat.beq v 1679 with
    | true => true
    | false =>
      match Nat.ble loAdd v with
      | false => false
      | true =>
        match Nat.beq v 3358 with
        | true => true
        | false => memNat (absDiff v 3358) s

private def pairBadFast3358 (s : List Nat) (loAdd : Nat) (a : Nat) : List Nat → Bool
  | [] => false
  | b :: bs =>
      match hitFast3358 s loAdd (Nat.mul a b) with
      | true => true
      | false => pairBadFast3358 s loAdd a bs

private def pairsBadFast3358 (s : List Nat) (loAdd : Nat) : List Nat → Bool
  | [] => false
  | a :: rest =>
      match pairBadFast3358 s loAdd a (a :: rest) with
      | true => true
      | false => pairsBadFast3358 s loAdd rest

private def isBadV3358 (s : List Nat) (loAdd M : Nat) (v : Nat) : Bool :=
  let addHit :=
    match Nat.ble loAdd v with
    | false => false
    | true =>
      match Nat.beq v 3358 with
      | true => true
      | false =>
        match memNat (absDiff v 3358) s with
        | true => true
        | false =>
          match Nat.ble 3359 M with
          | true => memNat (Nat.add v 3358) s
          | false => false
  match addHit with
  | true => true
  | false =>
    match Nat.beq v 1679 with
    | true => true
    | false =>
      match Nat.ble v 146 with
      | false => false
      | true =>
        match Nat.beq v 146 with
        | true => memNat 23 s
        | false =>
          match Nat.beq v 73 with
          | true => memNat 46 s
          | false =>
            match Nat.beq v 46 with
            | true => memNat 73 s
            | false =>
              match Nat.beq v 23 with
              | true => memNat 146 s
              | false =>
                match Nat.beq v 2 with
                | true => memNat 1679 s
                | false =>
                  match Nat.beq v 1 with
                  | true => memNat 3358 s
                  | false => false

private def pairBad3358 (s : List Nat) (loAdd M : Nat) (a : Nat) : List Nat → Bool
  | [] => false
  | b :: bs =>
      match isBadV3358 s loAdd M (Nat.add a b) with
      | true => true
      | false =>
        match isBadV3358 s loAdd M (absDiff a b) with
        | true => true
        | false =>
          match isBadV3358 s loAdd M (Nat.mul a b) with
          | true => true
          | false => pairBad3358 s loAdd M a bs

private def pairsBad3358 (s : List Nat) (loAdd M : Nat) : List Nat → Bool
  | [] => false
  | a :: rest =>
      match pairBad3358 s loAdd M a (a :: rest) with
      | true => true
      | false => pairsBad3358 s loAdd M rest

private def checkLeaf3358 (M : Nat) (hDiv : Bool) (s : List Nat) : Bool :=
  match Nat.ble M 57 with
  | true =>
    match hDiv with
    | false => true
    | true =>
      match pairsBad3358 s (Nat.sub 3358 M) M s with
      | true => false
      | false => true
  | false =>
    match memNat 3358 s with
    | true => false
    | false =>
      let loAdd := Nat.sub 3358 M
      match hDiv with
      | false =>
        match Nat.ble M 839 with
        | true =>
          match pairsBadFast3358 s loAdd s with | true => false | false => true
        | false =>
          match pairsBad3358 s loAdd M s with | true => false | false => true
      | true =>
        match pairsBad3358 s loAdd M s with | true => false | false => true

private def checkChildV3358 (M : Nat) (hDiv : Bool) (s : List Nat) (v : Nat) : Bool :=
  let M' := match Nat.ble M v with | true => v | false => M
  let hDiv' := match hDiv with | true => true | false => isSpecialDiv3358 v
  match Nat.ble M' 57 with
  | true =>
    match hDiv' with
    | false => true
    | true =>
      match memNat v s with
      | true => true
      | false => checkLeaf3358 M' true (v :: s)
  | false =>
    match memNat v s with
    | true => true
    | false => checkLeaf3358 M' hDiv' (v :: s)

private def checkStep4Pair (M : Nat) (hDiv : Bool) (s : List Nat) (a : Nat) : List Nat → Bool
  | [] => true
  | b :: bs =>
      match checkChildV3358 M hDiv s (Nat.add a b) with
      | false => false
      | true =>
        match checkChildV3358 M hDiv s (absDiff a b) with
        | false => false
        | true =>
          match checkChildV3358 M hDiv s (Nat.mul a b) with
          | false => false
          | true => checkStep4Pair M hDiv s a bs

private def checkStep4Pairs (M : Nat) (hDiv : Bool) (s : List Nat) : List Nat → Bool
  | [] => true
  | a :: rest =>
      match checkStep4Pair M hDiv s a (a :: rest) with
      | false => false
      | true => checkStep4Pairs M hDiv s rest

private def checkDepth1_3358 (M : Nat) (s : List Nat) : Bool :=
  let hDiv := hasSpecialDiv3358 s
  match checkLeaf3358 M hDiv s with
  | false => false
  | true => checkStep4Pairs M hDiv s s

private def checkSafeFast3358 : Nat → Nat → List Nat → Bool
  | 0, M, s => checkDepth1_3358 M s
  | d + 1, M, s =>
      match memNat 3358 s with
      | true => false
      | false =>
        allCheckNat (fun v =>
          let M' := match Nat.ble M v with | true => v | false => M
          checkSafeFast3358 d M' (v :: s)) (nextVals s)

private theorem pairBad3358_false {s : List Nat} {loAdd M a : Nat} :
    ∀ bs : List Nat, pairBad3358 s loAdd M a bs = false →
      ∀ b v : Nat, b ∈ bs → IsStepVal a b v → isBadV3358 s loAdd M v = false := by
  intro bs
  induction bs with
  | nil => intro _ _ _ h; cases h
  | cons b' bs ih =>
    intro hfalse b v hb hstep
    unfold pairBad3358 at hfalse
    cases h1 : isBadV3358 s loAdd M (Nat.add a b') with
    | true => rw [h1] at hfalse; cases hfalse
    | false =>
      rw [h1] at hfalse
      cases h2 : isBadV3358 s loAdd M (absDiff a b') with
      | true => rw [h2] at hfalse; cases hfalse
      | false =>
        rw [h2] at hfalse
        cases h3 : isBadV3358 s loAdd M (Nat.mul a b') with
        | true => rw [h3] at hfalse; cases hfalse
        | false =>
          rw [h3] at hfalse
          rcases List.mem_cons.mp hb with rfl | hbs
          · rcases hstep with rfl | rfl | rfl
            · exact h1
            · exact h2
            · exact h3
          · exact ih hfalse b v hbs hstep

private theorem pairsBad3358_false {s : List Nat} {loAdd M : Nat} :
    ∀ t : List Nat, pairsBad3358 s loAdd M t = false →
      ∀ a b v : Nat, a ∈ t → b ∈ t → IsStepVal a b v → isBadV3358 s loAdd M v = false := by
  intro t
  induction t with
  | nil => intro _ _ _ _ h; cases h
  | cons x rest ih =>
    intro hfalse a b v ha hb hstep
    unfold pairsBad3358 at hfalse
    cases hp : pairBad3358 s loAdd M x (x :: rest) with
    | true => rw [hp] at hfalse; cases hfalse
    | false =>
      rw [hp] at hfalse
      rcases List.mem_cons.mp ha with rfl | hare
      · exact pairBad3358_false (a :: rest) hp b v hb hstep
      · rcases List.mem_cons.mp hb with rfl | hbre
        · exact pairBad3358_false (b :: rest) hp a v (List.mem_cons_of_mem b hare) (isStepVal_symm hstep)
        · exact ih hfalse a b v hare hbre hstep

private theorem hitFast3358_false {s : List Nat} {loAdd v : Nat}
    (hlo1 : 1679 < loAdd) (hlo2 : loAdd ≤ 3358)
    (hhit : hitFast3358 s loAdd v = false) :
    v ≠ 1679 ∧ v ≠ 3358 ∧ (loAdd ≤ v → absDiff v 3358 ∉ s) := by
  unfold hitFast3358 at hhit
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    subst heq
    cases hhit
  · intro heq
    subst heq
    have hb1 : Nat.ble 1679 3358 = true := rfl
    have hq1 : Nat.beq 3358 1679 = false := rfl
    have hb2 : Nat.ble loAdd 3358 = true := Nat.ble_eq.mpr hlo2
    rw [hb1, hq1, hb2] at hhit
    cases hhit
  · intro hge hmem
    have hb1 : Nat.ble 1679 v = true := Nat.ble_eq.mpr (by omega)
    have hq1 : Nat.beq v 1679 = false := nat_beq_false (by omega)
    have hb2 : Nat.ble loAdd v = true := Nat.ble_eq.mpr hge
    rw [hb1, hq1, hb2] at hhit
    cases hq2 : Nat.beq v 3358 with
    | true => rw [hq2] at hhit; cases hhit
    | false =>
      rw [hq2] at hhit
      rw [(memNat_iff (absDiff v 3358) s).mpr hmem] at hhit
      cases hhit

private theorem pairBadFast3358_false {s : List Nat} {loAdd a : Nat}
    (hlo1 : 1679 < loAdd) (hlo2 : loAdd ≤ 3358) :
    ∀ bs : List Nat, pairBadFast3358 s loAdd a bs = false →
      ∀ b : Nat, b ∈ bs →
        a * b ≠ 1679 ∧ a * b ≠ 3358 ∧ (loAdd ≤ a * b → absDiff (a * b) 3358 ∉ s) := by
  intro bs
  induction bs with
  | nil => intro _ _ h; cases h
  | cons b' bs ih =>
    intro hfalse b hb
    unfold pairBadFast3358 at hfalse
    cases hhit : hitFast3358 s loAdd (Nat.mul a b') with
    | true => rw [hhit] at hfalse; cases hfalse
    | false =>
      rw [hhit] at hfalse
      rcases List.mem_cons.mp hb with rfl | hbs
      · exact hitFast3358_false hlo1 hlo2 hhit
      · exact ih hfalse b hbs

private theorem pairsBadFast3358_false {s : List Nat} {loAdd : Nat}
    (hlo1 : 1679 < loAdd) (hlo2 : loAdd ≤ 3358) :
    ∀ t : List Nat, pairsBadFast3358 s loAdd t = false →
      ∀ a b : Nat, a ∈ t → b ∈ t →
        a * b ≠ 1679 ∧ a * b ≠ 3358 ∧ (loAdd ≤ a * b → absDiff (a * b) 3358 ∉ s) := by
  intro t
  induction t with
  | nil => intro _ _ _ h; cases h
  | cons x rest ih =>
    intro hfalse a b ha hb
    unfold pairsBadFast3358 at hfalse
    cases hp : pairBadFast3358 s loAdd x (x :: rest) with
    | true => rw [hp] at hfalse; cases hfalse
    | false =>
      rw [hp] at hfalse
      rcases List.mem_cons.mp ha with rfl | hare
      · exact pairBadFast3358_false hlo1 hlo2 (a :: rest) hp b hb
      · rcases List.mem_cons.mp hb with rfl | hbre
        · have h := pairBadFast3358_false hlo1 hlo2 (b :: rest) hp a (List.mem_cons_of_mem b hare)
          rw [Nat.mul_comm] at h
          exact h
        · exact ih hfalse a b hare hbre

private theorem isBadV3358_false_contradicts {s : List Nat} {M v : Nat}
    (hM : ListMaxBound M s) (hv0 : 0 < v)
    (hbad : isBadV3358 s (Nat.sub 3358 M) M v = false) :
    v ≠ 3358 ∧ v ≠ 1679 ∧
    (∀ c ∈ s, ¬ IsStepVal v c 3358) := by
  have hadd_false :
      (match Nat.ble (Nat.sub 3358 M) v with
      | false => false
      | true =>
        match Nat.beq v 3358 with
        | true => true
        | false =>
          match memNat (absDiff v 3358) s with
          | true => true
          | false =>
            match Nat.ble 3359 M with
            | true => memNat (Nat.add v 3358) s
            | false => false) = false := by
    unfold isBadV3358 at hbad
    dsimp only at hbad
    cases ha : (match Nat.ble (Nat.sub 3358 M) v with
      | false => false
      | true =>
        match Nat.beq v 3358 with
        | true => true
        | false =>
          match memNat (absDiff v 3358) s with
          | true => true
          | false =>
            match Nat.ble 3359 M with
            | true => memNat (Nat.add v 3358) s
            | false => false) with
    | true => rw [ha] at hbad; cases hbad
    | false => rfl
  have hrest :
      (match Nat.beq v 1679 with
      | true => true
      | false =>
        match Nat.ble v 146 with
        | false => false
        | true =>
          match Nat.beq v 146 with
          | true => memNat 23 s
          | false =>
            match Nat.beq v 73 with
            | true => memNat 46 s
            | false =>
              match Nat.beq v 46 with
              | true => memNat 73 s
              | false =>
                match Nat.beq v 23 with
                | true => memNat 146 s
                | false =>
                  match Nat.beq v 2 with
                  | true => memNat 1679 s
                  | false =>
                    match Nat.beq v 1 with
                    | true => memNat 3358 s
                    | false => false) = false := by
    unfold isBadV3358 at hbad
    dsimp only at hbad
    rw [hadd_false] at hbad
    exact hbad
  have hv3358 : v ≠ 3358 := by
    intro heq
    subst heq
    have hb : Nat.ble (Nat.sub 3358 M) 3358 = true := Nat.ble_eq.mpr (Nat.sub_le 3358 M)
    rw [hb] at hadd_false
    cases hadd_false
  have hv1679 : v ≠ 1679 := by
    intro heq
    subst heq
    cases hrest
  refine ⟨hv3358, hv1679, ?_⟩
  intro c hc hstep
  have hcM : c ≤ M := hM c hc
  rcases hstep with hsum | hdiff | hmul
  · -- 3358 = v + c
    have hge : Nat.sub 3358 M ≤ v := by show 3358 - M ≤ v; omega
    have hb : Nat.ble (Nat.sub 3358 M) v = true := Nat.ble_eq.mpr hge
    have hneq : Nat.beq v 3358 = false := nat_beq_false hv3358
    have habs : absDiff v 3358 = c := by rw [absDiff_eq_of_lt (by omega)]; omega
    rw [hb, hneq, habs, (memNat_iff c s).mpr hc] at hadd_false
    cases hadd_false
  · -- 3358 = absDiff v c
    by_cases hcv : c ≤ v
    · rw [absDiff_eq_of_ge hcv] at hdiff
      have hge : Nat.sub 3358 M ≤ v := by show 3358 - M ≤ v; omega
      have hb : Nat.ble (Nat.sub 3358 M) v = true := Nat.ble_eq.mpr hge
      have hneq : Nat.beq v 3358 = false := nat_beq_false hv3358
      have habs : absDiff v 3358 = c := by rw [absDiff_eq_of_ge (by omega)]; omega
      rw [hb, hneq, habs, (memNat_iff c s).mpr hc] at hadd_false
      cases hadd_false
    · rw [absDiff_eq_of_lt (by omega)] at hdiff
      have hMbig : 3359 ≤ M := by omega
      have hsub0 : Nat.sub 3358 M = 0 := by show 3358 - M = 0; omega
      have hb : Nat.ble (Nat.sub 3358 M) v = true := by rw [hsub0]; exact Nat.ble_eq.mpr (Nat.zero_le v)
      have hneq : Nat.beq v 3358 = false := nat_beq_false hv3358
      have hbM : Nat.ble 3359 M = true := Nat.ble_eq.mpr hMbig
      have hceq : Nat.add v 3358 = c := by show v + 3358 = c; omega
      rw [hb, hneq] at hadd_false
      cases hma : memNat (absDiff v 3358) s with
      | true => rw [hma] at hadd_false; cases hadd_false
      | false =>
        rw [hma, hbM, hceq, (memNat_iff c s).mpr hc] at hadd_false
        cases hadd_false
  · -- 3358 = v * c
    rcases mul_eq_3358_cases hmul.symm with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hv3358 rfl
    · exact hv1679 rfl
    · change memNat 23 s = false at hrest
      rw [(memNat_iff 23 s).mpr hc] at hrest; cases hrest
    · change memNat 46 s = false at hrest
      rw [(memNat_iff 46 s).mpr hc] at hrest; cases hrest
    · change memNat 73 s = false at hrest
      rw [(memNat_iff 73 s).mpr hc] at hrest; cases hrest
    · change memNat 146 s = false at hrest
      rw [(memNat_iff 146 s).mpr hc] at hrest; cases hrest
    · change memNat 1679 s = false at hrest
      rw [(memNat_iff 1679 s).mpr hc] at hrest; cases hrest
    · change memNat 3358 s = false at hrest
      rw [(memNat_iff 3358 s).mpr hc] at hrest; cases hrest

private theorem checkLeaf3358_sound {M : Nat} {s : List Nat}
    (hM : ListMaxBound M s)
    (hok : checkLeaf3358 M (hasSpecialDiv3358 s) s = true) :
    ∀ r : Nat, r ≤ 2 → ¬ ReachStrict r s 3358 := by
  intro r hr hreach
  have hcases :
      3358 ∈ s ∨
      (∃ a ∈ s, ∃ b ∈ s, IsStepVal a b 3358) ∨
      (∃ a ∈ s, ∃ b ∈ s, ∃ v : Nat, 0 < v ∧ IsStepVal a b v ∧ (v = 1679 ∨ ∃ c ∈ s, IsStepVal v c 3358)) := by
    cases hreach with
    | here hmem => exact Or.inl hmem
    | @step k1 _ v _ hv0 hvs hprod hreach1 =>
      obtain ⟨a, ha, b, hb, hstep_v⟩ := hprod
      cases hreach1 with
      | here hmem1 =>
        rcases List.mem_cons.mp hmem1 with rfl | hmem_s
        · exact Or.inr (Or.inl ⟨a, ha, b, hb, hstep_v⟩)
        · exact Or.inl hmem_s
      | @step k2 _ w _ hw0 hws hprod2 hreach2 =>
        cases hreach2 with
        | step _ _ _ _ => omega
        | here hmem2 =>
          rcases List.mem_cons.mp hmem2 with rfl | hmem1
          · obtain ⟨x, hx, y, hy, hstep_w⟩ := hprod2
            rcases List.mem_cons.mp hx with hxv | hxs
            · subst hxv
              rcases List.mem_cons.mp hy with hyv | hys
              · subst hyv
                rcases hstep_w with hsum | hdiff | hmul
                · exact Or.inr (Or.inr ⟨a, ha, b, hb, _, hv0, hstep_v, Or.inl (by omega)⟩)
                · rw [absDiff_eq_of_ge (Nat.le_refl _)] at hdiff; omega
                · exact False.elim (not_sq_3358 _ hmul.symm)
              · exact Or.inr (Or.inr ⟨a, ha, b, hb, x, hv0, hstep_v, Or.inr ⟨y, hys, hstep_w⟩⟩)
            · rcases List.mem_cons.mp hy with hyv | hys
              · subst hyv
                exact Or.inr (Or.inr ⟨a, ha, b, hb, y, hv0, hstep_v, Or.inr ⟨x, hxs, isStepVal_symm hstep_w⟩⟩)
              · exact Or.inr (Or.inl ⟨x, hxs, y, hys, hstep_w⟩)
          · rcases List.mem_cons.mp hmem1 with rfl | hmem_s
            · exact Or.inr (Or.inl ⟨a, ha, b, hb, hstep_v⟩)
            · exact Or.inl hmem_s
  unfold checkLeaf3358 at hok
  cases hM57 : Nat.ble M 57 with
  | true =>
    rw [hM57] at hok
    have hMle : M ≤ 57 := Nat.ble_eq.mp hM57
    cases hdiv : hasSpecialDiv3358 s with
    | false =>
      rcases hcases with hmem | ⟨a, ha, b, hb, hstep⟩ | ⟨a, ha, b, hb, v, hv0, hstep_v, hv_case⟩
      · have := hM 3358 hmem; omega
      · have hv_le := isStepVal_le_57sq (Nat.le_trans (hM a ha) hMle) (Nat.le_trans (hM b hb) hMle) hstep
        omega
      · have ha57 : a ≤ 57 := Nat.le_trans (hM a ha) hMle
        have hb57 : b ≤ 57 := Nat.le_trans (hM b hb) hMle
        have hv_le : v ≤ 3249 := isStepVal_le_57sq ha57 hb57 hstep_v
        rcases hv_case with rfl | ⟨c, hc, hstep_c⟩
        · rcases hstep_v with hsum | hdiff | hmul
          · omega
          · by_cases hba : b ≤ a
            · rw [absDiff_eq_of_ge hba] at hdiff; omega
            · rw [absDiff_eq_of_lt (by omega)] at hdiff; omega
          · exact mul_eq_1679_bound ha57 hb57 hmul.symm
        · have hc57 : c ≤ 57 := Nat.le_trans (hM c hc) hMle
          rcases hstep_c with hsum | hdiff | hmul
          · omega
          · by_cases hcv : c ≤ v
            · rw [absDiff_eq_of_ge hcv] at hdiff; omega
            · rw [absDiff_eq_of_lt (by omega)] at hdiff; omega
          · rcases mul_eq_3358_cases hmul.symm with
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · omega
            · rcases hstep_v with hsum | hdiff | hmul'
              · omega
              · by_cases hba : b ≤ a
                · rw [absDiff_eq_of_ge hba] at hdiff; omega
                · rw [absDiff_eq_of_lt (by omega)] at hdiff; omega
              · exact mul_eq_1679_bound ha57 hb57 hmul'.symm
            · have := hasSpecialDiv3358_of_mem hc rfl; rw [hdiv] at this; cases this
            · have := hasSpecialDiv3358_of_mem hc rfl; rw [hdiv] at this; cases this
            · have := hasSpecialDiv3358_of_mem hc rfl; rw [hdiv] at this; cases this
            · have := hasSpecialDiv3358_of_mem hc rfl; rw [hdiv] at this; cases this
            · have := hasSpecialDiv3358_of_mem hc rfl; rw [hdiv] at this; cases this
            · have := hasSpecialDiv3358_of_mem hc rfl; rw [hdiv] at this; cases this
    | true =>
      rw [hdiv] at hok
      dsimp only at hok
      have hpfalse : pairsBad3358 s (Nat.sub 3358 M) M s = false := by
        cases hp : pairsBad3358 s (Nat.sub 3358 M) M s with
        | false => rfl
        | true => rw [hp] at hok; cases hok
      rcases hcases with hmem | ⟨a, ha, b, hb, hstep⟩ | ⟨a, ha, b, hb, v, hv0, hstep_v, hv_case⟩
      · have := hM 3358 hmem; omega
      · have hbad := pairsBad3358_false s hpfalse a b 3358 ha hb hstep
        exact (isBadV3358_false_contradicts hM (by omega) hbad).1 rfl
      · have hbad := pairsBad3358_false s hpfalse a b v ha hb hstep_v
        have hcon := isBadV3358_false_contradicts hM hv0 hbad
        rcases hv_case with rfl | ⟨c, hc, hstep_c⟩
        · exact hcon.2.1 rfl
        · exact hcon.2.2 c hc hstep_c
  | false =>
    rw [hM57] at hok
    have hMgt57 : 58 ≤ M := by
      have : ¬ (M ≤ 57) := fun h => by rw [Nat.ble_eq.mpr h] at hM57; exact Bool.noConfusion hM57
      omega
    cases hmem3358 : memNat 3358 s with
    | true => rw [hmem3358] at hok; cases hok
    | false =>
      rw [hmem3358] at hok
      have hnot3358 : 3358 ∉ s := (memNat_false_iff 3358 s).mp hmem3358
      dsimp only at hok
      cases hdiv : hasSpecialDiv3358 s with
      | true =>
        rw [hdiv] at hok
        dsimp only at hok
        have hpfalse : pairsBad3358 s (Nat.sub 3358 M) M s = false := by
          cases hp : pairsBad3358 s (Nat.sub 3358 M) M s with
          | false => rfl
          | true => rw [hp] at hok; cases hok
        rcases hcases with hmem | ⟨a, ha, b, hb, hstep⟩ | ⟨a, ha, b, hb, v, hv0, hstep_v, hv_case⟩
        · exact hnot3358 hmem
        · have hbad := pairsBad3358_false s hpfalse a b 3358 ha hb hstep
          exact (isBadV3358_false_contradicts hM (by omega) hbad).1 rfl
        · have hbad := pairsBad3358_false s hpfalse a b v ha hb hstep_v
          have hcon := isBadV3358_false_contradicts hM hv0 hbad
          rcases hv_case with rfl | ⟨c, hc, hstep_c⟩
          · exact hcon.2.1 rfl
          · exact hcon.2.2 c hc hstep_c
      | false =>
        rw [hdiv] at hok
        dsimp only at hok
        cases hM839 : Nat.ble M 839 with
        | false =>
          rw [hM839] at hok
          dsimp only at hok
          have hpfalse : pairsBad3358 s (Nat.sub 3358 M) M s = false := by
            cases hp : pairsBad3358 s (Nat.sub 3358 M) M s with
            | false => rfl
            | true => rw [hp] at hok; cases hok
          rcases hcases with hmem | ⟨a, ha, b, hb, hstep⟩ | ⟨a, ha, b, hb, v, hv0, hstep_v, hv_case⟩
          · exact hnot3358 hmem
          · have hbad := pairsBad3358_false s hpfalse a b 3358 ha hb hstep
            exact (isBadV3358_false_contradicts hM (by omega) hbad).1 rfl
          · have hbad := pairsBad3358_false s hpfalse a b v ha hb hstep_v
            have hcon := isBadV3358_false_contradicts hM hv0 hbad
            rcases hv_case with rfl | ⟨c, hc, hstep_c⟩
            · exact hcon.2.1 rfl
            · exact hcon.2.2 c hc hstep_c
        | true =>
          rw [hM839] at hok
          dsimp only at hok
          have hMle839 : M ≤ 839 := Nat.ble_eq.mp hM839
          have hpfalse : pairsBadFast3358 s (Nat.sub 3358 M) s = false := by
            cases hp : pairsBadFast3358 s (Nat.sub 3358 M) s with
            | false => rfl
            | true => rw [hp] at hok; cases hok
          have hlo1 : 1679 < Nat.sub 3358 M := by show 1679 < 3358 - M; omega
          have hlo2 : Nat.sub 3358 M ≤ 3358 := Nat.sub_le 3358 M
          have hfast := pairsBadFast3358_false hlo1 hlo2 s hpfalse
          have hmust_mul : ∀ a b v : Nat, a ∈ s → b ∈ s → IsStepVal a b v → 1679 ≤ v → v = a * b := by
            intro a b v ha hb hstep hv1679
            have haM : a ≤ 839 := Nat.le_trans (hM a ha) hMle839
            have hbM : b ≤ 839 := Nat.le_trans (hM b hb) hMle839
            rcases hstep with rfl | rfl | rfl
            · omega
            · by_cases hba : b ≤ a
              · rw [absDiff_eq_of_ge hba] at hv1679; omega
              · rw [absDiff_eq_of_lt (by omega)] at hv1679; omega
            · rfl
          rcases hcases with hmem | ⟨a, ha, b, hb, hstep⟩ | ⟨a, ha, b, hb, v, hv0, hstep_v, hv_case⟩
          · exact hnot3358 hmem
          · have heq := hmust_mul a b 3358 ha hb hstep (by omega)
            exact (hfast a b ha hb).2.1 heq.symm
          · rcases hv_case with rfl | ⟨c, hc, hstep_c⟩
            · have heq := hmust_mul a b 1679 ha hb hstep_v (by omega)
              exact (hfast a b ha hb).1 heq.symm
            · have hcM : c ≤ M := hM c hc
              rcases hstep_c with hsum | hdiff | hmul
              · have hv_ge : Nat.sub 3358 M ≤ v := by show 3358 - M ≤ v; omega
                have heq := hmust_mul a b v ha hb hstep_v (by omega)
                have habs : absDiff (a * b) 3358 = c := by
                  rw [← heq]
                  by_cases hveq : v = 3358
                  · exact False.elim ((hfast a b ha hb).2.1 (heq ▸ hveq))
                  · rw [absDiff_eq_of_lt (by omega)]; omega
                exact (hfast a b ha hb).2.2 (heq ▸ hv_ge) (habs ▸ hc)
              · by_cases hcv : c ≤ v
                · rw [absDiff_eq_of_ge hcv] at hdiff
                  have hv_ge : Nat.sub 3358 M ≤ v := by show 3358 - M ≤ v; omega
                  have heq := hmust_mul a b v ha hb hstep_v (by omega)
                  have habs : absDiff (a * b) 3358 = c := by
                    rw [← heq, absDiff_eq_of_ge (by omega)]; omega
                  exact (hfast a b ha hb).2.2 (heq ▸ hv_ge) (habs ▸ hc)
                · rw [absDiff_eq_of_lt (by omega)] at hdiff
                  omega
              · rcases mul_eq_3358_cases hmul.symm with
                  ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                  ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · have heq := hmust_mul a b 3358 ha hb hstep_v (by omega)
                  exact (hfast a b ha hb).2.1 heq.symm
                · have heq := hmust_mul a b 1679 ha hb hstep_v (by omega)
                  exact (hfast a b ha hb).1 heq.symm
                · have := hasSpecialDiv3358_of_mem hc rfl; rw [hdiv] at this; cases this
                · have := hasSpecialDiv3358_of_mem hc rfl; rw [hdiv] at this; cases this
                · have := hasSpecialDiv3358_of_mem hc rfl; rw [hdiv] at this; cases this
                · have := hasSpecialDiv3358_of_mem hc rfl; rw [hdiv] at this; cases this
                · have := hasSpecialDiv3358_of_mem hc rfl; rw [hdiv] at this; cases this
                · have := hasSpecialDiv3358_of_mem hc rfl; rw [hdiv] at this; cases this

private theorem checkStep4Pair_sound {M : Nat} {hDiv : Bool} {s : List Nat} {a : Nat} :
    ∀ bs : List Nat, checkStep4Pair M hDiv s a bs = true →
      ∀ b v : Nat, b ∈ bs → IsStepVal a b v → checkChildV3358 M hDiv s v = true := by
  intro bs
  induction bs with
  | nil => intro _ _ _ h; cases h
  | cons b' bs ih =>
    intro hok b v hb hstep
    unfold checkStep4Pair at hok
    cases h1 : checkChildV3358 M hDiv s (Nat.add a b') with
    | false => rw [h1] at hok; cases hok
    | true =>
      rw [h1] at hok
      cases h2 : checkChildV3358 M hDiv s (absDiff a b') with
      | false => rw [h2] at hok; cases hok
      | true =>
        rw [h2] at hok
        cases h3 : checkChildV3358 M hDiv s (Nat.mul a b') with
        | false => rw [h3] at hok; cases hok
        | true =>
          rw [h3] at hok
          rcases List.mem_cons.mp hb with rfl | hbs
          · rcases hstep with rfl | rfl | rfl
            · exact h1
            · exact h2
            · exact h3
          · exact ih hok b v hbs hstep

private theorem checkStep4Pairs_sound {M : Nat} {hDiv : Bool} {s : List Nat} :
    ∀ t : List Nat, checkStep4Pairs M hDiv s t = true →
      ∀ a b v : Nat, a ∈ t → b ∈ t → IsStepVal a b v → checkChildV3358 M hDiv s v = true := by
  intro t
  induction t with
  | nil => intro _ _ _ _ h; cases h
  | cons x rest ih =>
    intro hok a b v ha hb hstep
    unfold checkStep4Pairs at hok
    cases hp : checkStep4Pair M hDiv s x (x :: rest) with
    | false => rw [hp] at hok; cases hok
    | true =>
      rw [hp] at hok
      rcases List.mem_cons.mp ha with rfl | hare
      · exact checkStep4Pair_sound (a :: rest) hp b v hb hstep
      · rcases List.mem_cons.mp hb with rfl | hbre
        · exact checkStep4Pair_sound (b :: rest) hp a v (List.mem_cons_of_mem b hare) (isStepVal_symm hstep)
        · exact ih hok a b v hare hbre hstep

private theorem checkChildV3358_imp_leaf {M v : Nat} {s : List Nat}
    (hvs : v ∉ s) (hok : checkChildV3358 M (hasSpecialDiv3358 s) s v = true) :
    checkLeaf3358 (match Nat.ble M v with | true => v | false => M)
      (hasSpecialDiv3358 (v :: s)) (v :: s) = true := by
  rw [hasSpecialDiv3358_cons]
  unfold checkChildV3358 at hok
  dsimp only at hok
  have hm : memNat v s = false := (memNat_false_iff v s).mpr hvs
  cases hM' : Nat.ble (match Nat.ble M v with | true => v | false => M) 57 with
  | true =>
    rw [hM'] at hok
    cases hdiv' : (match hasSpecialDiv3358 s with | true => true | false => isSpecialDiv3358 v) with
    | false =>
      unfold checkLeaf3358
      rw [hM']
    | true =>
      rw [hdiv', hm] at hok
      exact hok
  | false =>
    rw [hM', hm] at hok
    exact hok

private theorem checkDepth1_3358_sound {M : Nat} {s : List Nat}
    (hM : ListMaxBound M s) (hok : checkDepth1_3358 M s = true) :
    ∀ r : Nat, r ≤ 3 → ¬ ReachStrict r s 3358 := by
  unfold checkDepth1_3358 at hok
  dsimp only at hok
  cases hleaf : checkLeaf3358 M (hasSpecialDiv3358 s) s with
  | false => rw [hleaf] at hok; cases hok
  | true =>
    rw [hleaf] at hok
    intro r hr hreach
    by_cases hr2 : r ≤ 2
    · exact checkLeaf3358_sound hM hleaf r hr2 hreach
    · have hr3 : r = 3 := by omega
      subst hr3
      cases hreach with
      | step hv0 hvs hprod hreach2 =>
        obtain ⟨a, ha, b, hb, hstep⟩ := hprod
        have hchild := checkStep4Pairs_sound s hok a b _ ha hb hstep
        have hleaf' := checkChildV3358_imp_leaf hvs hchild
        exact checkLeaf3358_sound (listMaxBound_cons hM) hleaf' 2 (Nat.le_refl 2) hreach2

private theorem checkSafeFast3358_sound :
    ∀ d M : Nat, ∀ s : List Nat,
      ListMaxBound M s →
      checkSafeFast3358 d M s = true →
      ∀ r : Nat, r ≤ d + 3 → ¬ ReachStrict r s 3358 := by
  intro d
  induction d with
  | zero =>
    intro M s hM hok r hr
    exact checkDepth1_3358_sound hM hok r hr
  | succ d ih =>
    intro M s hM hok r hr hreach
    unfold checkSafeFast3358 at hok
    cases hm : memNat 3358 s with
    | true => rw [hm] at hok; cases hok
    | false =>
      rw [hm] at hok
      cases hreach with
      | here hmem =>
        exact (memNat_false_iff 3358 s).mp hm hmem
      | @step k' _ v _ hv0 hvs hprod hreach' =>
        obtain ⟨a, ha, b, hb, hstep⟩ := hprod
        have hv_mem := nextVals_complete hv0 hvs ha hb hstep
        have hrec := allCheckNat_sound (nextVals s) hok v hv_mem
        exact ih _ (v :: s) (listMaxBound_cons hM) hrec k' (by omega) hreach'

private theorem checkSafeFast3358_ok : checkSafeFast3358 4 1 [1] = true := rfl

private theorem not_hasComputation_7_3358 : ¬ HasComputation 7 (3358 : Int) := by
  intro hcomp
  obtain ⟨r, hr, hreach⟩ := hasComputation_imp_reachStrict (T := 3358) hcomp (by omega)
  have hM1 : ListMaxBound 1 [1] := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hnil
    · exact Nat.le_refl 1
    · cases hnil
  exact checkSafeFast3358_sound 4 1 [1] hM1 checkSafeFast3358_ok r hr hreach

/-! ### Step 8: Exact Values `A173419 3358 = 8` and `A173419 3359 = 7` -/

private def isBadV3359 (s : List Nat) (loAdd M : Nat) (v : Nat) : Bool :=
  match Nat.ble loAdd v with
  | false => false
  | true =>
    match Nat.beq v 3359 with
    | true => true
    | false =>
      match memNat (absDiff v 3359) s with
      | true => true
      | false =>
        match Nat.ble 3360 M with
        | true => memNat (Nat.add v 3359) s
        | false => false

private def pairBad3359 (s : List Nat) (loAdd M : Nat) (a : Nat) : List Nat → Bool
  | [] => false
  | b :: bs =>
      match isBadV3359 s loAdd M (Nat.add a b) with
      | true => true
      | false =>
        match isBadV3359 s loAdd M (absDiff a b) with
        | true => true
        | false =>
          match isBadV3359 s loAdd M (Nat.mul a b) with
          | true => true
          | false => pairBad3359 s loAdd M a bs

private def pairsBad3359 (s : List Nat) (loAdd M : Nat) : List Nat → Bool
  | [] => false
  | a :: rest =>
      match pairBad3359 s loAdd M a (a :: rest) with
      | true => true
      | false => pairsBad3359 s loAdd M rest

private def checkLeaf3359 (M : Nat) (s : List Nat) : Bool :=
  match Nat.ble M 57 with
  | true => true
  | false =>
    match memNat 3359 s with
    | true => false
    | false =>
      let loAdd := Nat.sub 3359 M
      match pairsBad3359 s loAdd M s with
      | true => false
      | false => true

private def checkSafe3359 : Nat → Nat → List Nat → Bool
  | 0, M, s => checkLeaf3359 M s
  | d + 1, M, s =>
      match memNat 3359 s with
      | true => false
      | false =>
        allCheckNat (fun v =>
          let M' := match Nat.ble M v with | true => v | false => M
          checkSafe3359 d M' (v :: s)) (nextVals s)

private theorem pairBad3359_false {s : List Nat} {loAdd M a : Nat} :
    ∀ bs : List Nat, pairBad3359 s loAdd M a bs = false →
      ∀ b v : Nat, b ∈ bs → IsStepVal a b v → isBadV3359 s loAdd M v = false := by
  intro bs
  induction bs with
  | nil => intro _ _ _ h; cases h
  | cons b' bs ih =>
    intro hfalse b v hb hstep
    unfold pairBad3359 at hfalse
    cases h1 : isBadV3359 s loAdd M (Nat.add a b') with
    | true => rw [h1] at hfalse; cases hfalse
    | false =>
      rw [h1] at hfalse
      cases h2 : isBadV3359 s loAdd M (absDiff a b') with
      | true => rw [h2] at hfalse; cases hfalse
      | false =>
        rw [h2] at hfalse
        cases h3 : isBadV3359 s loAdd M (Nat.mul a b') with
        | true => rw [h3] at hfalse; cases hfalse
        | false =>
          rw [h3] at hfalse
          rcases List.mem_cons.mp hb with rfl | hbs
          · rcases hstep with rfl | rfl | rfl
            · exact h1
            · exact h2
            · exact h3
          · exact ih hfalse b v hbs hstep

private theorem pairsBad3359_false {s : List Nat} {loAdd M : Nat} :
    ∀ t : List Nat, pairsBad3359 s loAdd M t = false →
      ∀ a b v : Nat, a ∈ t → b ∈ t → IsStepVal a b v → isBadV3359 s loAdd M v = false := by
  intro t
  induction t with
  | nil => intro _ _ _ _ h; cases h
  | cons x rest ih =>
    intro hfalse a b v ha hb hstep
    unfold pairsBad3359 at hfalse
    cases hp : pairBad3359 s loAdd M x (x :: rest) with
    | true => rw [hp] at hfalse; cases hfalse
    | false =>
      rw [hp] at hfalse
      rcases List.mem_cons.mp ha with rfl | hare
      · exact pairBad3359_false (a :: rest) hp b v hb hstep
      · rcases List.mem_cons.mp hb with rfl | hbre
        · exact pairBad3359_false (b :: rest) hp a v (List.mem_cons_of_mem b hare) (isStepVal_symm hstep)
        · exact ih hfalse a b v hare hbre hstep

private theorem mul_eq_3359_cases {v c : Nat} (h : v * c = 3359) :
    (v = 1 ∧ c = 3359) ∨ (v = 3359 ∧ c = 1) := by
  have hdvd : v ∣ 3359 := ⟨c, h.symm⟩
  rcases isPrime_3359.2 v hdvd with rfl | rfl
  · exact Or.inl ⟨rfl, by omega⟩
  · exact Or.inr ⟨rfl, by omega⟩

private theorem checkLeaf3359_sound {M : Nat} {s : List Nat}
    (hM : ListMaxBound M s) (hok : checkLeaf3359 M s = true) :
    ∀ r : Nat, r ≤ 2 → ¬ ReachStrict r s 3359 := by
  intro r hr hreach
  have hcases :
      3359 ∈ s ∨
      (∃ a ∈ s, ∃ b ∈ s, IsStepVal a b 3359) ∨
      (∃ a ∈ s, ∃ b ∈ s, ∃ v : Nat, 0 < v ∧ IsStepVal a b v ∧ ∃ c ∈ s, IsStepVal v c 3359) := by
    cases hreach with
    | here hmem => exact Or.inl hmem
    | @step k1 _ v _ hv0 hvs hprod hreach1 =>
      obtain ⟨a, ha, b, hb, hstep_v⟩ := hprod
      cases hreach1 with
      | here hmem1 =>
        rcases List.mem_cons.mp hmem1 with rfl | hmem_s
        · exact Or.inr (Or.inl ⟨a, ha, b, hb, hstep_v⟩)
        · exact Or.inl hmem_s
      | @step k2 _ w _ hw0 hws hprod2 hreach2 =>
        cases hreach2 with
        | step _ _ _ _ => omega
        | here hmem2 =>
          rcases List.mem_cons.mp hmem2 with rfl | hmem1
          · obtain ⟨x, hx, y, hy, hstep_w⟩ := hprod2
            rcases List.mem_cons.mp hx with hxv | hxs
            · subst hxv
              rcases List.mem_cons.mp hy with hyv | hys
              · subst hyv
                rcases hstep_w with hsum | hdiff | hmul
                · omega
                · rw [absDiff_eq_of_ge (Nat.le_refl _)] at hdiff; omega
                · exact False.elim (not_sq_3359 _ hmul.symm)
              · exact Or.inr (Or.inr ⟨a, ha, b, hb, x, hv0, hstep_v, y, hys, hstep_w⟩)
            · rcases List.mem_cons.mp hy with hyv | hys
              · subst hyv
                exact Or.inr (Or.inr ⟨a, ha, b, hb, y, hv0, hstep_v, x, hxs, isStepVal_symm hstep_w⟩)
              · exact Or.inr (Or.inl ⟨x, hxs, y, hys, hstep_w⟩)
          · rcases List.mem_cons.mp hmem1 with rfl | hmem_s
            · exact Or.inr (Or.inl ⟨a, ha, b, hb, hstep_v⟩)
            · exact Or.inl hmem_s
  unfold checkLeaf3359 at hok
  cases hM57 : Nat.ble M 57 with
  | true =>
    have hMle : M ≤ 57 := Nat.ble_eq.mp hM57
    rcases hcases with hmem | ⟨a, ha, b, hb, hstep⟩ | ⟨a, ha, b, hb, v, hv0, hstep_v, c, hc, hstep_c⟩
    · have := hM 3359 hmem; omega
    · have hv_le := isStepVal_le_57sq (Nat.le_trans (hM a ha) hMle) (Nat.le_trans (hM b hb) hMle) hstep
      omega
    · have ha57 : a ≤ 57 := Nat.le_trans (hM a ha) hMle
      have hb57 : b ≤ 57 := Nat.le_trans (hM b hb) hMle
      have hc57 : c ≤ 57 := Nat.le_trans (hM c hc) hMle
      have hv_le : v ≤ 3249 := isStepVal_le_57sq ha57 hb57 hstep_v
      rcases hstep_c with hsum | hdiff | hmul
      · omega
      · by_cases hcv : c ≤ v
        · rw [absDiff_eq_of_ge hcv] at hdiff; omega
        · rw [absDiff_eq_of_lt (by omega)] at hdiff; omega
      · rcases mul_eq_3359_cases hmul.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  | false =>
    rw [hM57] at hok
    cases hm : memNat 3359 s with
    | true => rw [hm] at hok; cases hok
    | false =>
      rw [hm] at hok
      have hnot3359 : 3359 ∉ s := (memNat_false_iff 3359 s).mp hm
      dsimp only at hok
      have hpfalse : pairsBad3359 s (Nat.sub 3359 M) M s = false := by
        cases hp : pairsBad3359 s (Nat.sub 3359 M) M s with
        | false => rfl
        | true => rw [hp] at hok; cases hok
      have hbad_con : ∀ v : Nat, 0 < v → isBadV3359 s (Nat.sub 3359 M) M v = false →
          v ≠ 3359 ∧ ∀ c ∈ s, ¬ IsStepVal v c 3359 := by
        intro v hv0 hbad
        unfold isBadV3359 at hbad
        have hv3359 : v ≠ 3359 := by
          intro heq; subst heq
          have hb : Nat.ble (Nat.sub 3359 M) 3359 = true := Nat.ble_eq.mpr (Nat.sub_le 3359 M)
          rw [hb] at hbad; cases hbad
        refine ⟨hv3359, ?_⟩
        intro c hc hstep
        have hcM : c ≤ M := hM c hc
        rcases hstep with hsum | hdiff | hmul
        · have hb : Nat.ble (Nat.sub 3359 M) v = true := Nat.ble_eq.mpr (by show 3359 - M ≤ v; omega)
          have hneq : Nat.beq v 3359 = false := nat_beq_false hv3359
          have habs : absDiff v 3359 = c := by rw [absDiff_eq_of_lt (by omega)]; omega
          rw [hb, hneq, habs, (memNat_iff c s).mpr hc] at hbad
          cases hbad
        · by_cases hcv : c ≤ v
          · rw [absDiff_eq_of_ge hcv] at hdiff
            have hb : Nat.ble (Nat.sub 3359 M) v = true := Nat.ble_eq.mpr (by show 3359 - M ≤ v; omega)
            have hneq : Nat.beq v 3359 = false := nat_beq_false hv3359
            have habs : absDiff v 3359 = c := by rw [absDiff_eq_of_ge (by omega)]; omega
            rw [hb, hneq, habs, (memNat_iff c s).mpr hc] at hbad
            cases hbad
          · rw [absDiff_eq_of_lt (by omega)] at hdiff
            have hsub0 : Nat.sub 3359 M = 0 := by show 3359 - M = 0; omega
            have hb : Nat.ble (Nat.sub 3359 M) v = true := by rw [hsub0]; exact Nat.ble_eq.mpr (Nat.zero_le v)
            have hneq : Nat.beq v 3359 = false := nat_beq_false hv3359
            have hbM : Nat.ble 3360 M = true := Nat.ble_eq.mpr (by omega)
            have hceq : Nat.add v 3359 = c := by show v + 3359 = c; omega
            rw [hb, hneq] at hbad
            cases hma : memNat (absDiff v 3359) s with
            | true => rw [hma] at hbad; cases hbad
            | false =>
              rw [hma, hbM, hceq, (memNat_iff c s).mpr hc] at hbad
              cases hbad
        · rcases mul_eq_3359_cases hmul.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hnot3359 hc
          · exact hv3359 rfl
      rcases hcases with hmem | ⟨a, ha, b, hb, hstep⟩ | ⟨a, ha, b, hb, v, hv0, hstep_v, c, hc, hstep_c⟩
      · exact hnot3359 hmem
      · exact (hbad_con 3359 (by omega) (pairsBad3359_false s hpfalse a b 3359 ha hb hstep)).1 rfl
      · exact (hbad_con v hv0 (pairsBad3359_false s hpfalse a b v ha hb hstep_v)).2 c hc hstep_c

private theorem checkSafe3359_sound :
    ∀ d M : Nat, ∀ s : List Nat,
      ListMaxBound M s →
      checkSafe3359 d M s = true →
      ∀ r : Nat, r ≤ d + 2 → ¬ ReachStrict r s 3359 := by
  intro d
  induction d with
  | zero =>
    intro M s hM hok r hr
    exact checkLeaf3359_sound hM hok r hr
  | succ d ih =>
    intro M s hM hok r hr hreach
    unfold checkSafe3359 at hok
    cases hm : memNat 3359 s with
    | true => rw [hm] at hok; cases hok
    | false =>
      rw [hm] at hok
      cases hreach with
      | here hmem => exact (memNat_false_iff 3359 s).mp hm hmem
      | @step k' _ v _ hv0 hvs hprod hreach' =>
        obtain ⟨a, ha, b, hb, hstep⟩ := hprod
        have hv_mem := nextVals_complete hv0 hvs ha hb hstep
        have hrec := allCheckNat_sound (nextVals s) hok v hv_mem
        exact ih _ (v :: s) (listMaxBound_cons hM) hrec k' (by omega) hreach'

private theorem checkSafe3359_ok : checkSafe3359 4 1 [1] = true := rfl

private theorem not_hasComputation_6_3359 : ¬ HasComputation 6 (3359 : Int) := by
  intro hcomp
  obtain ⟨r, hr, hreach⟩ := hasComputation_imp_reachStrict (T := 3359) hcomp (by omega)
  have hM1 : ListMaxBound 1 [1] := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hnil
    · exact Nat.le_refl 1
    · cases hnil
  exact checkSafe3359_sound 4 1 [1] hM1 checkSafe3359_ok r hr hreach

private theorem a173419_3359 : A173419 3359 = 7 := by
  have hle : A173419 3359 ≤ 7 := a173419_le hasComputation_7_3359
  have hge : 7 ≤ A173419 3359 := by
    by_cases hlt : A173419 3359 ≤ 6
    · exact False.elim (not_hasComputation_6_3359
        (hasComputation_le (hasComputation_a173419 3359) hlt))
    · omega
  omega

private theorem a173419_3358 : A173419 3358 = 8 := by
  have hle : A173419 3358 ≤ 8 := a173419_le hasComputation_8_3358
  have hge : 8 ≤ A173419 3358 := by
    by_cases hlt : A173419 3358 ≤ 7
    · exact False.elim (not_hasComputation_7_3358
        (hasComputation_le (hasComputation_a173419 3358) hlt))
    · omega
  omega

/-! ## Main Theorem -/

/-- Disproof of Kamenetsky's 2019 prime monotonicity conjecture for OEIS A173419:
    it is false that `A173419 p ≥ A173419 (p - 1)` for every prime `p`. -/
public theorem disproof : ¬ ∀ p : Nat, IsPrime p → A173419 p ≥ A173419 (p - 1) := by
  intro h
  have h3359_le : A173419 3359 ≤ 7 := a173419_le hasComputation_7_3359
  have h3358_ge : 8 ≤ A173419 3358 := by
    by_cases hlt : A173419 3358 ≤ 7
    · exact False.elim (not_hasComputation_7_3358
        (hasComputation_le (hasComputation_a173419 3358) hlt))
    · omega
  have hmono := h 3359 isPrime_3359
  change A173419 3359 ≥ A173419 3358 at hmono
  omega
