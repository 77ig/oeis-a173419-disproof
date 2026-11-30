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

This file formalizes `A173419` and states the disproof of Kamenetsky's conjecture.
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

/-- Disproof of Kamenetsky's 2019 prime monotonicity conjecture for OEIS A173419:
    it is false that `A173419 p ≥ A173419 (p - 1)` for every prime `p`. -/
public theorem disproof : ¬ ∀ p : Nat, IsPrime p → A173419 p ≥ A173419 (p - 1) := by
  sorry
