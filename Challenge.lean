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

private theorem hasComputation_nat (n : Nat) : ∃ m : Nat, HasComputation m (n : Int) := by
  cases n with
  | zero =>
    refine ⟨1, fun k => if k = 0 then 1 else 0, rfl, rfl, ?_⟩
    intro k hk1 hk2
    have hk : k = 1 := by omega
    subst hk
    exact ⟨0, 0, by omega, by omega, Or.inr (Or.inl rfl)⟩
  | succ m =>
    refine ⟨m, fun k => (k + 1 : Int), rfl, rfl, ?_⟩
    intro k hk1 _
    refine ⟨k - 1, 0, by omega, by omega, Or.inl ?_⟩
    dsimp
    omega

private theorem exists_min_nat_le {P : Nat → Prop} :
    ∀ d m : Nat, m ≤ d → P m → ∃ r : Nat, P r ∧ ∀ k : Nat, P k → r ≤ k := by
  intro d
  induction d with
  | zero =>
    intro m hm hpm
    have hm0 : m = 0 := by omega
    subst hm0
    exact ⟨0, hpm, fun _ _ => Nat.zero_le _⟩
  | succ d ih =>
    intro m hm hpm
    by_cases hex : ∃ j : Nat, j ≤ d ∧ P j
    · obtain ⟨j, hj, hpj⟩ := hex
      exact ih j hj hpj
    · refine ⟨m, hpm, ?_⟩
      intro k hpk
      by_cases hkd : k ≤ d
      · exact False.elim (hex ⟨k, hkd, hpk⟩)
      · omega

/-- Every natural number `n` has a well-defined minimum straight-line program length. -/
public theorem exists_isA173419 (n : Nat) : ∃ m : Nat, IsA173419 n m := by
  obtain ⟨m, hm⟩ := hasComputation_nat n
  exact exists_min_nat_le m m (Nat.le_refl m) hm

/-- OEIS A173419: the minimum number of addition, subtraction, or multiplication steps
    required to compute `n` starting from `1`. -/
@[expose] public noncomputable def A173419 (n : Nat) : Nat :=
  Classical.choose (exists_isA173419 n)

/-- Disproof of Kamenetsky's 2019 prime monotonicity conjecture for OEIS A173419:
    it is false that `A173419 p ≥ A173419 (p - 1)` for every prime `p`. -/
public theorem disproof : ¬ ∀ p : Nat, IsPrime p → A173419 p ≥ A173419 (p - 1) := by
  sorry
