import OMAStatements.S_oeis_a401383

-- Reduction oeis-a401383.R1 of A401383: a(n) is one less than the number of iterations of map n -> (n^2 + n + 1)/3 needed until a number that is not a prime is encountere
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Exact prime chains: five checked lengths and the open tail

`advance n` is `some ((n^2 + n + 1) / 3)` exactly when `3 ∣ n^2 + n + 1` and the quotient is
prime, and `none` otherwise; `orbitStep` is `Option.bind advance`. The target says that every
length `k` occurs: some seed survives `k` steps and then dies.

One explicit chain settles five lengths at once. Starting from `4`:

  `4 → 7 → 19 → 127 → 5419`

and `(5419^2 + 5419 + 1) / 3 = 9790327 = 31 * 313 * 1009` is composite, so `5419` dies. The
successors `7, 19, 127, 5419` give the lengths `0, 1, 2, 3, 4`: dropping the first element of a
chain of length `k + 1` leaves a chain of length `k`. All five cases are proved in this file from
the explicit witnesses, so no finite range is left as a hypothesis.

What remains is the tail `k ≥ 5`, where the difficulty is uniform. A step is possible only from
`n ≡ 1 (mod 3)`, and then every later value is `1 + 3 * t(t + 1)` for the previous `t`; so the
question is whether the polynomials `1 + 3 g^[j](t)`, `g(t) = t(t + 1)`, all take prime values at
one common `t`. Existence of such `t` for every `k` is a Schinzel-type statement (distinct
irreducible factors, no fixed prime divisor; see the note of @NOELOO6 on the OEIS page) that
Mathlib does not have, and no unconditional construction of arbitrarily long chains is known.
Even the single length `5` needs the seed `41041447`, whose fifth iterate has about 400 digits, and
length `6` needs `1547953183`. The tail is split here by the parity of `k` only so that each half
is an independent step of the reduction; neither half is easier than the other, and the hard
content of both is exactly the prime-production problem above.

* `H1`: lengths `k ≥ 5` with `k` even occur.
* `H2`: lengths `k ≥ 5` with `k` odd occur.
-/

namespace OMA.R_oeis_a401383_R1

open OMA.S_oeis_a401383

/-- Every even length `k ≥ 5` occurs: some orbit survives `k` steps and then dies. This is half of
the open Schinzel-type tail; it is not known unconditionally. -/
def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → Even k →
    ∃ n m : ℕ, orbitStep^[k] (some n) = some m ∧ advance m = none

/-- Every odd length `k ≥ 5` occurs: some orbit survives `k` steps and then dies. This is the other
half of the open Schinzel-type tail; it is not known unconditionally. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → Odd k →
    ∃ n m : ℕ, orbitStep^[k] (some n) = some m ∧ advance m = none

lemma orbitStep_some (n : ℕ) : orbitStep (some n) = advance n := rfl

lemma adv0 : advance 0 = none := by
  unfold advance
  have h : ¬ (3 ∣ 0 ^ 2 + 0 + 1 ∧ Nat.Prime ((0 ^ 2 + 0 + 1) / 3)) := by norm_num
  rw [if_neg h]

lemma adv4 : advance 4 = some 7 := by
  unfold advance
  have h : 3 ∣ 4 ^ 2 + 4 + 1 ∧ Nat.Prime ((4 ^ 2 + 4 + 1) / 3) := by norm_num
  rw [if_pos h]
  norm_num

lemma adv7 : advance 7 = some 19 := by
  unfold advance
  have h : 3 ∣ 7 ^ 2 + 7 + 1 ∧ Nat.Prime ((7 ^ 2 + 7 + 1) / 3) := by norm_num
  rw [if_pos h]
  norm_num

lemma adv19 : advance 19 = some 127 := by
  unfold advance
  have h : 3 ∣ 19 ^ 2 + 19 + 1 ∧ Nat.Prime ((19 ^ 2 + 19 + 1) / 3) := by norm_num
  rw [if_pos h]
  norm_num

lemma adv127 : advance 127 = some 5419 := by
  unfold advance
  have h : 3 ∣ 127 ^ 2 + 127 + 1 ∧ Nat.Prime ((127 ^ 2 + 127 + 1) / 3) := by norm_num
  rw [if_pos h]
  norm_num

lemma adv5419 : advance 5419 = none := by
  unfold advance
  have h : ¬ (3 ∣ 5419 ^ 2 + 5419 + 1 ∧ Nat.Prime ((5419 ^ 2 + 5419 + 1) / 3)) := by
    norm_num
  rw [if_neg h]

lemma o1 : orbitStep^[1] (some 127) = some 5419 := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_zero_apply,
    orbitStep_some 127, adv127]

lemma o2 : orbitStep^[2] (some 19) = some 5419 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply',
    show (1 : ℕ) = 0 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_zero_apply,
    orbitStep_some 19, adv19, orbitStep_some 127, adv127]

lemma o3 : orbitStep^[3] (some 7) = some 5419 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply',
    show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply',
    show (1 : ℕ) = 0 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_zero_apply,
    orbitStep_some 7, adv7, orbitStep_some 19, adv19, orbitStep_some 127, adv127]

lemma o4 : orbitStep^[4] (some 4) = some 5419 := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, Function.iterate_succ_apply',
    show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply',
    show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply',
    show (1 : ℕ) = 0 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_zero_apply,
    orbitStep_some 4, adv4, orbitStep_some 7, adv7, orbitStep_some 19, adv19,
    orbitStep_some 127, adv127]

lemma o0 : orbitStep^[0] (some 0) = some 0 := by
  rw [Function.iterate_zero_apply]

/-- The five lengths `0, 1, 2, 3, 4` are settled by the single chain `4 → 7 → 19 → 127 → 5419`,
whose last value dies because `(5419^2 + 5419 + 1) / 3 = 9790327 = 31 * 313 * 1009`. -/
lemma base (k : ℕ) (hk : k ≤ 4) :
    ∃ n m : ℕ, orbitStep^[k] (some n) = some m ∧ advance m = none := by
  interval_cases k
  · exact ⟨0, 0, o0, adv0⟩
  · exact ⟨127, 5419, o1, adv5419⟩
  · exact ⟨19, 5419, o2, adv5419⟩
  · exact ⟨7, 5419, o3, adv5419⟩
  · exact ⟨4, 5419, o4, adv5419⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a401383.main := by
  intro h1 h2 k
  by_cases hk : k ≤ 4
  · exact base k hk
  · have h5 : 5 ≤ k := by omega
    rcases Nat.even_or_odd k with he | ho
    · exact h1 k h5 he
    · exact h2 k h5 ho

end OMA.R_oeis_a401383_R1
