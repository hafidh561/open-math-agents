import OMAStatements.S_oeis_a281022

-- Reduction oeis-a281022.R1 of A281022: Single (or isolated or non-twin) primes that are also safe primes.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A281022: isolated safe primes, split at the twin-safe residual

The target set is `S = {p | p prime, p-2 not prime, p+2 not prime, (p-1)/2 prime}`.

Two facts drive the split.

* If `p` is a safe prime with `5 < p`, then `q = (p-1)/2` is a prime different from `3`, hence
  `q ≡ 1 or 2 (mod 3)`; `q ≡ 1` would make `p = 2q+1` divisible by 3, so `q ≡ 2 (mod 3)`,
  `p = 2q+1 ≡ 2 (mod 3)`, and `p - 2 > 3` is divisible by 3. So `p - 2` is *automatically*
  composite for safe primes `p > 7`; only `p = 7` is an exception, and `p = 5` is not isolated
  because `5 + 2 = 7` is prime.

* Therefore `S = {safe primes} \ ({safe primes p with p+2 prime} ∪ {7})`.

The two remaining pieces are hypotheses:

* `H1`: there are infinitely many safe primes (equivalently infinitely many Sophie Germain
  primes). This is the classical open conjecture.
* `H2`: only finitely many safe primes `p` have `p + 2` prime (the "twin safe primes"; the
  prime constellation `p, p+2, (p-1)/2`). This is the Hardy--Littlewood-type residual that the
  target does not need.

`main` removes the finite set from the infinite one and proves every remaining element of the
target. All arithmetic is proved here; nothing finite is left as a hypothesis.
-/

namespace OMA.R_oeis_a281022_R1

/-- There are infinitely many safe primes, i.e. primes `p` with `(p - 1) / 2` prime. -/
def H1 : Prop := ({p : ℕ | Nat.Prime p ∧ Nat.Prime ((p - 1) / 2)}).Infinite

/-- Only finitely many safe primes `p` are lower twins: `p + 2` prime as well. -/
def H2 : Prop :=
  ({p : ℕ | Nat.Prime p ∧ Nat.Prime ((p - 1) / 2) ∧ Nat.Prime (p + 2)}).Finite

/-- For a safe prime `p > 7`, `p - 2` is composite: `(p-1)/2 ≡ 2 (mod 3)`, hence `3 | p - 2`
and `p - 2 > 3`. The cases `p = 2, 3` fail primality of `(p-1)/2`, `p = 5` fails `p+2` prime
(`7`), and `p = 7` is the one honest exception (`5` is prime). -/
lemma not_prime_sub_two {p : ℕ} (hp : p.Prime) (hq : ((p - 1) / 2).Prime)
    (h2 : ¬ (p + 2).Prime) (hp7 : p ≠ 7) : ¬ (p - 2).Prime := by
  intro hsub
  have hpge : 11 ≤ p := by
    by_contra h
    push_neg at h
    have hp2 : 2 ≤ p := hp.two_le
    interval_cases p
    · exact absurd hq Nat.not_prime_zero
    · exact absurd hq Nat.not_prime_one
    · exact absurd hq Nat.not_prime_one
    · exact absurd (by norm_num : Nat.Prime 7) h2
    · norm_num at hp
    · exact hp7 rfl
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
  have hqeq : 2 * ((p - 1) / 2) + 1 = p := by
    have hod : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
    omega
  have hq3 : ((p - 1) / 2) ≠ 3 := by
    intro h
    omega
  have hqmod : ((p - 1) / 2) % 3 = 1 ∨ ((p - 1) / 2) % 3 = 2 := by
    have hlt : ((p - 1) / 2) % 3 < 3 := Nat.mod_lt _ (by norm_num)
    have hne : ((p - 1) / 2) % 3 ≠ 0 := by
      intro h
      have hdvd : 3 ∣ (p - 1) / 2 := Nat.dvd_iff_mod_eq_zero.mpr h
      have hpeq : (p - 1) / 2 = 3 :=
        (Nat.Prime.dvd_iff_eq hq (by norm_num : (3:ℕ) ≠ 1)).mp hdvd
      omega
    omega
  rcases hqmod with h | h
  · have hpmod : p % 3 = 0 := by omega
    have hdvd : 3 ∣ p := Nat.dvd_iff_mod_eq_zero.mpr hpmod
    have hpeq : p = 3 := (Nat.Prime.dvd_iff_eq hp (by norm_num : (3:ℕ) ≠ 1)).mp hdvd
    omega
  · have hpm2 : (p - 2) % 3 = 0 := by omega
    have hdvd : 3 ∣ p - 2 := Nat.dvd_iff_mod_eq_zero.mpr hpm2
    have hpeq : p - 2 = 3 := (Nat.Prime.dvd_iff_eq hsub (by norm_num : (3:ℕ) ≠ 1)).mp hdvd
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a281022.main := by
  intro h1 h2
  have h1' : ({p : ℕ | Nat.Prime p ∧ Nat.Prime ((p - 1) / 2)}).Infinite := h1
  have h2' : ({p : ℕ | Nat.Prime p ∧ Nat.Prime ((p - 1) / 2) ∧ Nat.Prime (p + 2)}).Finite := h2
  have hfin : (({p : ℕ | Nat.Prime p ∧ Nat.Prime ((p - 1) / 2) ∧ Nat.Prime (p + 2)}) ∪
      {7} : Set ℕ).Finite := h2'.union (Set.finite_singleton 7)
  have hInf := h1'.sdiff hfin
  refine Set.Infinite.mono ?_ hInf
  intro p hp
  simp only [Set.mem_diff, Set.mem_union, Set.mem_singleton_iff, Set.mem_setOf_eq] at hp ⊢
  obtain ⟨⟨hpp, hpq⟩, hnotin⟩ := hp
  have hp7 : p ≠ 7 := fun h => hnotin (Or.inr h)
  have h2np : ¬ Nat.Prime (p + 2) := fun h => hnotin (Or.inl ⟨hpp, hpq, h⟩)
  exact ⟨hpp, not_prime_sub_two hpp hpq h2np hp7, h2np, hpq⟩

end OMA.R_oeis_a281022_R1
