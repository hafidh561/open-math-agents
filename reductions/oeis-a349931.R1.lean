import OMAStatements.S_oeis_a349931

-- Reduction oeis-a349931.R1 of A349931: Numbers that have an equal number of factorizations of even and odd length in both unordered and ordered manners.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Structure of the reduction. Writing oe(n) and oo(n) for the numbers of ordered factorizations
-- of n with even and odd length, the classical identity sum over ordered factorizations of n of
-- (-1)^(length) = mu(n) (Dirichlet series 1/(1 + (zeta(s) - 1)) = 1/zeta(s)) gives
--   oe(n) = oo(n)  <=>  mu(n) = 0  <=>  n is not squarefree.
-- That is H1. The set equality then reduces to the statement that inside the unordered-balanced
-- set there is no squarefree element with at least three prime factors, which is exactly the
-- (open) nonvanishing of the complementary Bell numbers away from the two-factor case, isolated
-- as H2. Every squarefree semiprime is squarefree, so the two set differences agree.

namespace OMA.R_oeis_a349931_R1

/-- The ordered parity balance is equivalent to squarefreeness: the alternating count of
ordered factorizations of n is the Moebius function of n. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n →
    (({l : List ℕ | (∀ x ∈ l, 2 ≤ x) ∧ l.prod = n ∧ Even l.length}.ncard
      = {l : List ℕ | (∀ x ∈ l, 2 ≤ x) ∧ l.prod = n ∧ Odd l.length}.ncard)
     ↔ ¬ Squarefree n)

/-- Wilf's conjecture in squarefree form: a squarefree n which is not a product of two distinct
primes has unbalanced even/odd unordered factorization counts. -/
def H2 : Prop :=
  ∀ n : ℕ, Squarefree n →
    ¬ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p * q) →
    ({s : Multiset ℕ | (∀ x ∈ s, 2 ≤ x) ∧ s.prod = n ∧ Even (Multiset.card s)}.ncard
     ≠ {s : Multiset ℕ | (∀ x ∈ s, 2 ≤ x) ∧ s.prod = n ∧ Odd (Multiset.card s)}.ncard)

private lemma prime_mul_squarefree {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Squarefree (p * q) := by
  have hcop : p.Coprime q := by
    rw [hp.coprime_iff_not_dvd]
    intro hd
    exact hpq ((hq.dvd_iff_eq hp.ne_one).mp hd).symm
  rw [Nat.squarefree_mul hcop]
  exact ⟨hp.squarefree, hq.squarefree⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a349931.main := by
  intro h1 h2
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_diff]
  constructor
  · rintro ⟨hn, hu, ho⟩
    refine ⟨⟨hn, hu⟩, ?_⟩
    rintro ⟨p, q, hp, hq, hpq, rfl⟩
    have hs : Squarefree (p * q) := prime_mul_squarefree hp hq hpq
    exact ((h1 (p * q) (Nat.mul_pos hp.pos hq.pos)).mp ho) hs
  · rintro ⟨⟨hn, hu⟩, hnsemi⟩
    have hnsq : ¬ Squarefree n := fun hsq => h2 n hsq hnsemi hu
    exact ⟨hn, hu, (h1 n hn).mpr hnsq⟩

end OMA.R_oeis_a349931_R1
