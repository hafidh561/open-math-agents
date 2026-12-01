import OMAReductions.R_Erdos889_erdos_889_variants_general_R3

-- Reduction Erdos889.erdos_889.variants.general.R3.H2.R1 of step Erdos889.erdos_889.variants.general.R3.H2
-- Credit: @hafidh561
--
-- The target `H2` asks, for every `l` and `M`, that eventually some `k ≥ l` has `M ≤ v n k`.
-- A prime factor `p` of `n + k` is counted by `v n k` exactly when `k < p`.  Hence
-- `M ≤ v n k` is a statement about the number of prime factors of `n + k` that exceed `k`.
--
-- The cases `M = 0` and `M = 1` are elementary: a prime `p ≥ n + l + 1` gives the witness
-- `k = p - n`, because then `n + k = p` and `p` is its only prime factor, above `k`.  These two
-- cases are proved here, so the remaining hypotheses start at `M = 2`.
--
-- * `H1` is the case `M = 2`: eventually some `n + k` has two prime factors above `k`.
-- * `H2` is the case `M ≥ 3`: eventually some `n + k` has `M` prime factors above `k`.
--
-- Both are strictly smaller than the target (they are its `M = 2` and `M ≥ 3` halves, with the
-- elementary `M ≤ 1` part removed); they need genuinely different number-theoretic input, since
-- `M = 2` concerns semiprimes `n + k` and `M ≥ 3` concerns almost primes with three or more
-- factors near `n`.

namespace OMA.R_Erdos889_erdos_889_variants_general_R3_H2_R1

open Filter

/-- A prime factor `p` of `n + k` is counted by `v n k` exactly when `k < p`. -/
lemma v_eq_card (n k : ℕ) :
    Erdos889.v n k = ((n + k).primeFactors.filter (fun p => k < p)).card := by
  unfold Erdos889.v
  congr 1
  apply Finset.filter_congr
  intro p hp
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  constructor
  · intro h
    by_contra hle
    rw [not_lt] at hle
    have hi : k - p ∈ Finset.range k := by
      rw [Finset.mem_range]; have := hpr.pos; omega
    apply h (k - p) hi
    have he : n + (k - p) = n + k - p := by omega
    rw [he]
    exact Nat.dvd_sub hpd (dvd_refl p)
  · intro hlt i hi hdi
    rw [Finset.mem_range] at hi
    have hsub : p ∣ (n + k) - (n + i) := Nat.dvd_sub hpd hdi
    have he : (n + k) - (n + i) = k - i := by omega
    rw [he] at hsub
    have := Nat.le_of_dvd (by omega) hsub
    omega

/-- For `M = 1` a prime `p ≥ n + l + 1` gives the witness `k = p - n`. -/
lemma one_le_eventually (l : ℕ) :
    ∀ᶠ n in Filter.atTop, ∃ k ≥ l, 1 ≤ Erdos889.v n k := by
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (n + l + 1)
  refine ⟨p - n, by omega, ?_⟩
  rw [v_eq_card]
  have hnp : n + (p - n) = p := by omega
  rw [hnp]
  have hmem : p ∈ p.primeFactors.filter (fun q => p - n < q) := by
    rw [Finset.mem_filter, Nat.mem_primeFactors]
    exact ⟨⟨hp, dvd_rfl, hp.ne_zero⟩, by omega⟩
  have := Finset.card_pos.mpr ⟨p, hmem⟩
  omega

/-- The case `M = 2`: eventually some `n + k` has two prime factors above `k`. -/
def H1 : Prop :=
  ∀ l : ℕ, ∀ᶠ n in Filter.atTop, ∃ k ≥ l, 2 ≤ Erdos889.v n k

/-- The case `M ≥ 3`: eventually some `n + k` has `M` prime factors above `k`. -/
def H2 : Prop :=
  ∀ l M : ℕ, 3 ≤ M → ∀ᶠ n in Filter.atTop, ∃ k ≥ l, M ≤ Erdos889.v n k

theorem main : H1 → H2 → OMA.R_Erdos889_erdos_889_variants_general_R3.H2 := by
  intro h1 h2 l M
  rcases M with _ | _ | _ | m
  · filter_upwards with n
    exact ⟨l, le_rfl, Nat.zero_le _⟩
  · exact one_le_eventually l
  · exact h1 l
  · exact h2 l (m + 3) (by omega)

end OMA.R_Erdos889_erdos_889_variants_general_R3_H2_R1
