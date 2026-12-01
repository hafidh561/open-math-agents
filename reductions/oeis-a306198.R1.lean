import OMAStatements.S_oeis_a306198
import Mathlib

/-!
# Reduction oeis-a306198.R1

`A306198`'s conjecture splits by `kronecker c m`.  Under the hypotheses `kronecker c m`
is `±1`, so the target's `else` branch is `kronecker c m = 1`.

Proved here with no extra hypothesis: if `c % 4 ≠ 1` and `kronecker c m ≠ -1` then the
density is `0`.  Indeed `4 * c ∣ n`, so for an odd prime `p ≡ m (mod n)` Jacobi-symbol
periodicity gives `J(c | p) = kronecker c m`.  That value is `0`, `1` or `-1`; `-1` is
excluded.  `0` would force `p ∣ c ∣ n` and then `p ∣ m`, against `Nat.Coprime m n`.
`1` makes `c`, hence `a = b^2 c`, a square modulo `p`, while a primitive root modulo an
odd prime is never a square.  Hence no odd prime is counted, `primeCount ≤ 1`, and the
ratio tends to `0`.

What remains is `H1` (the `kronecker = -1` Artin-type positive density, open
unconditionally; Hooley/Moree under GRH) and `H2` (the `c % 4 = 1` zero branch).
-/

namespace OMA.R_oeis_a306198_R1

open OMA.S_oeis_a306198 Filter
open scoped Topology

/-- The positive-density branch: `kronecker c m = -1`. -/
def H1 : Prop :=
  ∀ (c : ℤ) (b n m : ℕ), Squarefree c → c ≠ 1 → 0 < b → 0 < n → 0 < m →
    (if c % 4 = 1 then c else 4 * c) ∣ (n : ℤ) → Nat.Coprime m n →
    let a : ℤ := (b : ℤ)^2 * c
    a ≠ -1 → (∀ k : ℕ, 2 ≤ k → ∀ x : ℤ, x ^ k ≠ a) →
    kronecker c m = -1 →
    Tendsto (fun N : ℕ => (primeCount a n m N : ℝ) / (N.primeCounting : ℝ))
      atTop (𝓝 (artinConstant * (2 * residueWeight n m : ℝ) / modulusWeight n))

/-- The remaining zero branch: `c % 4 = 1` and `kronecker c m ≠ -1`. -/
def H2 : Prop :=
  ∀ (c : ℤ) (b n m : ℕ), Squarefree c → c ≠ 1 → 0 < b → 0 < n → 0 < m →
    c % 4 = 1 →
    (if c % 4 = 1 then c else 4 * c) ∣ (n : ℤ) → Nat.Coprime m n →
    let a : ℤ := (b : ℤ)^2 * c
    a ≠ -1 → (∀ k : ℕ, 2 ≤ k → ∀ x : ℤ, x ^ k ≠ a) →
    kronecker c m ≠ -1 →
    Tendsto (fun N : ℕ => (primeCount a n m N : ℝ) / (N.primeCounting : ℝ)) atTop (𝓝 0)

/-- A primitive root modulo an odd prime is not a square. -/
lemma not_isSquare_of_order {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {a : ZMod p}
    (h : orderOf a = p - 1) : ¬ IsSquare a := by
  rintro ⟨y, rfl⟩
  rcases eq_or_ne y 0 with hy | hy
  · subst hy
    rw [zero_mul, orderOf_zero] at h
    have := (Fact.out : p.Prime).two_le
    omega
  · rw [← sq] at h
    have hpow : (y ^ 2) ^ ((p - 1) / 2) = 1 := by
      have he : 2 * ((p - 1) / 2) = p - 1 := by
        have h2 : Even (p - 1) := (Fact.out : p.Prime).even_sub_one hp2
        exact Nat.mul_div_cancel' h2.two_dvd
      rw [← pow_mul, he, ZMod.pow_card_sub_one_eq_one hy]
    have hdvd : orderOf (y ^ 2) ∣ (p - 1) / 2 :=
      (orderOf_dvd_iff_pow_eq_one).mpr hpow
    rw [h] at hdvd
    have hpos : 0 < (p - 1) / 2 := by
      have := (Fact.out : p.Prime).two_le
      omega
    have hle : p - 1 ≤ (p - 1) / 2 := Nat.le_of_dvd hpos hdvd
    omega

/-- No odd prime is counted when `c % 4 ≠ 1` and `kronecker c m ≠ -1`. -/
lemma not_odd_counted {c : ℤ} {b n m p : ℕ}
    (hn : 0 < n) (hDn : 4 * c.natAbs ∣ n) (hcop : Nat.Coprime m n)
    (hk : kronecker c m ≠ -1) (hpP : p.Prime) (hpne : p ≠ 2)
    (hpn : p % n = m % n)
    (hord : orderOf ((((b : ℤ)^2 * c : ℤ) : ZMod p)) = p - 1) : False := by
  haveI : Fact p.Prime := ⟨hpP⟩
  have hpodd : Odd p := (hpP.eq_two_or_odd').resolve_left hpne
  have hp2mod : p % 2 = 1 := Nat.odd_iff.mp hpodd
  have hn2 : 2 ∣ n := by
    have h4 : 2 ∣ 4 * c.natAbs := ⟨2 * c.natAbs, by ring⟩
    exact h4.trans hDn
  have hm2 : m % 2 = 1 := by
    have h := congrArg (fun x => x % 2) hpn
    rw [Nat.mod_mod_of_dvd p hn2, Nat.mod_mod_of_dvd m hn2, hp2mod] at h
    exact h.symm
  have hmfac : m.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by
    intro h2d
    have := Nat.mod_eq_zero_of_dvd h2d
    omega)
  have hpfac : p.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by
    intro h2d
    have := Nat.mod_eq_zero_of_dvd h2d
    omega)
  have hkp : kronecker c p = jacobiSym c p := by simp [kronecker, hpfac]
  have hkm : kronecker c m = jacobiSym c m := by simp [kronecker, hmfac]
  have hDmod : p % (4 * c.natAbs) = m % (4 * c.natAbs) := by
    rw [← Nat.mod_mod_of_dvd p hDn, ← Nat.mod_mod_of_dvd m hDn, hpn]
  have hjeq : jacobiSym c p = jacobiSym c m := by
    rw [jacobiSym.mod_right c hpodd, jacobiSym.mod_right c (Nat.odd_iff.mpr hm2), hDmod]
  have hkm' : kronecker c m = jacobiSym c p := by rw [hkm, ← hjeq]
  rcases jacobiSym.trichotomy c p with h0 | h1 | hm1
  · have hgne : c.natAbs.gcd p ≠ 1 := by
      have h := (jacobiSym.eq_zero_iff_not_coprime (a := c) (b := p)).mp h0
      rwa [Int.gcd_eq_natAbs, Int.natAbs_natCast] at h
    have hg : c.natAbs.gcd p = p := by
      rcases (Nat.dvd_prime hpP).mp (Nat.gcd_dvd_right c.natAbs p) with h | h
      · exact absurd h hgne
      · exact h
    have hpc_nat : p ∣ c.natAbs := hg ▸ Nat.gcd_dvd_left c.natAbs p
    have hcn : c.natAbs ∣ n := (dvd_mul_left c.natAbs 4).trans (by simpa [mul_comm] using hDn)
    have hpn' : p ∣ n := hpc_nat.trans hcn
    have hpp : p ∣ p % n := by
      rcases lt_or_eq_of_le (Nat.le_of_dvd hn hpn') with hlt | heq
      · rw [Nat.mod_eq_of_lt hlt]
      · subst heq
        simp
    have hpmod : p ∣ m % n := by rw [← hpn]; exact hpp
    have hpm : p ∣ m := by
      rw [← Nat.div_add_mod m n]
      exact Nat.dvd_add (dvd_mul_of_dvd_left hpn' (m / n)) hpmod
    have hgd : p ∣ m.gcd n := Nat.dvd_gcd hpm hpn'
    rw [hcop.gcd_eq_one] at hgd
    exact hpP.not_dvd_one hgd
  · have hsqc : IsSquare ((c : ℤ) : ZMod p) := ZMod.isSquare_of_jacobiSym_eq_one h1
    have hsq : IsSquare ((((b : ℤ)^2 * c : ℤ) : ZMod p)) := by
      obtain ⟨y, hy⟩ := hsqc
      refine ⟨(b : ZMod p) * y, ?_⟩
      push_cast
      rw [hy]
      ring
    exact not_isSquare_of_order hpne hord hsq
  · rw [hm1] at hkm'
    exact hk hkm'

/-- The case `c % 4 ≠ 1`, `kronecker c m ≠ -1` has density zero. -/
theorem zero_case (c : ℤ) (b n m : ℕ)
    (_hb : 0 < b) (hn : 0 < n) (_hm : 0 < m)
    (hdiv : (if c % 4 = 1 then c else 4 * c) ∣ (n : ℤ))
    (hcop : Nat.Coprime m n) (h4 : c % 4 ≠ 1) (hk : kronecker c m ≠ -1) :
    Tendsto (fun N : ℕ => (primeCount ((b : ℤ)^2 * c) n m N : ℝ) / (N.primeCounting : ℝ))
      atTop (𝓝 0) := by
  rw [if_neg h4] at hdiv
  have hDn : 4 * c.natAbs ∣ n := by
    have h := (Int.natAbs_dvd_natAbs).mpr hdiv
    simpa [Int.natAbs_mul, Int.natAbs_natCast] using h
  have hbound : ∀ N, primeCount ((b : ℤ)^2 * c) n m N ≤ 1 := by
    intro N
    unfold primeCount
    apply (Finset.card_le_one).mpr
    intro p hp q hq
    have hp2 : p = 2 := by
      by_contra hpne
      obtain ⟨-, hpP, hpn, hord⟩ := Finset.mem_filter.mp hp
      exact not_odd_counted hn hDn hcop hk hpP hpne hpn hord
    have hq2 : q = 2 := by
      by_contra hqne
      obtain ⟨-, hqP, hqn, hqord⟩ := Finset.mem_filter.mp hq
      exact not_odd_counted hn hDn hcop hk hqP hqne hqn hqord
    rw [hp2, hq2]
  have hπ : Tendsto (fun N : ℕ => ((N.primeCounting : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting
  have hzero : Tendsto (fun N : ℕ => (1 : ℝ) / ((N.primeCounting : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hπ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero ?_ ?_
  · intro N
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · intro N
    have h1 : (primeCount ((b : ℤ)^2 * c) n m N : ℝ) ≤ 1 := by exact_mod_cast hbound N
    exact div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a306198.main := by
  intro h1 h2 c b n m hc hc1 hb hn hm hdiv hcop a ha1 hap
  dsimp only [a]
  by_cases hneg : kronecker c m = -1
  · rw [if_pos hneg]
    simpa only using h1 c b n m hc hc1 hb hn hm hdiv hcop ha1 hap hneg
  · rw [if_neg hneg]
    by_cases h4 : c % 4 = 1
    · exact h2 c b n m hc hc1 hb hn hm h4 hdiv hcop ha1 hap hneg
    · exact zero_case c b n m hb hn hm hdiv hcop h4 hneg

end OMA.R_oeis_a306198_R1
