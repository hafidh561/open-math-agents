import OMAStatements.S_oeis_a048669

-- Problem: A048669: The Jacobsthal function g(n): maximal gap in a list of all the integers relatively prime to n.
-- Upstream: formal-conjectures statements/oeis-a048669.lean:0 (declaration OMA.S_oeis_a048669.main)
-- Credit: @hafidh561 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.S_oeis_a048669

-- Any n consecutive integers contain one coprime to n: take j < n with i + j congruent to 1 mod n.
lemma exists_interval_coprime (n : ℕ) (hn : 1 ≤ n) (i : ℤ) :
    ∃ j : ℕ, j < n ∧ Nat.Coprime (Int.natAbs (i + j)) n := by
  have hn0 : (0:ℤ) < n := by exact_mod_cast hn
  set q : ℤ := (1 - i) / (n:ℤ)
  set c : ℤ := (1 - i) % (n:ℤ)
  have hc0 : 0 ≤ c := Int.emod_nonneg _ hn0.ne'
  have hclt : c < n := Int.emod_lt_of_pos _ hn0
  have hc : c + (n:ℤ) * q = 1 - i := by
    have h := Int.emod_add_mul_ediv (1 - i) (n:ℤ)
    simpa [c, q] using h
  have hcj : (c.toNat : ℤ) = c := Int.toNat_of_nonneg hc0
  refine ⟨c.toNat, ?_, ?_⟩
  · omega
  · rw [hcj]
    have hdvd : (n:ℤ) ∣ i + c - 1 := by
      have h : i + c - 1 = -((n:ℤ) * q) := by linarith
      exact ⟨-q, by rw [h]; ring⟩
    have hg : Int.gcd (i + c) (n:ℤ) = 1 := by
      have hone : (↑(Int.gcd (i + c) (n:ℤ)) : ℤ) ∣ 1 := by
        have hx : (↑(Int.gcd (i + c) (n:ℤ)) : ℤ) ∣ i + c := Int.gcd_dvd_left ..
        have hnn : (↑(Int.gcd (i + c) (n:ℤ)) : ℤ) ∣ (n:ℤ) := Int.gcd_dvd_right ..
        have hsub : (↑(Int.gcd (i + c) (n:ℤ)) : ℤ) ∣ (i + c) - (i + c - 1) :=
          dvd_sub hx (hnn.trans hdvd)
        simpa using hsub
      exact Nat.dvd_one.mp (Int.natCast_dvd.mp hone)
    have hmain : Nat.Coprime (i + c).natAbs ((n:ℤ)).natAbs := by
      rw [Nat.Coprime, ← Int.gcd_def]
      exact hg
    simpa using hmain

end OMA.S_oeis_a048669

theorem OMA.solution : type_of% @OMA.S_oeis_a048669.main := by
  classical
  have hex : ∀ n : {n : ℕ // 1 ≤ n},
      ∃ m : ℕ, OMA.S_oeis_a048669.HasCoprimeInEveryInterval n.1 m :=
    fun n => ⟨n.1, fun i => OMA.S_oeis_a048669.exists_interval_coprime n.1 n.2 i⟩
  refine ⟨fun n => Nat.find (hex n), ?_, ?_⟩
  · intro n
    exact ⟨Nat.find_spec (hex n), fun m hm => Nat.find_min (hex n) hm⟩
  · intro g hg
    funext n
    exact ((Nat.find_eq_iff (hex n)).2 ⟨(hg n).1, (hg n).2⟩).symm
