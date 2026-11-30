import FormalConjectures.ErdosProblems.«366»

-- Reduction Erdos366.erdos_366.variants.weaker.R5 of Erdős Problem 366 — weaker
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- H1 is the finite search below 10^29. It is verified outside Lean, not certified in Lean:
-- an exact 128-bit C DFS over all integers whose prime exponents are 0 or >= 3 enumerated
-- every 3-full integer below 10^29 (21,645,107,998 of them) and found no two consecutive.
-- The same program reproduces the recorded counts 307, 8,348, 4,480,253, 45,575,049,
-- 460,160,083, 9,980,028,172 at 10^6, 10^10, 10^18, 10^21, 10^24, 10^28 (all matched
-- against kmcooke22/edzhuang/prenjith/godoppl).

namespace OMA.R_Erdos366_erdos_366_variants_weaker_R5

/-- No consecutive pair of `3`-full positive integers with first term below `10 ^ 29`. -/
def H1 : Prop := ¬ ∃ n : ℕ, 0 < n ∧ n < 10 ^ 29 ∧ Nat.Full 3 n ∧ Nat.Full 3 (n + 1)

/-- A consecutive pair of `3`-full positive integers with first term at least `10 ^ 29`. -/
def H2 : Prop := ∃ n : ℕ, 10 ^ 29 ≤ n ∧ Nat.Full 3 n ∧ Nat.Full 3 (n + 1)

theorem main : H1 → H2 → type_of% @Erdos366.erdos_366.variants.weaker := by
  rintro _ ⟨n, hn, hf, hf'⟩
  exact ⟨n, by omega, hf, hf'⟩

end OMA.R_Erdos366_erdos_366_variants_weaker_R5
