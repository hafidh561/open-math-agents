import OMAStatements.S_oeis_a361897

-- Reduction oeis-a361897.R2 of A361897: Leading terms of the rows of the array in A362450; or, Gilbreath transform of tau (A000005).
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Complementary to the open R1 split, which keeps the finite range as a hypothesis: here the
-- range `n ≤ 1000` is proved in the kernel, so only the tail survives as hypotheses.

/-!
# A361897: the leading terms of the Gilbreath array of `tau`

`a n` is the first entry of row `n - 1` of the array obtained from `tau(1), tau(2), …`
by repeatedly taking absolute differences of neighbours. The conjecture is `a n ∈ {0, 1}`.

This file proves the finite range `n ≤ 1000` inside the Lean kernel (a single linear pass
over the difference table, checked by `decide +kernel`) and leaves the tail as two steps,
split by the parity of the leading term:

* `H1`: for `n > 1000` an even leading term is `0`.
* `H2`: for `n > 1000` an odd leading term is `1`.

The parity of `a n` is computable: since `|x - y| ≡ x + y (mod 2)`, the leading term modulo
two is the binomial transform `∑_{j ⊆ n-1} [j + 1 is a square]` (Lucas' theorem). The split
therefore separates "the value vanishes" from "the value is its parity", i.e. it isolates the
statement that the alternating cancellation in the difference table never overshoots `1`.
-/

namespace OMA.R_oeis_a361897_R2

open OMA.S_oeis_a361897

/-- The range checked in the kernel. -/
private def N : ℕ := 1000

/-- `tau(1), …, tau(m)` as a list. -/
private def tauL (m : ℕ) : List ℕ := (List.range m).map (fun i => (i + 1).divisors.card)

/-- One row of the absolute-difference table. -/
private def dif (l : List ℕ) : List ℕ :=
  (l.zip (l.drop 1)).map (fun p => Int.natAbs ((p.2 : ℤ) - (p.1 : ℤ)))

/-- Row `k` of the table, starting from a prefix of row `0`. -/
private def rowIter : ℕ → List ℕ → List ℕ
  | 0, l => l
  | k + 1, l => rowIter k (dif l)

/-- `check f l` walks `f` rows checking that each leading term is at most `1`. -/
private def check : ℕ → List ℕ → Bool
  | 0, _ => true
  | f + 1, l => (l.getD 0 0 ≤ 1) && check f (dif l)

private lemma dif_cons (x y : ℕ) (t : List ℕ) :
    dif (x :: y :: t) = Int.natAbs ((y : ℤ) - (x : ℤ)) :: dif (y :: t) := rfl

private lemma dif_length : ∀ l : List ℕ, (dif l).length = l.length - 1
  | [] => rfl
  | [_] => rfl
  | x :: y :: t => by
      rw [dif_cons]
      simp [dif_length (y :: t)]

private lemma tauL_getD (m j : ℕ) (h : j < m) :
    (tauL m).getD j 0 = (j + 1).divisors.card := by
  simp [tauL, h]

private lemma dif_getD : ∀ (l : List ℕ) (j : ℕ), j + 1 < l.length →
    (dif l).getD j 0 = Int.natAbs ((l.getD (j + 1) 0 : ℤ) - l.getD j 0)
  | [], j, h => by simp at h
  | [_], j, h => by simp at h
  | x :: y :: t, 0, _ => by
      rw [dif_cons]
      simp
  | x :: y :: t, j + 1, h => by
      have ih := dif_getD (y :: t) j (by simpa using h)
      simpa [dif_cons, List.getD_cons_succ] using ih

/-- Soundness of the row check. -/
private lemma check_spec (f : ℕ) : ∀ (r : ℕ) (l : List ℕ),
    (∀ j, j < l.length → l.getD j 0 = G r j) → f ≤ l.length →
    check f l = true → ∀ k, k < f → G (r + k) 0 ≤ 1 := by
  induction f with
  | zero => intro r l _ _ _ k hk; omega
  | succ f ih =>
    intro r l h0 hlen hchk k hk
    simp only [check, Bool.and_eq_true] at hchk
    obtain ⟨hhead, hrest⟩ := hchk
    match k with
    | 0 =>
      have hh := h0 0 (by omega)
      rw [hh] at hhead
      simpa using hhead
    | k' + 1 =>
      have h0' : ∀ j, j < (dif l).length → (dif l).getD j 0 = G ((r + 1)) j := by
        intro j hj
        have hj1 : j + 1 < l.length := by
          rw [dif_length] at hj
          omega
        rw [dif_getD l j hj1, h0 (j + 1) hj1, h0 j (by omega)]
        rfl
      have hlen' : f ≤ (dif l).length := by
        rw [dif_length]
        omega
      have hres := ih (r + 1) (dif l) h0' hlen' hrest k' (by omega)
      have he : r + (k' + 1) = r + 1 + k' := by omega
      rw [he]
      exact hres

section
set_option maxHeartbeats 0 in
section
set_option maxRecDepth 100000 in
-- The finite range `1 ≤ n ≤ N`, checked in the kernel.
private lemma finite : ∀ n : ℕ, 1 ≤ n → n ≤ N → a n = 0 ∨ a n = 1 := by
  intro n h1 h2
  have hchk : check (N + 1) (tauL (N + 1)) = true := by
    decide +kernel
  have h0 : ∀ j, j < (tauL (N + 1)).length → (tauL (N + 1)).getD j 0 = G 0 j := by
    intro j hj
    have hj' : j < N + 1 := by simpa [tauL] using hj
    rw [tauL_getD (N + 1) j hj']
    rfl
  have hlen : N + 1 ≤ (tauL (N + 1)).length := by simp [tauL]
  have hle := check_spec (N + 1) 0 (tauL (N + 1)) h0 hlen hchk (n - 1) (by omega)
  have hG : G (n - 1) 0 ≤ 1 := by simpa using hle
  have ha : a n = G (n - 1) 0 := rfl
  omega

end
end

/-- For `n > 1000`, an even leading term vanishes. -/
def H1 : Prop := ∀ n : ℕ, N < n → Even (a n) → a n = 0

/-- For `n > 1000`, an odd leading term is `1`. -/
def H2 : Prop := ∀ n : ℕ, N < n → Odd (a n) → a n = 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a361897.main := by
  intro h1 h2 n hn
  by_cases hc : n ≤ N
  · exact finite n hn hc
  · have hn' : N < n := by omega
    by_cases he : Even (a n)
    · exact Or.inl (h1 n hn' he)
    · exact Or.inr (h2 n hn' (Nat.not_even_iff_odd.mp he))

end OMA.R_oeis_a361897_R2
