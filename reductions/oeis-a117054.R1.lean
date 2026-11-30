import OMAStatements.S_oeis_a117054

-- Reduction oeis-a117054.R1 of A117054: Number of ordered ways of writing n = i + j, where i is a prime and j is of the form k*(k+1), k > 0.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The target is Sun's conjecture: every odd `2n+1 >= 5` is a prime plus a positive pronic
-- number `k*(k+1)`.  The split is the one used for the equivalent problem A144590
-- (reductions/oeis-a144590.R1.lean), transported to the `i`-counting definition `a` of
-- A117054:
--   * H1: for `D = 8n+5`, a representation `D = (2k+1)^2 + 4r` with `r` prime or square;
--     then `2n+1 = k*(k+1) + r` (a prime plus a pronic number when `r` is prime);
--   * H2: a prime input with the two smallest pronic distances already tried has a
--     smaller prime at a positive pronic distance;
--   * H3: the crossing step when `r` is a square `y^2`, using the neighbours `y-1`, `y`.
-- The counting bridge is `count_witness`: a prime `q` at pronic distance `j` names the
-- pair `(q, j*(j+1))` counted by `a`.

namespace OMA.R_oeis_a117054_R1

/-- A relaxed additive basis: the remainder may be prime or a square,
and the odd square on the left may be `1`. -/
def H1 : Prop := ∀ D : ℕ, 21 ≤ D → D % 8 = 5 →
  ∃ k r : ℕ, D = (2*k+1)^2 + 4*r ∧ (r.Prime ∨ ∃ y : ℕ, r = y^2)

/-- Prime inputs: find a smaller prime at positive pronic distance.
The first two candidate distances have already been tested. -/
def H2 : Prop := ∀ p : ℕ, 5 ≤ p → p.Prime →
  ¬ (p-2).Prime → ¬ (p-6).Prime →
  ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j*(j+1) = p

/-- Composite inputs with a square remainder. Crossing from the representation
`b*(b+1)+y^2` to the indices `y` or `y-1` has already been tried. -/
def H3 : Prop := ∀ b y : ℕ, Odd y → 5 ≤ b*(b+1)+y^2 →
  ¬ (b*(b+1)+y^2).Prime →
  ¬ (b*(b+1)-y).Prime →
  (1 < y → ¬ (b*(b+1)+y).Prime) →
  ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j*(j+1) = b*(b+1)+y^2

/-- A prime `q` at positive pronic distance `j` from `2n+1` is one of the ordered ways
counted by `a (2n+1)`: take `i = q` and `k = j`. -/
lemma count_witness {n q j : ℕ} (hq : q.Prime) (hj : 0 < j)
    (e : q + j*(j+1) = 2*n+1) : 0 < OMA.S_oeis_a117054.a (2*n+1) := by
  unfold OMA.S_oeis_a117054.a
  apply Finset.card_pos.mpr
  refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq, ?_⟩⟩
  refine ⟨j, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, ?_⟩
  · have hle : j ≤ j*(j+1) := Nat.le_mul_of_pos_right j (by omega)
    omega
  · omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a117054.main := by
  intro basis gaps norms n hn
  have easy (j q : ℕ) (hj : 0 < j) (hq : q.Prime)
      (he : q + j*(j+1) = 2*n+1) := count_witness hq hj he
  by_cases h2 : (2*n+1-2).Prime
  · exact easy 1 _ (by decide) h2 (by omega)
  by_cases h6 : (2*n+1-6).Prime
  · have hp := h6.two_le
    exact easy 2 _ (by decide) h6 (by omega)
  by_cases inp : (2*n+1).Prime
  · obtain ⟨q, j, hq, hj, he⟩ := gaps _ (by omega) inp h2 h6
    exact easy j q hj hq he
  obtain ⟨b, r, he, hr⟩ := basis (8*n+5) (by omega) (by omega)
  have eq : r + b*(b+1) = 2*n+1 := by nlinarith
  rcases hr with hprime | ⟨y, rfl⟩
  · have hb : 0 < b := by
      by_contra! hz
      obtain rfl : b = 0 := by omega
      simp at eq
      exact inp (eq ▸ hprime)
    exact easy b r hb hprime eq
  · have odd_y : Odd y := by
      by_contra h
      have hey := Nat.not_odd_iff_even.mp h
      rcases hey with ⟨t, ht⟩
      rcases Nat.even_mul_succ_self b with ⟨s, hs⟩
      rw [ht, hs] at eq
      have hpar : 2*(2*t^2+s) = 2*n+1 := by nlinarith only [eq]
      omega
    have hy : 0 < y := by rcases odd_y with ⟨t, ht⟩; omega
    by_cases low : (b*(b+1)-y).Prime
    · have := low.two_le
      apply easy y _ hy low
      have sub : b*(b+1)-y+y = b*(b+1) := by omega
      nlinarith
    by_cases high : 1 < y ∧ (b*(b+1)+y).Prime
    · apply easy (y-1) _ (by omega) high.2
      have pred : y-1+1 = y := by omega
      rw [pred]
      nlinarith [congrArg (· * y) pred]
    have en : b*(b+1)+y^2 = 2*n+1 := by omega
    obtain ⟨q, j, hq, hj, hjq⟩ := norms b y odd_y (by omega) (en ▸ inp)
      low (by tauto)
    exact easy j q hj hq (hjq.trans en)

end OMA.R_oeis_a117054_R1
