import OMAStatements.S_oeis_a382871
/- Conjecture: Seiichi Manyama, OEIS A382871 (CC BY-SA 4.0). Formal statement: @JeremyDevs. Proof: Hermes for @my-other-github-account. Uses Mathlib Chebyshev.pi_ge. -/

namespace A382871
private def Covers (s : Finset ℕ) (l u : ℕ) := ∀ n, l ≤ n → n ≤ u → ∃ t ⊆ s, ∑ i ∈ t, i = n
private theorem extend {s : Finset ℕ} {l u p : ℕ} (h : Covers s l u) (hp : p ∉ s) (hw : p+l ≤ u+1) : Covers (insert p s) l (u+p) := by
  intro n hn hu
  by_cases hnu : n ≤ u
  · obtain ⟨t, ht, e⟩ := h n hn hnu
    exact ⟨t, ht.trans (Finset.subset_insert _ _), e⟩
  · obtain ⟨t, ht, e⟩ := h (n-p) (by omega) (by omega)
    refine ⟨insert p t, Finset.insert_subset_insert _ ht, ?_⟩
    rw [Finset.sum_insert (fun hh => hp (ht hh)), e]; omega
private def seed0 : Finset ℕ := {2,5,11,17,23,31,41,47,59}
private theorem seed0OK : Covers seed0 69 167 := by
  intro n hn hu
  interval_cases n
  · exact ⟨{11,17,41}, by decide, by decide⟩
  · exact ⟨{5,11,23,31}, by decide, by decide⟩
  · exact ⟨{2,11,17,41}, by decide, by decide⟩
  · exact ⟨{2,5,11,23,31}, by decide, by decide⟩
  · exact ⟨{2,17,23,31}, by decide, by decide⟩
  · exact ⟨{5,11,17,41}, by decide, by decide⟩
  · exact ⟨{11,23,41}, by decide, by decide⟩
  · exact ⟨{2,5,11,17,41}, by decide, by decide⟩
  · exact ⟨{2,11,23,41}, by decide, by decide⟩
  · exact ⟨{2,5,17,23,31}, by decide, by decide⟩
  · exact ⟨{2,5,31,41}, by decide, by decide⟩
  · exact ⟨{5,11,23,41}, by decide, by decide⟩
  · exact ⟨{17,23,41}, by decide, by decide⟩
  · exact ⟨{2,5,11,23,41}, by decide, by decide⟩
  · exact ⟨{2,17,23,41}, by decide, by decide⟩
  · exact ⟨{2,11,17,23,31}, by decide, by decide⟩
  · exact ⟨{2,11,31,41}, by decide, by decide⟩
  · exact ⟨{5,17,23,41}, by decide, by decide⟩
  · exact ⟨{5,11,17,23,31}, by decide, by decide⟩
  · exact ⟨{2,5,17,23,41}, by decide, by decide⟩
  · exact ⟨{2,5,11,17,23,31}, by decide, by decide⟩
  · exact ⟨{2,5,11,31,41}, by decide, by decide⟩
  · exact ⟨{2,17,31,41}, by decide, by decide⟩
  · exact ⟨{11,17,23,41}, by decide, by decide⟩
  · exact ⟨{11,23,59}, by decide, by decide⟩
  · exact ⟨{2,11,17,23,41}, by decide, by decide⟩
  · exact ⟨{2,11,23,59}, by decide, by decide⟩
  · exact ⟨{2,5,17,31,41}, by decide, by decide⟩
  · exact ⟨{5,11,17,23,41}, by decide, by decide⟩
  · exact ⟨{11,17,23,47}, by decide, by decide⟩
  · exact ⟨{2,5,11,17,23,41}, by decide, by decide⟩
  · exact ⟨{2,11,17,23,47}, by decide, by decide⟩
  · exact ⟨{2,17,23,59}, by decide, by decide⟩
  · exact ⟨{2,11,17,31,41}, by decide, by decide⟩
  · exact ⟨{5,11,17,23,47}, by decide, by decide⟩
  · exact ⟨{5,17,23,59}, by decide, by decide⟩
  · exact ⟨{2,5,11,17,23,47}, by decide, by decide⟩
  · exact ⟨{2,5,17,23,59}, by decide, by decide⟩
  · exact ⟨{2,5,11,17,31,41}, by decide, by decide⟩
  · exact ⟨{2,11,23,31,41}, by decide, by decide⟩
  · exact ⟨{2,17,31,59}, by decide, by decide⟩
  · exact ⟨{11,17,23,59}, by decide, by decide⟩
  · exact ⟨{5,11,23,31,41}, by decide, by decide⟩
  · exact ⟨{2,11,17,23,59}, by decide, by decide⟩
  · exact ⟨{2,5,11,23,31,41}, by decide, by decide⟩
  · exact ⟨{2,17,23,31,41}, by decide, by decide⟩
  · exact ⟨{5,11,17,23,59}, by decide, by decide⟩
  · exact ⟨{11,17,41,47}, by decide, by decide⟩
  · exact ⟨{2,5,11,17,23,59}, by decide, by decide⟩
  · exact ⟨{2,11,17,41,47}, by decide, by decide⟩
  · exact ⟨{2,5,17,23,31,41}, by decide, by decide⟩
  · exact ⟨{2,17,23,31,47}, by decide, by decide⟩
  · exact ⟨{5,11,17,41,47}, by decide, by decide⟩
  · exact ⟨{11,23,41,47}, by decide, by decide⟩
  · exact ⟨{2,5,11,17,41,47}, by decide, by decide⟩
  · exact ⟨{2,11,23,41,47}, by decide, by decide⟩
  · exact ⟨{2,11,17,23,31,41}, by decide, by decide⟩
  · exact ⟨{2,11,23,31,59}, by decide, by decide⟩
  · exact ⟨{5,11,23,41,47}, by decide, by decide⟩
  · exact ⟨{5,11,17,23,31,41}, by decide, by decide⟩
  · exact ⟨{2,5,11,23,41,47}, by decide, by decide⟩
  · exact ⟨{2,5,11,17,23,31,41}, by decide, by decide⟩
  · exact ⟨{2,11,17,23,31,47}, by decide, by decide⟩
  · exact ⟨{2,17,23,31,59}, by decide, by decide⟩
  · exact ⟨{5,17,23,41,47}, by decide, by decide⟩
  · exact ⟨{5,11,17,23,31,47}, by decide, by decide⟩
  · exact ⟨{2,5,17,23,41,47}, by decide, by decide⟩
  · exact ⟨{2,5,11,17,23,31,47}, by decide, by decide⟩
  · exact ⟨{2,5,17,23,31,59}, by decide, by decide⟩
  · exact ⟨{2,17,31,41,47}, by decide, by decide⟩
  · exact ⟨{11,17,23,41,47}, by decide, by decide⟩
  · exact ⟨{17,23,41,59}, by decide, by decide⟩
  · exact ⟨{2,11,17,23,41,47}, by decide, by decide⟩
  · exact ⟨{2,17,23,41,59}, by decide, by decide⟩
  · exact ⟨{2,11,17,23,31,59}, by decide, by decide⟩
  · exact ⟨{5,11,17,23,41,47}, by decide, by decide⟩
  · exact ⟨{5,17,23,41,59}, by decide, by decide⟩
  · exact ⟨{2,5,11,17,23,41,47}, by decide, by decide⟩
  · exact ⟨{2,5,17,23,41,59}, by decide, by decide⟩
  · exact ⟨{2,5,11,17,23,31,59}, by decide, by decide⟩
  · exact ⟨{2,11,17,31,41,47}, by decide, by decide⟩
  · exact ⟨{2,17,31,41,59}, by decide, by decide⟩
  · exact ⟨{11,17,23,41,59}, by decide, by decide⟩
  · exact ⟨{5,11,17,31,41,47}, by decide, by decide⟩
  · exact ⟨{2,11,17,23,41,59}, by decide, by decide⟩
  · exact ⟨{2,5,11,17,31,41,47}, by decide, by decide⟩
  · exact ⟨{2,11,23,31,41,47}, by decide, by decide⟩
  · exact ⟨{5,11,17,23,41,59}, by decide, by decide⟩
  · exact ⟨{11,17,23,47,59}, by decide, by decide⟩
  · exact ⟨{2,5,11,17,23,41,59}, by decide, by decide⟩
  · exact ⟨{2,11,17,23,47,59}, by decide, by decide⟩
  · exact ⟨{2,5,11,23,31,41,47}, by decide, by decide⟩
  · exact ⟨{2,17,23,31,41,47}, by decide, by decide⟩
  · exact ⟨{5,11,17,23,47,59}, by decide, by decide⟩
  · exact ⟨{5,11,41,47,59}, by decide, by decide⟩
  · exact ⟨{2,5,11,17,23,47,59}, by decide, by decide⟩
  · exact ⟨{2,5,11,41,47,59}, by decide, by decide⟩
  · exact ⟨{2,5,17,23,31,41,47}, by decide, by decide⟩
  · exact ⟨{2,11,23,31,41,59}, by decide, by decide⟩
private def seed1 : Finset ℕ := {3,7,13,19,29,37,43,53,61}
private theorem seed1OK : Covers seed1 71 194 := by
  intro n hn hu
  interval_cases n
  · exact ⟨{3,7,13,19,29}, by decide, by decide⟩
  · exact ⟨{3,13,19,37}, by decide, by decide⟩
  · exact ⟨{7,29,37}, by decide, by decide⟩
  · exact ⟨{13,61}, by decide, by decide⟩
  · exact ⟨{13,19,43}, by decide, by decide⟩
  · exact ⟨{7,13,19,37}, by decide, by decide⟩
  · exact ⟨{3,13,61}, by decide, by decide⟩
  · exact ⟨{3,13,19,43}, by decide, by decide⟩
  · exact ⟨{3,7,13,19,37}, by decide, by decide⟩
  · exact ⟨{37,43}, by decide, by decide⟩
  · exact ⟨{7,13,61}, by decide, by decide⟩
  · exact ⟨{7,13,19,43}, by decide, by decide⟩
  · exact ⟨{3,37,43}, by decide, by decide⟩
  · exact ⟨{3,7,13,61}, by decide, by decide⟩
  · exact ⟨{3,7,13,19,43}, by decide, by decide⟩
  · exact ⟨{7,13,29,37}, by decide, by decide⟩
  · exact ⟨{7,37,43}, by decide, by decide⟩
  · exact ⟨{3,19,29,37}, by decide, by decide⟩
  · exact ⟨{3,7,13,29,37}, by decide, by decide⟩
  · exact ⟨{3,7,37,43}, by decide, by decide⟩
  · exact ⟨{19,29,43}, by decide, by decide⟩
  · exact ⟨{7,19,29,37}, by decide, by decide⟩
  · exact ⟨{13,37,43}, by decide, by decide⟩
  · exact ⟨{3,19,29,43}, by decide, by decide⟩
  · exact ⟨{3,7,19,29,37}, by decide, by decide⟩
  · exact ⟨{3,13,37,43}, by decide, by decide⟩
  · exact ⟨{7,37,53}, by decide, by decide⟩
  · exact ⟨{13,19,29,37}, by decide, by decide⟩
  · exact ⟨{19,37,43}, by decide, by decide⟩
  · exact ⟨{7,13,37,43}, by decide, by decide⟩
  · exact ⟨{3,13,19,29,37}, by decide, by decide⟩
  · exact ⟨{7,13,29,53}, by decide, by decide⟩
  · exact ⟨{3,7,13,37,43}, by decide, by decide⟩
  · exact ⟨{13,19,29,43}, by decide, by decide⟩
  · exact ⟨{7,13,19,29,37}, by decide, by decide⟩
  · exact ⟨{7,19,37,43}, by decide, by decide⟩
  · exact ⟨{3,13,19,29,43}, by decide, by decide⟩
  · exact ⟨{3,7,13,19,29,37}, by decide, by decide⟩
  · exact ⟨{3,7,19,37,43}, by decide, by decide⟩
  · exact ⟨{7,13,37,53}, by decide, by decide⟩
  · exact ⟨{7,13,19,29,43}, by decide, by decide⟩
  · exact ⟨{13,19,37,43}, by decide, by decide⟩
  · exact ⟨{3,7,13,37,53}, by decide, by decide⟩
  · exact ⟨{3,7,13,19,29,43}, by decide, by decide⟩
  · exact ⟨{3,13,19,37,43}, by decide, by decide⟩
  · exact ⟨{7,29,37,43}, by decide, by decide⟩
  · exact ⟨{3,13,19,29,53}, by decide, by decide⟩
  · exact ⟨{7,13,37,61}, by decide, by decide⟩
  · exact ⟨{7,13,19,37,43}, by decide, by decide⟩
  · exact ⟨{3,19,37,61}, by decide, by decide⟩
  · exact ⟨{7,13,19,29,53}, by decide, by decide⟩
  · exact ⟨{3,7,13,19,37,43}, by decide, by decide⟩
  · exact ⟨{19,43,61}, by decide, by decide⟩
  · exact ⟨{3,7,13,19,29,53}, by decide, by decide⟩
  · exact ⟨{3,13,29,37,43}, by decide, by decide⟩
  · exact ⟨{7,29,37,53}, by decide, by decide⟩
  · exact ⟨{3,7,19,37,61}, by decide, by decide⟩
  · exact ⟨{19,29,37,43}, by decide, by decide⟩
  · exact ⟨{7,13,29,37,43}, by decide, by decide⟩
  · exact ⟨{13,19,37,61}, by decide, by decide⟩
  · exact ⟨{3,19,29,37,43}, by decide, by decide⟩
  · exact ⟨{3,7,13,29,37,43}, by decide, by decide⟩
  · exact ⟨{3,13,19,37,61}, by decide, by decide⟩
  · exact ⟨{7,29,37,61}, by decide, by decide⟩
  · exact ⟨{7,19,29,37,43}, by decide, by decide⟩
  · exact ⟨{13,19,43,61}, by decide, by decide⟩
  · exact ⟨{7,13,19,37,61}, by decide, by decide⟩
  · exact ⟨{3,7,19,29,37,43}, by decide, by decide⟩
  · exact ⟨{7,13,29,37,53}, by decide, by decide⟩
  · exact ⟨{3,7,13,19,37,61}, by decide, by decide⟩
  · exact ⟨{13,19,29,37,43}, by decide, by decide⟩
  · exact ⟨{3,7,13,29,37,53}, by decide, by decide⟩
  · exact ⟨{7,13,19,43,61}, by decide, by decide⟩
  · exact ⟨{3,13,19,29,37,43}, by decide, by decide⟩
  · exact ⟨{7,19,29,37,53}, by decide, by decide⟩
  · exact ⟨{3,7,13,19,43,61}, by decide, by decide⟩
  · exact ⟨{7,13,29,37,61}, by decide, by decide⟩
  · exact ⟨{7,13,19,29,37,43}, by decide, by decide⟩
  · exact ⟨{3,19,29,37,61}, by decide, by decide⟩
  · exact ⟨{3,7,13,29,37,61}, by decide, by decide⟩
  · exact ⟨{3,7,13,19,29,37,43}, by decide, by decide⟩
  · exact ⟨{19,37,43,53}, by decide, by decide⟩
  · exact ⟨{7,19,29,37,61}, by decide, by decide⟩
  · exact ⟨{3,13,19,29,37,53}, by decide, by decide⟩
  · exact ⟨{3,19,37,43,53}, by decide, by decide⟩
  · exact ⟨{3,7,19,29,37,61}, by decide, by decide⟩
  · exact ⟨{13,19,29,43,53}, by decide, by decide⟩
  · exact ⟨{7,13,19,29,37,53}, by decide, by decide⟩
  · exact ⟨{13,19,29,37,61}, by decide, by decide⟩
  · exact ⟨{3,13,19,29,43,53}, by decide, by decide⟩
  · exact ⟨{3,7,13,19,29,37,53}, by decide, by decide⟩
  · exact ⟨{3,13,19,29,37,61}, by decide, by decide⟩
  · exact ⟨{7,13,29,53,61}, by decide, by decide⟩
  · exact ⟨{7,13,19,29,43,53}, by decide, by decide⟩
  · exact ⟨{13,19,37,43,53}, by decide, by decide⟩
  · exact ⟨{7,13,19,29,37,61}, by decide, by decide⟩
  · exact ⟨{3,7,13,19,29,43,53}, by decide, by decide⟩
  · exact ⟨{3,13,19,37,43,53}, by decide, by decide⟩
  · exact ⟨{3,7,13,19,29,37,61}, by decide, by decide⟩
  · exact ⟨{3,7,19,37,43,61}, by decide, by decide⟩
  · exact ⟨{7,13,37,53,61}, by decide, by decide⟩
  · exact ⟨{7,13,19,37,43,53}, by decide, by decide⟩
  · exact ⟨{13,19,37,43,61}, by decide, by decide⟩
  · exact ⟨{3,7,13,37,53,61}, by decide, by decide⟩
  · exact ⟨{3,7,13,19,37,43,53}, by decide, by decide⟩
  · exact ⟨{3,13,19,37,43,61}, by decide, by decide⟩
  · exact ⟨{7,29,37,43,61}, by decide, by decide⟩
  · exact ⟨{3,13,29,37,43,53}, by decide, by decide⟩
  · exact ⟨{3,19,43,53,61}, by decide, by decide⟩
  · exact ⟨{7,13,19,37,43,61}, by decide, by decide⟩
  · exact ⟨{19,29,37,43,53}, by decide, by decide⟩
  · exact ⟨{7,13,29,37,43,53}, by decide, by decide⟩
  · exact ⟨{3,7,13,19,37,43,61}, by decide, by decide⟩
  · exact ⟨{3,19,29,37,43,53}, by decide, by decide⟩
  · exact ⟨{3,7,13,29,37,43,53}, by decide, by decide⟩
  · exact ⟨{3,13,29,37,43,61}, by decide, by decide⟩
  · exact ⟨{7,29,37,53,61}, by decide, by decide⟩
  · exact ⟨{7,19,29,37,43,53}, by decide, by decide⟩
  · exact ⟨{19,29,37,43,61}, by decide, by decide⟩
  · exact ⟨{7,13,29,37,43,61}, by decide, by decide⟩
  · exact ⟨{3,7,19,29,37,43,53}, by decide, by decide⟩
  · exact ⟨{3,19,29,37,43,61}, by decide, by decide⟩
  · exact ⟨{3,7,13,29,37,43,61}, by decide, by decide⟩
  · exact ⟨{13,19,29,37,43,53}, by decide, by decide⟩
private theorem small (n : ℕ) (hl : 28 ≤ n) (hu : n ≤ 70) : ∃ S T : Finset ℕ, Disjoint S T ∧ (∀ p ∈ S, p.Prime) ∧ (∀ p ∈ T, p.Prime) ∧ ∑ p ∈ S, p = n ∧ ∑ p ∈ T, p = n := by
  interval_cases n
  · exact ⟨{3,5,7,13}, {11,17}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,3,7,17}, {5,11,13}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,3,5,7,13}, {11,19}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{3,11,17}, {5,7,19}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,11,19}, {3,5,7,17}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,5,7,19}, {3,13,17}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,3,5,7,17}, {11,23}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,3,11,19}, {5,13,17}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,3,7,11,13}, {17,19}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,5,11,19}, {7,13,17}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,13,23}, {3,7,11,17}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,7,13,17}, {5,11,23}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,3,5,11,19}, {17,23}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,3,17,19}, {7,11,23}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,5,7,11,17}, {19,23}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,5,13,23}, {7,17,19}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,19,23}, {3,11,13,17}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,11,13,19}, {5,17,23}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,5,7,13,19}, {17,29}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,3,13,29}, {11,17,19}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,5,11,13,17}, {19,29}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{3,5,7,11,23}, {13,17,19}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,3,5,17,23}, {7,11,13,19}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,7,13,29}, {11,17,23}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{3,7,13,29}, {5,11,17,19}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,3,5,7,17,19}, {11,13,29}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{3,5,17,29}, {7,11,13,23}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,5,7,11,13,17}, {3,23,29}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,5,7,13,29}, {3,11,19,23}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{3,5,7,19,23}, {11,17,29}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,3,5,19,29}, {7,11,17,23}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,3,5,7,13,29}, {17,19,23}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{3,5,23,29}, {11,13,17,19}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,3,5,11,17,23}, {13,19,29}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,3,11,17,29}, {7,13,19,23}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,5,7,13,17,19}, {11,23,29}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,5,7,19,31}, {11,13,17,23}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,3,5,11,13,31}, {17,19,29}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,3,11,19,31}, {7,13,17,29}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,5,7,11,13,29}, {17,19,31}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,3,11,23,29}, {7,13,17,31}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,5,7,11,13,31}, {17,23,29}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,5,11,23,29}, {7,13,19,31}, by decide, by decide, by decide, by decide, by decide⟩

private theorem countEst (x : ℕ) (hx : 65536 ≤ x) : x ≤ (x.log2+1)*(x.primeCounting+1) := by
  have hp := Chebyshev.pi_ge x
  have xpos : (1:ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have h := (div_le_iff₀ (Real.log_pos xpos)).mp hp
  have hr : (x:ℝ)+1 ≤ 2^(x.log2+1) := by exact_mod_cast (Nat.lt_log2_self (n:=x))
  have hL := Real.log_le_log (by positivity : 0 < (x:ℝ)+1) hr
  rw [Real.log_pow] at hL
  have hM := Real.log_le_log (by linarith : 0 < (x:ℝ)) (by linarith : (x:ℝ) ≤ x+1)
  have hh := mul_le_mul_of_nonneg_left (hM.trans hL) (Nat.cast_nonneg (α:=ℝ) x.primeCounting)
  have hh' : (x:ℝ)*Real.log 2 ≤ ((x.log2+1:ℕ):ℝ)*((x.primeCounting+1:ℕ):ℝ)*Real.log 2 := by push_cast at *; nlinarith only [h, hL, hh]
  exact_mod_cast (le_of_mul_le_mul_right hh' (Real.log_pos (by norm_num)))
private theorem dyadic (t : ℕ) (ht : 16 ≤ t) : 216*(t+1)^2 ≤ 2^t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih => rw [pow_succ 2]; nlinarith [Nat.mul_self_le_mul_self ht]
private theorem sumBound (s : Finset ℕ) (k : ℕ) : k*s.card ≤ (∑ i ∈ s, i)+k*k := by
  let a := s.filter (fun i => i < k)
  let b := s.filter (fun i => ¬ i < k)
  have h1 : a ⊆ Finset.range k := by intro i h; exact Finset.mem_range.mpr (Finset.mem_filter.mp h).2
  have h2 := Finset.card_le_card h1
  simp only [Finset.card_range] at h2
  have h3 : k*b.card ≤ ∑ i ∈ b, i := by
    simpa [Nat.mul_comm] using (Finset.sum_le_sum (s:=b) (f:=fun _ => k) (g:=id) (fun i hi => Nat.le_of_not_gt (Finset.mem_filter.mp hi).2))
  have h4 : (∑ i ∈ b, i) ≤ ∑ i ∈ s, i := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hh : a.card+b.card = s.card := Finset.card_filter_add_card_filter_not _
  nlinarith only [Nat.mul_le_mul_left k h2, h3, h4, congrArg (k* ·) hh]
private theorem largeWidth (x : ℕ) (hx : 65536 ≤ x) (s : Finset ℕ) (hc : x.primeCounting ≤ 2*s.card+1602) : x+144 ≤ ∑ i ∈ s, i := by
  let d := x.log2+1
  have ht : 16 ≤ x.log2 := (Nat.le_log2 (by omega)).2 hx
  have h0 : 216*d^2 ≤ x := (dyadic _ ht).trans (Nat.log2_self_le (by omega))
  have h1 : x ≤ d*(2*s.card+1603) := (countEst x hx).trans (Nat.mul_le_mul_left _ (by omega))
  have hd : 17 ≤ d := by dsimp [d]; omega
  have h2 := sumBound s (8*d)
  nlinarith only [h0,h1,h2,Nat.mul_self_le_mul_self hd,Nat.mul_le_mul_left d hd]
private def color (p : ℕ) : Bool := Nat.testBit 339304155059786802408301394363859275383345617286552367534298070691818387701503482410247042850569199469072498394783609945081617161069427979371047283979907499741796503689921774984846320110449278249894948505071288840073088192946346304871272318661777859145669233457405708006034277129428819601979254574621469077197150907550197770041984057117226087459276948856479283701282572709908302435450442255273842195690329530942917207509831737353312955101714487063323258920654646101558405111944 p
private def Pack (c : Bool) (m u : ℕ) := ∃ s : Finset ℕ, (∀ p ∈ s, color p = c ∧ p ≤ m ∧ p.Prime) ∧ (∑ i ∈ s, i) = u ∧ Covers s 71 (u-71)
private theorem push (p : ℕ) {c : Bool} {m u : ℕ} (h : Pack c m u) (hp : p.Prime := by norm_num) (hm : m < p := by decide) (hc : color p = c := by decide) (hw : p+71 ≤ u-71+1 := by decide) (hl : 71 ≤ u := by decide) : Pack c p (u+p) := by
  obtain ⟨s,hs,he,hv⟩ := h
  have hn : p ∉ s := fun h => by have := (hs _ h).2.1; omega
  refine ⟨insert p s,?_,?_,?_⟩
  · intro i hi; rcases Finset.mem_insert.mp hi with rfl|hi
    · exact ⟨hc,le_rfl,hp⟩
    · exact ⟨(hs _ hi).1,(hs _ hi).2.1.trans hm.le,(hs _ hi).2.2⟩
  · rw [Finset.sum_insert hn,he]; omega
  · have H := extend hv hn hw; convert H using 1; omega
private theorem seedPack0 : Pack false 59 236 := by
  refine ⟨seed0,by decide,by decide,?_⟩
  intro n hl hu; exact seed0OK n (by omega) (by omega)
private def pkg0_0 := push 67 seedPack0
private def pkg0_1 := push 73 pkg0_0
private def pkg0_2 := push 83 pkg0_1
private def pkg0_3 := push 97 pkg0_2
private def pkg0_4 := push 103 pkg0_3
private def pkg0_5 := push 109 pkg0_4
private def pkg0_6 := push 127 pkg0_5
private def pkg0_7 := push 137 pkg0_6
private def pkg0_8 := push 149 pkg0_7
private def pkg0_9 := push 157 pkg0_8
private def pkg0_10 := push 167 pkg0_9
private def pkg0_11 := push 179 pkg0_10
private def pkg0_12 := push 191 pkg0_11
private def pkg0_13 := push 197 pkg0_12
private def pkg0_14 := push 211 pkg0_13
private def pkg0_15 := push 227 pkg0_14
private def pkg0_16 := push 233 pkg0_15
private def pkg0_17 := push 241 pkg0_16
private def pkg0_18 := push 257 pkg0_17
private def pkg0_19 := push 269 pkg0_18
private def pkg0_20 := push 277 pkg0_19
private def pkg0_21 := push 283 pkg0_20
private def pkg0_22 := push 307 pkg0_21
private def pkg0_23 := push 313 pkg0_22
private def pkg0_24 := push 331 pkg0_23
private def pkg0_25 := push 347 pkg0_24
private def pkg0_26 := push 353 pkg0_25
private def pkg0_27 := push 367 pkg0_26
private def pkg0_28 := push 379 pkg0_27
private def pkg0_29 := push 389 pkg0_28
private def pkg0_30 := push 401 pkg0_29
private def pkg0_31 := push 419 pkg0_30
private def pkg0_32 := push 431 pkg0_31
private def pkg0_33 := push 439 pkg0_32
private def pkg0_34 := push 449 pkg0_33
private def pkg0_35 := push 461 pkg0_34
private def pkg0_36 := push 467 pkg0_35
private def pkg0_37 := push 487 pkg0_36
private def pkg0_38 := push 499 pkg0_37
private def pkg0_39 := push 509 pkg0_38
private def pkg0_40 := push 523 pkg0_39
private def pkg0_41 := push 547 pkg0_40
private def pkg0_42 := push 563 pkg0_41
private def pkg0_43 := push 571 pkg0_42
private def pkg0_44 := push 587 pkg0_43
private def pkg0_45 := push 599 pkg0_44
private def pkg0_46 := push 607 pkg0_45
private def pkg0_47 := push 617 pkg0_46
private def pkg0_48 := push 631 pkg0_47
private def pkg0_49 := push 643 pkg0_48
private def pkg0_50 := push 653 pkg0_49
private def pkg0_51 := push 661 pkg0_50
private def pkg0_52 := push 677 pkg0_51
private def pkg0_53 := push 691 pkg0_52
private def pkg0_54 := push 709 pkg0_53
private def pkg0_55 := push 727 pkg0_54
private def pkg0_56 := push 739 pkg0_55
private def pkg0_57 := push 751 pkg0_56
private def pkg0_58 := push 761 pkg0_57
private def pkg0_59 := push 773 pkg0_58
private def pkg0_60 := push 797 pkg0_59
private def pkg0_61 := push 811 pkg0_60
private def pkg0_62 := push 823 pkg0_61
private def pkg0_63 := push 829 pkg0_62
private def pkg0_64 := push 853 pkg0_63
private def pkg0_65 := push 859 pkg0_64
private def pkg0_66 := push 877 pkg0_65
private def pkg0_67 := push 883 pkg0_66
private def pkg0_68 := push 907 pkg0_67
private def pkg0_69 := push 919 pkg0_68
private def pkg0_70 := push 937 pkg0_69
private def pkg0_71 := push 947 pkg0_70
private def pkg0_72 := push 967 pkg0_71
private def pkg0_73 := push 977 pkg0_72
private def pkg0_74 := push 991 pkg0_73
private def pkg0_75 := push 1009 pkg0_74
private def pkg0_76 := push 1019 pkg0_75
private def pkg0_77 := push 1031 pkg0_76
private def pkg0_78 := push 1039 pkg0_77
private def pkg0_79 := push 1051 pkg0_78
private def pkg0_80 := push 1063 pkg0_79
private def pkg0_81 := push 1087 pkg0_80
private def pkg0_82 := push 1093 pkg0_81
private def pkg0_83 := push 1103 pkg0_82
private def pkg0_84 := push 1117 pkg0_83
private def pkg0_85 := push 1129 pkg0_84
private def pkg0_86 := push 1153 pkg0_85
private def pkg0_87 := push 1171 pkg0_86
private def pkg0_88 := push 1187 pkg0_87
private def pkg0_89 := push 1201 pkg0_88
private def pkg0_90 := push 1217 pkg0_89
private def pkg0_91 := push 1229 pkg0_90
private def pkg0_92 := push 1237 pkg0_91
private def pkg0_93 := push 1259 pkg0_92
private def pkg0_94 := push 1279 pkg0_93
private def pkg0_95 := push 1289 pkg0_94
private def pkg0_96 := push 1297 pkg0_95
private def pkg0_97 := push 1303 pkg0_96
private def pkg0_98 := push 1319 pkg0_97
private def pkg0_99 := push 1327 pkg0_98
private def pkg0_100 := push 1367 pkg0_99
private def pkg0_101 := push 1381 pkg0_100
private def pkg0_102 := push 1409 pkg0_101
private def pkg0_103 := push 1427 pkg0_102
private def pkg0_104 := push 1433 pkg0_103
private def pkg0_105 := push 1447 pkg0_104
private def pkg0_106 := push 1453 pkg0_105
private def pkg0_107 := push 1471 pkg0_106
private def pkg0_108 := push 1483 pkg0_107
private def pkg0_109 := push 1489 pkg0_108
private def pkg0_110 := push 1499 pkg0_109
private def pkg0_111 := push 1523 pkg0_110
private def pkg0_112 := push 1543 pkg0_111
private def pkg0_113 := push 1553 pkg0_112
private def pkg0_114 := push 1567 pkg0_113
private def pkg0_115 := push 1579 pkg0_114
private def pkg0_116 := push 1597 pkg0_115
private theorem final0 : Pack false 1597 92255 := pkg0_116
private theorem seedPack1 : Pack true 61 265 := by
  refine ⟨seed1,by decide,by decide,?_⟩
  intro n hl hu; exact seed1OK n (by omega) (by omega)
private def pkg1_0 := push 71 seedPack1
private def pkg1_1 := push 79 pkg1_0
private def pkg1_2 := push 89 pkg1_1
private def pkg1_3 := push 101 pkg1_2
private def pkg1_4 := push 107 pkg1_3
private def pkg1_5 := push 113 pkg1_4
private def pkg1_6 := push 131 pkg1_5
private def pkg1_7 := push 139 pkg1_6
private def pkg1_8 := push 151 pkg1_7
private def pkg1_9 := push 163 pkg1_8
private def pkg1_10 := push 173 pkg1_9
private def pkg1_11 := push 181 pkg1_10
private def pkg1_12 := push 193 pkg1_11
private def pkg1_13 := push 199 pkg1_12
private def pkg1_14 := push 223 pkg1_13
private def pkg1_15 := push 229 pkg1_14
private def pkg1_16 := push 239 pkg1_15
private def pkg1_17 := push 251 pkg1_16
private def pkg1_18 := push 263 pkg1_17
private def pkg1_19 := push 271 pkg1_18
private def pkg1_20 := push 281 pkg1_19
private def pkg1_21 := push 293 pkg1_20
private def pkg1_22 := push 311 pkg1_21
private def pkg1_23 := push 317 pkg1_22
private def pkg1_24 := push 337 pkg1_23
private def pkg1_25 := push 349 pkg1_24
private def pkg1_26 := push 359 pkg1_25
private def pkg1_27 := push 373 pkg1_26
private def pkg1_28 := push 383 pkg1_27
private def pkg1_29 := push 397 pkg1_28
private def pkg1_30 := push 409 pkg1_29
private def pkg1_31 := push 421 pkg1_30
private def pkg1_32 := push 433 pkg1_31
private def pkg1_33 := push 443 pkg1_32
private def pkg1_34 := push 457 pkg1_33
private def pkg1_35 := push 463 pkg1_34
private def pkg1_36 := push 479 pkg1_35
private def pkg1_37 := push 491 pkg1_36
private def pkg1_38 := push 503 pkg1_37
private def pkg1_39 := push 521 pkg1_38
private def pkg1_40 := push 541 pkg1_39
private def pkg1_41 := push 557 pkg1_40
private def pkg1_42 := push 569 pkg1_41
private def pkg1_43 := push 577 pkg1_42
private def pkg1_44 := push 593 pkg1_43
private def pkg1_45 := push 601 pkg1_44
private def pkg1_46 := push 613 pkg1_45
private def pkg1_47 := push 619 pkg1_46
private def pkg1_48 := push 641 pkg1_47
private def pkg1_49 := push 647 pkg1_48
private def pkg1_50 := push 659 pkg1_49
private def pkg1_51 := push 673 pkg1_50
private def pkg1_52 := push 683 pkg1_51
private def pkg1_53 := push 701 pkg1_52
private def pkg1_54 := push 719 pkg1_53
private def pkg1_55 := push 733 pkg1_54
private def pkg1_56 := push 743 pkg1_55
private def pkg1_57 := push 757 pkg1_56
private def pkg1_58 := push 769 pkg1_57
private def pkg1_59 := push 787 pkg1_58
private def pkg1_60 := push 809 pkg1_59
private def pkg1_61 := push 821 pkg1_60
private def pkg1_62 := push 827 pkg1_61
private def pkg1_63 := push 839 pkg1_62
private def pkg1_64 := push 857 pkg1_63
private def pkg1_65 := push 863 pkg1_64
private def pkg1_66 := push 881 pkg1_65
private def pkg1_67 := push 887 pkg1_66
private def pkg1_68 := push 911 pkg1_67
private def pkg1_69 := push 929 pkg1_68
private def pkg1_70 := push 941 pkg1_69
private def pkg1_71 := push 953 pkg1_70
private def pkg1_72 := push 971 pkg1_71
private def pkg1_73 := push 983 pkg1_72
private def pkg1_74 := push 997 pkg1_73
private def pkg1_75 := push 1013 pkg1_74
private def pkg1_76 := push 1021 pkg1_75
private def pkg1_77 := push 1033 pkg1_76
private def pkg1_78 := push 1049 pkg1_77
private def pkg1_79 := push 1061 pkg1_78
private def pkg1_80 := push 1069 pkg1_79
private def pkg1_81 := push 1091 pkg1_80
private def pkg1_82 := push 1097 pkg1_81
private def pkg1_83 := push 1109 pkg1_82
private def pkg1_84 := push 1123 pkg1_83
private def pkg1_85 := push 1151 pkg1_84
private def pkg1_86 := push 1163 pkg1_85
private def pkg1_87 := push 1181 pkg1_86
private def pkg1_88 := push 1193 pkg1_87
private def pkg1_89 := push 1213 pkg1_88
private def pkg1_90 := push 1223 pkg1_89
private def pkg1_91 := push 1231 pkg1_90
private def pkg1_92 := push 1249 pkg1_91
private def pkg1_93 := push 1277 pkg1_92
private def pkg1_94 := push 1283 pkg1_93
private def pkg1_95 := push 1291 pkg1_94
private def pkg1_96 := push 1301 pkg1_95
private def pkg1_97 := push 1307 pkg1_96
private def pkg1_98 := push 1321 pkg1_97
private def pkg1_99 := push 1361 pkg1_98
private def pkg1_100 := push 1373 pkg1_99
private def pkg1_101 := push 1399 pkg1_100
private def pkg1_102 := push 1423 pkg1_101
private def pkg1_103 := push 1429 pkg1_102
private def pkg1_104 := push 1439 pkg1_103
private def pkg1_105 := push 1451 pkg1_104
private def pkg1_106 := push 1459 pkg1_105
private def pkg1_107 := push 1481 pkg1_106
private def pkg1_108 := push 1487 pkg1_107
private def pkg1_109 := push 1493 pkg1_108
private def pkg1_110 := push 1511 pkg1_109
private def pkg1_111 := push 1531 pkg1_110
private def pkg1_112 := push 1549 pkg1_111
private def pkg1_113 := push 1559 pkg1_112
private def pkg1_114 := push 1571 pkg1_113
private def pkg1_115 := push 1583 pkg1_114
private theorem final1 : Pack true 1583 91451 := pkg1_115
private def Good (x : ℕ) (s : Finset ℕ) :=
  (∀ p ∈ s, p ≤ x ∧ p.Prime) ∧ x.primeCounting ≤ 2*s.card+1602 ∧ 65700 ≤ ∑ i ∈ s, i ∧ Covers s 71 ((∑ i ∈ s, i)-71)
private theorem baseOK : ∃ s t, Good 1600 s ∧ Good 1600 t ∧ Disjoint s t ∧ (1600:ℕ).primeCounting ≤ s.card+t.card+1601 := by
  obtain ⟨s,hs,es,vs⟩ := final0
  obtain ⟨t,ht,et,vt⟩ := final1
  have cnt : (1600:ℕ).primeCounting ≤ 1601 := Nat.count_le _
  refine ⟨s,t,⟨?_,by omega,by omega,?_⟩,⟨?_,by omega,by omega,?_⟩,?_,by omega⟩
  · intro p h; have := hs p h; exact ⟨by omega,this.2.2⟩
  · rwa [es]
  · intro p h; have := ht p h; exact ⟨by omega,this.2.2⟩
  · rwa [et]
  · refine Finset.disjoint_left.mpr (fun {p} hp hq => ?_); have := (hs p hp).1; have := (ht p hq).1; grind
private def Inv (x : ℕ) := ∃ s t, Good x s ∧ Good x t ∧ Disjoint s t ∧ x.primeCounting ≤ s.card+t.card+1601
private theorem addSide {x : ℕ} {s t : Finset ℕ} (hs : Good x s) (ht : Good x t) (hd : Disjoint s t) (hb : x.primeCounting ≤ s.card+t.card+1601) (hle : s.card ≤ t.card) (hp : (x+1).Prime) (he : (x+1).primeCounting = x.primeCounting+1) : Inv (x+1) := by
  obtain ⟨hs1,hs2,hs3,hs4⟩ := hs
  obtain ⟨ht1,ht2,ht3,ht4⟩ := ht
  have hn : x+1 ∉ s := fun h => by have := (hs1 _ h).1; omega
  have hm : x+1 ∉ t := fun h => by have := (ht1 _ h).1; omega
  have hw : x+142 ≤ ∑ i ∈ s, i := by
    by_cases hx : x < 65536
    · omega
    · have := largeWidth x (by omega) s hs2; omega
  have hcov := extend hs4 hn (show x+1+71 ≤ ((∑ i ∈ s, i)-71)+1 by omega)
  refine ⟨insert (x+1) s,t,⟨?_,?_,?_,?_⟩,⟨?_,?_,ht3,ht4⟩,?_,?_⟩
  · intro p h; rcases Finset.mem_insert.mp h with rfl|hh
    · exact ⟨le_rfl,hp⟩
    · exact ⟨(hs1 _ hh).1.trans (by omega),(hs1 _ hh).2⟩
  · rw [Finset.card_insert_of_notMem hn,he]; omega
  · rw [Finset.sum_insert hn]; omega
  · rw [Finset.sum_insert hn]; convert hcov using 1 <;> omega
  · intro p h; exact ⟨(ht1 _ h).1.trans (by omega),(ht1 _ h).2⟩
  · omega
  · exact Finset.disjoint_insert_left.mpr ⟨hm,hd⟩
  · rw [Finset.card_insert_of_notMem hn,he]; omega
private theorem succInv {x : ℕ} (h : Inv x) : Inv (x+1) := by
  obtain ⟨s,t,hs,ht,hd,hb⟩ := h
  have eqn := Nat.primesLE_succ x
  by_cases hp : (x+1).Prime
  · simp only [if_pos hp] at eqn
    have he := congrArg Finset.card eqn
    rw [Nat.primesLE_card_eq_primeCounting,Finset.card_insert_of_notMem (Nat.notMem_primesLE x),Nat.primesLE_card_eq_primeCounting] at he
    rcases le_total s.card t.card with h|h
    · exact addSide hs ht hd hb h hp he
    · exact addSide ht hs hd.symm (by omega) h hp he
  · simp only [if_neg hp] at eqn
    have he := congrArg Finset.card eqn
    simp only [Nat.primesLE_card_eq_primeCounting] at he
    have carry : ∀ a, Good x a → Good (x+1) a := by
      rintro a ⟨ha,hb,hc,hd⟩
      exact ⟨fun p h => ⟨(ha _ h).1.trans (by omega),(ha _ h).2⟩, by omega,hc,hd⟩
    exact ⟨s,t,carry _ hs,carry _ ht,hd,by omega⟩
private theorem solve (h0 : Inv 1600) (n : ℕ) (hn : 27 < n) : ∃ S T : Finset ℕ, Disjoint S T ∧ (∀ p ∈ S, p.Prime) ∧ (∀ p ∈ T, p.Prime) ∧ ∑ p ∈ S, p = n ∧ ∑ p ∈ T, p = n := by
  by_cases hl : n ≤ 70
  · exact small n hn hl
  let x := n+65536
  have hx : 1600 ≤ x := by dsimp [x]; omega
  have hh : Inv x := Nat.le_induction h0 (fun _ _ ih => succInv ih) x hx
  obtain ⟨s,t,hs,ht,hd,_⟩ := hh
  have pick : ∀ a, Good x a → ∃ u ⊆ a, ∑ i ∈ u, i = n := by
    rintro a ⟨_,hc,_,hv⟩
    have hw := largeWidth x (by dsimp [x]; omega) a hc
    apply hv n (by omega); dsimp [x] at hw; omega
  obtain ⟨u,hu,eu⟩ := pick _ hs
  obtain ⟨v,hv,ev⟩ := pick _ ht
  exact ⟨u,v,hd.mono hu hv,fun _ h => (hs.1 _ (hu h)).2,fun _ h => (ht.1 _ (hv h)).2,eu,ev⟩
end A382871

theorem OMA.solution : type_of% @OMA.S_oeis_a382871.main := A382871.solve A382871.baseOK
