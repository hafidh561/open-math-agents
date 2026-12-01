import OMAReductions.R_Erdos1135_erdos_1135_R1_H2_R2
import Mathlib

/-! Stopping-time certificates: for `n = 1024 q + r` the first iterates are linear in `q` with
parities fixed by `r`, and the last one is below `n`. -/

namespace OMA.C1135

lemma sE {v w : ℕ} (h : v = 2 * w) : CollatzConjecture.collatzStep v = w := by
  subst h; simp [CollatzConjecture.collatzStep]

lemma sO {v w : ℕ} (h : v = 2 * w + 1) :
    CollatzConjecture.collatzStep v = 3 * v + 1 := by
  subst h
  have : ¬ Even (2 * w + 1) := by rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one w
  simp [CollatzConjecture.collatzStep, this]

/-- One step of the affine Collatz chain, starting from `a * q + b` with `a` even. -/
private def st (a b : ℕ) : ℕ × ℕ :=
  if b % 2 = 0 then (a / 2, b / 2) else (3 * a, 3 * b + 1)

private def stP (p : ℕ × ℕ) : ℕ × ℕ := st p.1 p.2

private lemma st_even {a b : ℕ} (hb : b % 2 = 0) : st a b = (a / 2, b / 2) := by
  simp [st, hb]

private lemma st_odd {a b : ℕ} (hb : b % 2 ≠ 0) : st a b = (3 * a, 3 * b + 1) := by
  simp [st, hb]

private lemma st_step {a b q : ℕ} (ha : a % 2 = 0) :
    CollatzConjecture.collatzStep (a * q + b) = (st a b).1 * q + (st a b).2 := by
  have ha' : a = 2 * (a / 2) := by omega
  by_cases hb : b % 2 = 0
  · rw [st_even hb]
    have h1 : a * q + b = 2 * ((a / 2) * q + b / 2) := by
      conv_lhs => rw [ha', show b = 2 * (b / 2) from by omega]
      ring
    rw [h1, sE (v := 2 * ((a / 2) * q + b / 2)) (w := (a / 2) * q + b / 2) (by ring)]
  · rw [st_odd hb]
    have h1 : a * q + b = 2 * ((a / 2) * q + b / 2) + 1 := by
      conv_lhs => rw [ha', show b = 2 * (b / 2) + 1 from by omega]
      ring
    rw [h1, sO (v := 2 * ((a / 2) * q + b / 2) + 1) (w := (a / 2) * q + b / 2) (by ring)]
    conv_rhs => rw [ha', show b = 2 * (b / 2) + 1 from by omega]
    ring

private lemma iter_step (m : ℕ) (p : ℕ × ℕ) (q : ℕ)
    (h : ∀ j < m, (stP^[j] p).1 % 2 = 0) :
    CollatzConjecture.collatzStep^[m] (p.1 * q + p.2)
      = (stP^[m] p).1 * q + (stP^[m] p).2 := by
  induction m generalizing p q with
  | zero => simp
  | succ m ih =>
      rw [Function.iterate_succ_apply']
      rw [ih p q (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self m)))]
      rw [st_step (a := (stP^[m] p).1) (b := (stP^[m] p).2) (q := q)
        (h m (Nat.lt_succ_self m))]
      rw [Function.iterate_succ_apply']
      rfl

lemma d10_287 (n : ℕ) (h : n % 1024 = 287) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 1024 * q + 287 := ⟨n / 1024, by omega⟩
  have hp : stP^[16] (1024, 287) = (729, 205) := by decide
  have he := iter_step 16 (1024, 287) q (by decide)
  rw [hp] at he
  exact ⟨16, by rw [hq, he]; omega⟩

lemma d10_347 (n : ℕ) (h : n % 1024 = 347) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 1024 * q + 347 := ⟨n / 1024, by omega⟩
  have hp : stP^[16] (1024, 347) = (729, 248) := by decide
  have he := iter_step 16 (1024, 347) q (by decide)
  rw [hp] at he
  exact ⟨16, by rw [hq, he]; omega⟩

lemma d10_367 (n : ℕ) (h : n % 1024 = 367) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 1024 * q + 367 := ⟨n / 1024, by omega⟩
  have hp : stP^[16] (1024, 367) = (729, 262) := by decide
  have he := iter_step 16 (1024, 367) q (by decide)
  rw [hp] at he
  exact ⟨16, by rw [hq, he]; omega⟩

lemma d10_423 (n : ℕ) (h : n % 1024 = 423) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 1024 * q + 423 := ⟨n / 1024, by omega⟩
  have hp : stP^[16] (1024, 423) = (729, 302) := by decide
  have he := iter_step 16 (1024, 423) q (by decide)
  rw [hp] at he
  exact ⟨16, by rw [hq, he]; omega⟩

lemma d10_507 (n : ℕ) (h : n % 1024 = 507) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 1024 * q + 507 := ⟨n / 1024, by omega⟩
  have hp : stP^[16] (1024, 507) = (729, 362) := by decide
  have he := iter_step 16 (1024, 507) q (by decide)
  rw [hp] at he
  exact ⟨16, by rw [hq, he]; omega⟩

lemma d10_575 (n : ℕ) (h : n % 1024 = 575) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 1024 * q + 575 := ⟨n / 1024, by omega⟩
  have hp : stP^[16] (1024, 575) = (729, 410) := by decide
  have he := iter_step 16 (1024, 575) q (by decide)
  rw [hp] at he
  exact ⟨16, by rw [hq, he]; omega⟩

lemma d10_583 (n : ℕ) (h : n % 1024 = 583) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 1024 * q + 583 := ⟨n / 1024, by omega⟩
  have hp : stP^[16] (1024, 583) = (729, 416) := by decide
  have he := iter_step 16 (1024, 583) q (by decide)
  rw [hp] at he
  exact ⟨16, by rw [hq, he]; omega⟩

lemma d10_735 (n : ℕ) (h : n % 1024 = 735) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 1024 * q + 735 := ⟨n / 1024, by omega⟩
  have hp : stP^[16] (1024, 735) = (729, 524) := by decide
  have he := iter_step 16 (1024, 735) q (by decide)
  rw [hp] at he
  exact ⟨16, by rw [hq, he]; omega⟩

lemma d10_815 (n : ℕ) (h : n % 1024 = 815) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 1024 * q + 815 := ⟨n / 1024, by omega⟩
  have hp : stP^[16] (1024, 815) = (729, 581) := by decide
  have he := iter_step 16 (1024, 815) q (by decide)
  rw [hp] at he
  exact ⟨16, by rw [hq, he]; omega⟩

lemma d10_923 (n : ℕ) (h : n % 1024 = 923) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 1024 * q + 923 := ⟨n / 1024, by omega⟩
  have hp : stP^[16] (1024, 923) = (729, 658) := by decide
  have he := iter_step 16 (1024, 923) q (by decide)
  rw [hp] at he
  exact ⟨16, by rw [hq, he]; omega⟩

lemma d10_975 (n : ℕ) (h : n % 1024 = 975) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 1024 * q + 975 := ⟨n / 1024, by omega⟩
  have hp : stP^[16] (1024, 975) = (729, 695) := by decide
  have he := iter_step 16 (1024, 975) q (by decide)
  rw [hp] at he
  exact ⟨16, by rw [hq, he]; omega⟩

lemma d10_999 (n : ℕ) (h : n % 1024 = 999) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 1024 * q + 999 := ⟨n / 1024, by omega⟩
  have hp : stP^[16] (1024, 999) = (729, 712) := by decide
  have he := iter_step 16 (1024, 999) q (by decide)
  rw [hp] at he
  exact ⟨16, by rw [hq, he]; omega⟩

end OMA.C1135

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H2_R2.H1 := by
  intro n _ _ _ hr
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h
  · exact OMA.C1135.d10_287 n h
  · exact OMA.C1135.d10_347 n h
  · exact OMA.C1135.d10_367 n h
  · exact OMA.C1135.d10_423 n h
  · exact OMA.C1135.d10_507 n h
  · exact OMA.C1135.d10_575 n h
  · exact OMA.C1135.d10_583 n h
  · exact OMA.C1135.d10_735 n h
  · exact OMA.C1135.d10_815 n h
  · exact OMA.C1135.d10_923 n h
  · exact OMA.C1135.d10_975 n h
  · exact OMA.C1135.d10_999 n h
