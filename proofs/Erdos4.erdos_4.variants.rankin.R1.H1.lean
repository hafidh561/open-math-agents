import OMAReductions.R_Erdos4_erdos_4_variants_rankin_R1

open Real

/-!
# Rankin's covering by small primes

Apply the partial covering lemma at x = y/(16 log y). Chebyshev's lower
bound supplies more unused primes up to y than there are surviving
offsets. Assign one prime to each survivor, then combine the residues
with the Chinese remainder theorem.

The partial covering estimates are excerpted from OpenAI's
LongGapsBetweenPrimes.lean, commit 03a1190d0bc5502d9f54eeb60ad3e45e22b0df0b.
Their Apache 2.0 license is reproduced below.
-/

/-

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
namespace LongGapsBetweenPrimes
noncomputable section

/-- The initial zero-residue sieve leaves only primes and z-smooth integers. -/
theorem q0 {n H : ℕ} {x w z : ℝ}
    (hn : 1 ≤ n) (hnH : n ≤ H) (hx : 0 < x) (hsmall : 2 * (H : ℝ) < x * w)
    (hsurvives : ∀ p : ℕ, p.Prime → ((p : ℝ) ≤ w ∨ (z < p ∧ (p : ℝ) ≤ x / 2)) → ¬p ∣ n) :
    n.Prime ∨ ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ z := by
  by_cases hprime : n.Prime
  · exact Or.inl hprime
  right
  intro p hp hpn
  by_contra! hpz
  have hpbig : x / 2 < (p : ℝ) := by
    by_contra! hpx
    exact hsurvives p hp (Or.inr ⟨hpz, hpx⟩) hpn
  obtain ⟨k, rfl⟩ := hpn
  have hk1 : k ≠ 1 := by
    intro hk
    simp [hk, hp] at hprime
  obtain ⟨q, hq, hqk⟩ := Nat.exists_prime_and_dvd hk1
  have hqn : q ∣ p * k := dvd_mul_of_dvd_right hqk p
  have hqbig : w < (q : ℝ) := by
    by_contra! hqw
    exact hsurvives q hq (Or.inl hqw) hqn
  have hkn : q ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero (by rintro rfl; simp at hn)) hqk
  have hpkH : (p : ℝ) * k ≤ H := by exact_mod_cast hnH
  have hqk' : (q : ℝ) ≤ k := by exact_mod_cast hkn
  have hp0 : 0 ≤ (p : ℝ) := Nat.cast_nonneg p
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast hq.pos
  nlinarith [mul_le_mul_of_nonneg_left hqk' hp0,
    mul_lt_mul_of_pos_right hpbig hq0,
    mul_lt_mul_of_pos_left hqbig hx]

/-- Elements of `S` avoiding the selected residue classes. -/
def q1 (S ps : Finset ℕ) (a : ℕ → ℕ) : Finset ℕ :=
  S.filter fun n => ∀ p ∈ ps, n % p ≠ a p

/-- The greedy product bound in (2.1), before applying Mertens' estimate. -/
theorem q2 (S ps : Finset ℕ) (hpos : ∀ p ∈ ps, 0 < p) :
    ∃ a : ℕ → ℕ, (∀ p ∈ ps, a p < p) ∧
      ((q1 S ps a).card : ℝ) ≤ (S.card : ℝ) * ∏ p ∈ ps, (1 - 1 / (p : ℝ)) := by
  classical
  induction ps using Finset.induction_on with
  | empty =>
      exact ⟨fun _ => 0, by simp, by simp [q1]⟩
  | @insert p ps hp ih =>
      have hp0 : 0 < p := hpos p (Finset.mem_insert_self p ps)
      have hpR : 0 < (p : ℝ) := by exact_mod_cast hp0
      obtain ⟨a, ha, hcard⟩ := ih (fun q hq => hpos q (Finset.mem_insert_of_mem hq))
      let T := q1 S ps a
      have hsum : (∑ r ∈ Finset.range p,
          ((T.filter fun n => n % p = r).card : ℝ)) = T.card := by
        exact_mod_cast (Finset.card_eq_sum_card_fiberwise
          (f := fun n => n % p) (s := T) (t := Finset.range p)
          (by intro n _; exact Finset.mem_range.mpr (Nat.mod_lt n hp0))).symm
      obtain ⟨r, hr, hlarge⟩ : ∃ r ∈ Finset.range p,
          (T.card : ℝ) / p ≤ ((T.filter fun n => n % p = r).card : ℝ) := by
        apply Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.mpr hp0.ne')
        rw [hsum]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        exact le_of_eq (by field_simp)
      have hsplit : ((T.filter fun n => n % p = r).card : ℝ) +
          ((T.filter fun n => n % p ≠ r).card : ℝ) = T.card := by
        exact_mod_cast T.card_filter_add_card_filter_not (fun n => n % p = r)
      have hstep : ((T.filter fun n => n % p ≠ r).card : ℝ) ≤
          (T.card : ℝ) * (1 - 1 / (p : ℝ)) := by
        rw [div_eq_mul_inv] at hlarge
        simp only [one_div]
        nlinarith
      refine ⟨Function.update a p r, ?_, ?_⟩
      · intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · simpa using Finset.mem_range.mp hr
        · simpa [Function.update_of_ne (ne_of_mem_of_not_mem hq hp)] using ha q hq
      · have hsurvivors : q1 S (insert p ps) (Function.update a p r) =
            T.filter (fun n => n % p ≠ r) := by
          have hupdate : ∀ q ∈ ps, Function.update a p r q = a q := by
            intro q hq
            exact Function.update_of_ne (ne_of_mem_of_not_mem hq hp) r a
          ext n
          simp (config := { contextual := true }) only [q1, Finset.mem_filter,
            Finset.mem_insert, forall_eq_or_imp, Function.update_self, T, hupdate]
          tauto
        rw [hsurvivors, Finset.prod_insert hp]
        calc
          _ ≤ (T.card : ℝ) * (1 - 1 / (p : ℝ)) := hstep
          _ ≤ ((S.card : ℝ) * ∏ q ∈ ps, (1 - 1 / (q : ℝ))) *
              (1 - 1 / (p : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard (by
              have : (1 : ℝ) ≤ p := by exact_mod_cast hp0
              exact sub_nonneg.mpr ((div_le_one hpR).mpr this))
          _ = _ := by ring

/-- The logarithms of distinct prime divisors sum to at most `log n`. -/
lemma q3 {n N : ℕ} (hn : 0 < n) (hnN : n ≤ N) :
    (∑ p ∈ N.primesLE, if p ∣ n then log p else 0) ≤ log n := by
  have hfilter : N.primesLE.filter (fun p => p ∣ n) = n.primeFactors := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesLE, Nat.mem_primeFactors]
    exact ⟨fun h => ⟨h.1.2, h.2, hn.ne'⟩,
      fun h => ⟨⟨(Nat.le_of_dvd hn h.2.1).trans hnN, h.1⟩, h.2.1⟩⟩
  rw [← Finset.sum_filter, hfilter, ← log_prod (fun p hp =>
    Nat.cast_ne_zero.mpr (Nat.mem_primeFactors.mp hp).1.ne_zero)]
  apply log_le_log
  · exact Finset.prod_pos fun p hp =>
      Nat.cast_pos.mpr (Nat.mem_primeFactors.mp hp).1.pos
  · rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

/-- An elementary upper bound for the logarithmically weighted prime harmonic sum. -/
theorem q4 {N : ℕ} (hN : 1 ≤ N) :
    (∑ p ∈ N.primesLE, log p / p) ≤ log N + log 4 := by
  classical
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hcount (p : ℕ) (_hp : p ∈ N.primesLE) :
      (N : ℝ) / p - 1 ≤ (N / p : ℕ) := by
    simpa only [Nat.floor_div_natCast, Nat.floor_natCast] using
      (Nat.sub_one_lt_floor ((N : ℝ) / p)).le
  have hsum : (∑ p ∈ N.primesLE, ((N / p : ℕ) : ℝ) * log p) ≤
      (N : ℝ) * log N := by
    calc
      _ = ∑ p ∈ N.primesLE, ∑ n ∈ Finset.range N,
          if p ∣ n + 1 then log p else 0 := by
        apply Finset.sum_congr rfl
        intro p _
        rw [← Nat.card_multiples N p, ← Finset.sum_boole]
        simp only [Finset.sum_mul, ite_mul, one_mul, zero_mul]
      _ = ∑ n ∈ Finset.range N, ∑ p ∈ N.primesLE,
          if p ∣ n + 1 then log p else 0 := Finset.sum_comm
      _ ≤ ∑ n ∈ Finset.range N, log N := by
        apply Finset.sum_le_sum
        intro n hn
        have hnN : n + 1 ≤ N := by simpa using Finset.mem_range.mp hn
        exact (q3 (by omega : 0 < n + 1) hnN).trans
          (log_le_log (by positivity) (by exact_mod_cast hnN))
      _ = (N : ℝ) * log N := by simp
  have hlower : (N : ℝ) * (∑ p ∈ N.primesLE, log p / p) -
      Chebyshev.theta N ≤ (N : ℝ) * log N := by
    apply le_trans _ hsum
    rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro p hp
    have h := mul_le_mul_of_nonneg_right (hcount p hp)
      (Nat.mem_primesLE.mp hp).2.log_pos.le
    calc
      (N : ℝ) * (log p / p) - log p =
        ((N : ℝ) / p - 1) * log p := by ring
      _ ≤ _ := h
  have htheta := Chebyshev.theta_le_log4_mul_x hNr.le
  apply (mul_le_mul_iff_right₀ hNr).mp
  nlinarith

/-- The finite Euler product over primes at most N. -/
def q5 (N : ℕ) (σ : ℝ) : ℝ :=
  ∏ p ∈ N.primesLE, (1 - (p : ℝ) ^ (-σ))⁻¹

/-- The multiplicative weight `n ↦ n ^ (-σ)`. -/
def q6 (σ : ℝ) : ℕ →* ℝ where
  toFun n := (n : ℝ) ^ (-σ)
  map_one' := by simp
  map_mul' a b := by
    simp only [Nat.cast_mul]
    exact mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The weighted sum over smooth numbers is bounded by the finite Euler product. -/
lemma q7 {N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (S : Finset ℕ) (hS : ∀ n ∈ S, n ∈ (N + 1).smoothNumbers) :
    (∑ n ∈ S, (n : ℝ) ^ (-σ)) ≤ q5 N σ := by
  classical
  have hprime {p : ℕ} (hp : p.Prime) : ‖q6 σ p‖ < 1 := by
    change ‖(p : ℝ) ^ (-σ)‖ < 1
    rw [norm_eq_abs, abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg p) _)]
    exact rpow_lt_one_of_one_lt_of_neg
      (by exact_mod_cast hp.one_lt) (neg_neg_of_pos hσ)
  have hsum :=
    (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
      (f := q6 σ) hprime (N + 1)).2
  rw [← Finset.sum_subtype_of_mem _ hS]
  exact sum_le_hasSum _ (fun n _ => rpow_nonneg (Nat.cast_nonneg _) _) hsum

/-- The lower half of the weak Mertens product estimate. -/
theorem q8 (N : ℕ) : log N ≤ q5 N 1 := by
  have h := q7 (N := N) (by norm_num : (0 : ℝ) < 1)
    (Finset.Icc 1 N) (fun n hn => Nat.mem_smoothNumbers_of_lt
      (by have := Finset.mem_Icc.mp hn; omega)
      (by have := Finset.mem_Icc.mp hn; omega))
  have hlog := log_le_harmonic_floor (N : ℝ) (Nat.cast_nonneg _)
  rw [Nat.floor_natCast, harmonic_eq_sum_Icc] at hlog
  simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hlog
  simp only [rpow_neg_one] at h
  exact hlog.trans h

/-- The elementary zeta-function bound obtained by integrating t^(-σ). -/
theorem q9 {σ : ℝ} (hσ : 1 < σ) :
    (∑' n : ℕ, ((n : ℝ) + 1) ^ (-σ)) ≤ 1 + 1 / (σ - 1) := by
  have hexp : -σ < -1 := neg_lt_neg hσ
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-σ)) (Set.Ici 1) := by
    intro x hx y _ hxy
    exact rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hx) hxy (by linarith)
  have htail := AntitoneOn.tsum_comp_add_le_integral 1 (by simpa using hanti)
    (integrableOn_Ioi_rpow_of_lt hexp (by norm_num))
    (fun x hx => rpow_nonneg (le_of_lt (lt_trans (by norm_num) hx)) _)
  rw [integral_Ioi_rpow_of_lt hexp (by norm_num), Nat.cast_one, one_rpow,
    show -σ + 1 = -(σ - 1) by ring, neg_div_neg_eq] at htail
  have hs : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-σ)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (summable_nat_rpow.mpr hexp)
  rw [hs.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_add, one_rpow]
  apply add_le_add le_rfl
  simpa only [Nat.cast_add, Nat.cast_one] using htail

/-- For `σ > 1`, the finite Euler product is at most `1 + 1 / (σ - 1)`. -/
lemma q10 {σ : ℝ} (hσ : 1 < σ) (N : ℕ) :
    q5 N σ ≤ 1 + 1 / (σ - 1) := by
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) :=
    summable_nat_rpow.mpr (by linarith)
  have ht := Summable.tsum_subtype_le (fun n : ℕ => (n : ℝ) ^ (-σ))
    ((N + 1).smoothNumbers) (fun n => rpow_nonneg (Nat.cast_nonneg _) _) hs
  have hseries := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := q6 σ) (fun {p} hp => by
      change ‖(p : ℝ) ^ (-σ)‖ < 1
      rw [norm_eq_abs, abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg _) _)]
      exact rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt)
        (by linarith)) (N + 1)).2
  change HasSum (fun n : (N + 1).smoothNumbers => (n.val : ℝ) ^ (-σ))
    (q5 N σ) at hseries
  rw [hseries.tsum_eq] at ht
  rw [hs.tsum_eq_zero_add, Nat.cast_zero, zero_rpow (by linarith : -σ ≠ 0), zero_add] at ht
  simp only [Nat.cast_add, Nat.cast_one] at ht
  exact ht.trans (q9 hσ)

/-- Compare an Euler factor at exponent one with its shift by `r`. -/
lemma q11 {p r : ℝ} (hp : 2 ≤ p) (hr : 0 ≤ r) :
    (1 - p ^ (-(1 : ℝ)))⁻¹ ≤
      (1 - p ^ (-(1 + r)))⁻¹ * exp (2 * r * log p / p) := by
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp
  have hp1 : 1 < p := lt_of_lt_of_le (by norm_num) hp
  have hden : 0 < 1 - p ^ (-(1 + r)) := sub_pos.mpr
    (rpow_lt_one_of_one_lt_of_neg hp1 (by linarith))
  have hpm : 0 < p - 1 := sub_pos.mpr hp1
  have hlog : 0 ≤ r * log p := mul_nonneg hr (log_pos hp1).le
  have hpow : 1 - p ^ (-r) ≤ r * log p := by
    rw [rpow_def_of_pos hp0]
    have h := add_one_le_exp (log p * -r)
    nlinarith
  rw [rpow_neg_one, ← div_eq_inv_mul]
  apply (le_div_iff₀ hden).mpr
  rw [← div_eq_inv_mul]
  calc
    (1 - p ^ (-(1 + r))) / (1 - p⁻¹) =
        1 + (1 - p ^ (-r)) / (p - 1) := by
      rw [neg_add, rpow_add hp0, rpow_neg_one]
      field_simp
      ring
    _ ≤ 1 + (r * log p) / (p - 1) :=
      add_le_add le_rfl (div_le_div_of_nonneg_right hpow hpm.le)
    _ ≤ 1 + 2 * r * log p / p := by
      apply add_le_add le_rfl
      apply (div_le_div_iff₀ hpm hp0).mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hp) hlog]
    _ ≤ exp (2 * r * log p / p) := by
      simpa [add_comm] using add_one_le_exp (2 * r * log p / p)

/-- Moving the Euler product to the right of its pole has bounded cost. -/
theorem q12 (N : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    q5 N 1 ≤ q5 N (1 + r) *
      exp (2 * r * ∑ p ∈ N.primesLE, log p / p) := by
  unfold q5
  calc
    _ ≤ ∏ p ∈ N.primesLE,
        (1 - (p : ℝ) ^ (-(1 + r)))⁻¹ * exp (2 * r * log p / p) := by
      apply Finset.prod_le_prod
      · intro p hp
        apply inv_nonneg.mpr
        apply sub_nonneg.mpr
        exact (rpow_lt_one_of_one_lt_of_neg
          (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt)
          (by norm_num : -(1 : ℝ) < 0)).le
      · intro p hp
        exact q11
          (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le) hr
    _ = _ := by
      simp_rw [mul_div_assoc]
      rw [Finset.prod_mul_distrib, ← exp_sum, ← Finset.mul_sum]

/-- An explicit weak Mertens upper bound, sufficient throughout the proof. -/
theorem q13 {N : ℕ} (hN : 2 ≤ N) :
    q5 N 1 ≤ exp 6 * (1 + log N) := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 0 < log N := log_pos (by linarith)
  have hlog4 : log 4 ≤ 2 * log N := by
    simpa only [log_pow, Nat.cast_ofNat] using
      log_le_log (by norm_num : (0 : ℝ) < 4)
        (show (4 : ℝ) ≤ (N : ℝ) ^ 2 by nlinarith)
  have hsum : (∑ p ∈ N.primesLE, log p / p) ≤ 3 * log N := by
    linarith [q4 (by omega : 1 ≤ N)]
  have hcost : 2 * (log N)⁻¹ * (∑ p ∈ N.primesLE, log p / p) ≤ 6 := by
    calc
      _ ≤ 2 * (log N)⁻¹ * (3 * log N) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 6 := by field_simp; norm_num
  have hzeta : q5 N (1 + (log N)⁻¹) ≤ 1 + log N := by
    simpa using q10
      (lt_add_of_pos_right 1 (inv_pos.mpr hlog)) N
  calc
    _ ≤ q5 N (1 + (log N)⁻¹) *
        exp (2 * (log N)⁻¹ * ∑ p ∈ N.primesLE, log p / p) :=
      q12 N (inv_nonneg.mpr hlog.le)
    _ ≤ (1 + log N) * exp 6 :=
      mul_le_mul hzeta (exp_le_exp.mpr hcost) (exp_nonneg _) (by positivity)
    _ = _ := mul_comm _ _

/-- The finite Euler product is positive at every positive exponent. -/
lemma q14 (N : ℕ) {σ : ℝ} (hσ : 0 < σ) : 0 < q5 N σ := by
  apply Finset.prod_pos
  intro p hp
  exact inv_pos.mpr (sub_pos.mpr (rpow_lt_one_of_one_lt_of_neg
    (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt) (by linarith)))

/-- Primes in the interval `(Z, Y]`. -/
def q15 (Z Y : ℕ) : Finset ℕ := Y.primesLE \ Z.primesLE

/-- Every auxiliary prime is prime. -/
lemma q16 {Z Y p : ℕ} (hp : p ∈ q15 Z Y) : p.Prime :=
  (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2

/-- Membership in the auxiliary primes means primality and `Z < p ≤ Y`. -/
lemma q17 {Z Y p : ℕ} :
    p ∈ q15 Z Y ↔ p.Prime ∧ Z < p ∧ p ≤ Y := by
  simp only [q15, Finset.mem_sdiff, Nat.mem_primesLE, not_and_or, not_le]
  tauto

/-- Split the Euler product at the lower cutoff `Z`. -/
lemma q18 {Z Y : ℕ} (hZY : Z ≤ Y) (σ : ℝ) :
    (∏ p ∈ q15 Z Y, (1 - (p : ℝ) ^ (-σ))⁻¹) * q5 Z σ =
      q5 Y σ := Finset.prod_sdiff (Nat.primesLE_mono hZY)

/-- An explicit absolute moment bound from a lower bound on the normalizer. -/
def q19 (b : ℝ) : ℝ :=
  exp 2 + 2 * exp 6 * exp (6 * exp 2) / b

/-- The absolute moment bound divided by the normalizer lower bound. -/
def q20 (b : ℝ) : ℝ := q19 b / b

/-- The absolute moment bound is positive for positive `b`. -/
lemma q21 {b : ℝ} (hb : 0 < b) : 0 < q19 b := by
  unfold q19
  positivity

/-- The coefficient control constant is positive for positive `b`. -/
lemma q22 {b : ℝ} (hb : 0 < b) : 0 < q20 b :=
  div_pos (q21 hb) hb

/-- A fixed positive lower bound used for the sieve normalizer. -/
def q23 : ℝ := 1 / (100 * exp 6)

/-- The fixed normalizer lower bound is positive. -/
lemma q24 : 0 < q23 := by
  unfold q23
  positivity

/-- A common constant controlling the coefficient moments. -/
def q25 : ℝ :=
  1 + q19 q23 + q20 q23

/-- The common coefficient constant exceeds one. -/
lemma q26 : 1 < q25 := by
  unfold q25
  linarith [q21 q24,
    q22 q24]

/-- The density threshold for simultaneously hitting all root families. -/
def q27 : ℝ := 1 / (64 * q25)

/-- The simultaneous-root density threshold is positive. -/
lemma q28 : 0 < q27 := by
  exact one_div_pos.mpr (mul_pos (by norm_num) (zero_lt_one.trans q26))

/-- The simultaneous-root density threshold is less than one half. -/
lemma q29 : q27 < 1 / 2 := by
  unfold q27
  apply one_div_lt_one_div_of_lt (by norm_num)
  linarith [q26]

/-- A uniform geometric factor for the smooth-number estimate. -/
def q30 : ℝ := (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹

/-- The smooth Euler constant is positive. -/
lemma q31 : 0 < q30 := by
  exact inv_pos.mpr (sub_pos.mpr
    (rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)))

/-- The scale constant used to choose the smoothness cutoff and tilt. -/
def q32 : ℝ := 3 * q30 + 10

/-- The smoothness scale constant is positive. -/
lemma q33 : 0 < q32 := by
  unfold q32
  linarith [q31]

/-- Bound the cost of shifting an Euler factor to exponent `1 - t`. -/
lemma q34 {p t : ℝ} (hp : 2 ≤ p) (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) :
    (1 - p ^ (-(1 - t)))⁻¹ ≤ (1 - p ^ (-(1 : ℝ)))⁻¹ *
      exp (q30 * (p ^ t - 1) / p) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hpow : p ^ (-(1 - t)) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    calc
      _ ≤ p ^ (-(1 / 2 : ℝ)) :=
        rpow_le_rpow_of_exponent_le hp1 (by linarith)
      _ ≤ _ := rpow_le_rpow_of_nonpos (by norm_num) hp (by norm_num)
  have hcden : 0 < 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
    sub_pos.mpr (rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  have hden : 0 < 1 - p ^ (-(1 - t)) := by linarith
  have hnum : 0 ≤ p ^ t - 1 := sub_nonneg.mpr (one_le_rpow hp1 ht)
  have hsplit : p ^ (-(1 - t)) = p ^ t / p := by
    rw [show -(1 - t) = t + -1 by ring, rpow_add hp0, rpow_neg_one,
      div_eq_mul_inv]
  have he : (1 - p⁻¹) * (1 - p ^ (-(1 - t)))⁻¹ =
      1 + ((p ^ t - 1) / p) / (1 - p ^ (-(1 - t))) := by
    have hpt : p ^ t < p := (div_lt_one hp0).mp (by rw [← hsplit]; linarith)
    rw [hsplit]
    field_simp [ne_of_gt hp0, ne_of_gt (sub_pos.mpr hpt)]
    ring
  have hratio : (1 - p⁻¹) * (1 - p ^ (-(1 - t)))⁻¹ ≤
      exp (q30 * (p ^ t - 1) / p) := by
    rw [he]
    calc
      _ ≤ 1 + ((p ^ t - 1) / p) / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) := by
        exact add_le_add le_rfl
          (div_le_div_of_nonneg_left (div_nonneg hnum hp0.le) hcden (by linarith))
      _ = 1 + q30 * (p ^ t - 1) / p := by
        unfold q30
        ring
      _ ≤ _ := by simpa only [add_comm] using
        add_one_le_exp (q30 * (p ^ t - 1) / p)
  rw [rpow_neg_one, inv_mul_eq_div]
  apply (le_div_iff₀ (show 0 < 1 - p⁻¹ by
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith)))).mpr
  simpa only [mul_comm] using hratio

/-- Bound the cost of shifting the Euler product to exponent `1 - t`. -/
lemma q35 (N : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) :
    q5 N (1 - t) ≤ q5 N 1 *
      exp (q30 * ∑ p ∈ N.primesLE, ((p : ℝ) ^ t - 1) / p) := by
  unfold q5
  calc
    _ ≤ ∏ p ∈ N.primesLE, (1 - (p : ℝ) ^ (-(1 : ℝ)))⁻¹ *
        exp (q30 * ((p : ℝ) ^ t - 1) / p) := by
      apply Finset.prod_le_prod
      · intro p hp
        exact inv_nonneg.mpr (sub_nonneg.mpr (rpow_lt_one_of_one_lt_of_neg
          (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt) (by linarith)).le)
      · intro p hp
        exact q34
          (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le) ht ht'
    _ = _ := by
      simp_rw [mul_div_assoc]
      rw [Finset.prod_mul_distrib, ← exp_sum, ← Finset.mul_sum]

/-- A secant bound controls `p ^ t - 1` using the ratio `log p / log z`. -/
lemma q36 {p z t : ℝ} (hp : 1 ≤ p) (hpz : p ≤ z) (hz : 1 < z)
    (ht : 0 ≤ t) : p ^ t - 1 ≤ (log p / log z) * (exp (t * log z) - 1) := by
  rcases ht.eq_or_lt with rfl | _
  · simp
  have hlogz := log_pos hz
  have hratio : log p / log z ≤ 1 :=
    (div_le_one hlogz).mpr (log_le_log (zero_lt_one.trans_le hp) hpz)
  have h := convexOn_exp.2 (Set.mem_univ (t * log z)) (Set.mem_univ 0)
    (div_nonneg (log_nonneg hp) hlogz.le) (sub_nonneg.mpr hratio)
    (show log p / log z + (1 - log p / log z) = 1 by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one] at h
  have harg : log p / log z * (t * log z) = log p * t := by
    field_simp
  rw [harg, ← rpow_def_of_pos (zero_lt_one.trans_le hp)] at h
  linarith

/-- Bound the shifted Euler product using the tilt and the largest prime cutoff. -/
lemma q37 {N : ℕ} {z t : ℝ} (hN : 2 ≤ N) (hNz : (N : ℝ) ≤ z)
    (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) :
    q5 N (1 - t) ≤ q5 N 1 *
      exp (3 * q30 * exp (t * log z)) := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hz : 1 < z := by linarith
  have hlogz := log_pos hz
  have hlogN : log N ≤ log z :=
    log_le_log (by linarith) hNz
  have hlog4 : log 4 ≤ 2 * log z := by
    simpa only [log_pow, Nat.cast_ofNat] using
      log_le_log (by norm_num : (0 : ℝ) < 4)
        (show (4 : ℝ) ≤ z ^ 2 by nlinarith)
  have hlogs : (∑ p ∈ N.primesLE, log p / p) ≤ 3 * log z := by
    linarith [q4 (by omega : 1 ≤ N)]
  have hsum : (∑ p ∈ N.primesLE, ((p : ℝ) ^ t - 1) / p) ≤
      3 * exp (t * log z) := by
    calc
      _ ≤ ∑ p ∈ N.primesLE,
          (log p / p) * (exp (t * log z) / log z) := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hpN, hp⟩ := Nat.mem_primesLE.mp hp
        calc
          _ ≤ (log p / log z) * (exp (t * log z) - 1) / p :=
            div_le_div_of_nonneg_right
              (q36 (by exact_mod_cast hp.one_lt.le)
                ((by exact_mod_cast hpN : (p : ℝ) ≤ N).trans hNz) hz ht)
              (Nat.cast_nonneg p)
          _ ≤ (log p / log z) * exp (t * log z) / p := by
            gcongr
            exact sub_le_self _ zero_le_one
          _ = _ := by ring
      _ = (∑ p ∈ N.primesLE, log p / p) *
          (exp (t * log z) / log z) := (Finset.sum_mul ..).symm
      _ ≤ (3 * log z) * (exp (t * log z) / log z) :=
        mul_le_mul_of_nonneg_right hlogs (by positivity)
      _ = 3 * exp (t * log z) := by field_simp
  apply (q35 N ht ht').trans
  apply mul_le_mul_of_nonneg_left _ (q14 N (by norm_num)).le
  apply exp_le_exp.mpr
  simpa [mul_left_comm, mul_assoc] using
    mul_le_mul_of_nonneg_left hsum q31.le

/-- A finite Euler-product bound for the count of smooth integers up to `H`. -/
lemma q38 {N H : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 H)
    (hsmooth : ∀ n ∈ S, n ∈ (N + 1).smoothNumbers) :
    (S.card : ℝ) ≤ (H : ℝ) ^ σ * q5 N σ := by
  have hsum := q7 hσ S hsmooth
  have hpoint (n : ℕ) (hn : n ∈ S) : (1 : ℝ) ≤ (H : ℝ) ^ σ * (n : ℝ) ^ (-σ) := by
    have hnI := Finset.mem_Icc.mp (hS hn)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hnH : (n : ℝ) ≤ H := by exact_mod_cast hnI.2
    rw [rpow_neg hn0.le, ← div_eq_mul_inv]
    exact (le_div_iff₀ (rpow_pos_of_pos hn0 σ)).mpr
      (by simpa only [one_mul] using rpow_le_rpow hn0.le hnH hσ.le)
  calc
    (S.card : ℝ) = ∑ _n ∈ S, (1 : ℝ) := by simp
    _ ≤ ∑ n ∈ S, (H : ℝ) ^ σ * (n : ℝ) ^ (-σ) := Finset.sum_le_sum hpoint
    _ = (H : ℝ) ^ σ * ∑ n ∈ S, (n : ℝ) ^ (-σ) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (rpow_nonneg (Nat.cast_nonneg H) σ)

/-- The logarithmic smoothness cutoff in the covering construction. -/
def q39 (x : ℝ) : ℝ :=
  log x * log (log (log x)) /
    (q32 * log (log x))

/-- The smoothness cutoff in the covering construction, rounded down to an integer. -/
def q40 (x : ℝ) : ℕ := ⌊exp (q39 x)⌋₊

/-- The small-prime cutoff, given by the integer part of `(log x)^4`. -/
def q41 (x : ℝ) : ℕ := ⌊(log x) ^ 4⌋₊

/-- The Rankin tilt used to count smooth integers. -/
def q42 (x : ℝ) : ℝ := q32 * log (log x) / log x

/-- The integer interval length targeted by the covering argument. -/
def q43 (η x : ℝ) : ℕ :=
  ⌊η * x * log x ^ 2 * log (log (log x)) / log (log x) ^ 2⌋₊

/-- The smoothness scale constant exceeds ten. -/
lemma q44 : 10 < q32 := by
  unfold q32
  linarith [q31]

/-- The covering tilt times the logarithmic cutoff equals the third iterated logarithm. -/
lemma q45 {x : ℝ} (hx : 1 < x) (hlog : 1 < log x) :
    q42 x * q39 x = log (log (log x)) := by
  have hl1 : log x ≠ 0 := (log_pos hx).ne'
  have hl2 : log (log x) ≠ 0 := (log_pos hlog).ne'
  unfold q42 q39
  field_simp [hl1, hl2, q33.ne']

/-- The size, ordering, and tilt bounds for the covering parameters hold eventually. -/
lemma q46 : ∀ᶠ x : ℝ in Filter.atTop,
    2 ≤ x ∧ 2 ≤ log x ∧ 1 ≤ log (log x) ∧ 1 ≤ log (log (log x)) ∧
    4 * q32 * log (log x) ^ 2 ≤ log x ∧
    0 ≤ q42 x ∧ q42 x ≤ 1 / 2 ∧
    4 * log (log x) ≤ q39 x ∧ q39 x ≤ log x := by
  have hlog := tendsto_log_atTop
  have hloglog : Filter.Tendsto (fun x : ℝ => log (log x))
      Filter.atTop Filter.atTop := hlog.comp hlog
  have hlogloglog : Filter.Tendsto (fun x : ℝ => log (log (log x)))
      Filter.atTop Filter.atTop := hlog.comp hloglog
  have hsmall : Filter.Tendsto
      (fun x : ℝ => 4 * q32 * log (log x) ^ 2 / log x)
      Filter.atTop (nhds 0) := by
    simpa [mul_div_assoc] using ((tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
      hlog).const_mul (4 * q32)
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ), hlog.eventually_ge_atTop 2,
    hloglog.eventually_ge_atTop 1, hlogloglog.eventually_ge_atTop 1,
    hsmall.eventually_le_const zero_lt_one] with x hx hl hll hlll hsmall
  have hl0 : 0 < log x := by linarith
  have hll0 : 0 < log (log x) := by linarith
  have hquad : 4 * q32 * log (log x) ^ 2 ≤ log x :=
    (div_le_one hl0).mp hsmall
  have hlinear : 4 * q32 * log (log x) ≤ log x := by
    calc
      _ ≤ 4 * q32 * log (log x) ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith)
          (mul_nonneg (by norm_num) q33.le)
      _ ≤ _ := hquad
  refine ⟨hx, hl, hll, hlll, hquad, ?_, ?_, ?_, ?_⟩
  · exact div_nonneg (mul_nonneg q33.le hll0.le) hl0.le
  · unfold q42
    apply (div_le_iff₀ hl0).mpr
    nlinarith
  · unfold q39
    apply (le_div_iff₀ (mul_pos q33 hll0)).mpr
    calc
      _ = 4 * q32 * log (log x) ^ 2 := by ring
      _ ≤ log x := hquad
      _ ≤ log x * log (log (log x)) :=
        le_mul_of_one_le_right hl0.le hlll
  · unfold q39
    apply (div_le_iff₀ (mul_pos q33 hll0)).mpr
    apply mul_le_mul_of_nonneg_left _ hl0.le
    calc
      _ ≤ log (log x) := by
        linarith [log_le_sub_one_of_pos hll0]
      _ ≤ q32 * log (log x) :=
        le_mul_of_one_le_left hll0.le (by linarith [q44])

/-- The small-prime cutoff does not exceed the smoothness cutoff. -/
lemma q47 {x : ℝ} (hx : 1 < x)
    (hz : 4 * log (log x) ≤ q39 x) : q41 x ≤ q40 x := by
  apply Nat.floor_mono
  calc
    (log x) ^ 4 = exp ((4 : ℕ) * log (log x)) := by
      rw [exp_nat_mul, exp_log (log_pos hx)]
    _ ≤ exp (q39 x) := exp_le_exp.mpr hz

/-- The smoothness cutoff is at most the integer part of `x`. -/
lemma q48 {x : ℝ} (hx : 0 < x) (hz : q39 x ≤ log x) : q40 x ≤ ⌊x⌋₊ := by
  exact Nat.floor_mono ((exp_le_exp.mpr hz).trans_eq (exp_log hx))

/-- The small-prime cutoff is at least two when `log x ≥ 2`. -/
lemma q49 {x : ℝ} (hL : 2 ≤ log x) : 2 ≤ q41 x := by
  apply Nat.le_floor
  exact (by norm_num : (2 : ℝ) ≤ 2 ^ 4).trans
    (pow_le_pow_left₀ (by norm_num) hL 4)

/-- Eventually, at most `H / (log x)^3` integers up to `H` are `q40 x`-smooth. -/
lemma q50 : ∀ᶠ x : ℝ in Filter.atTop,
    ∀ H : ℕ, x ≤ H → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 H →
    (∀ n ∈ S, ∀ p : ℕ, p.Prime → p ∣ n → p ≤ q40 x) →
    (S.card : ℝ) ≤ (H : ℝ) / log x ^ 3 := by
  filter_upwards [q46,
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop 2]
    with x hparameters hlarge
  simp only [Function.comp_apply] at hlarge
  obtain ⟨hx, hl, hll, _, _, ht, ht', hZlow, hZhigh⟩ := hparameters
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hl0 : 0 < log x := by linarith
  have hl1 : 1 < log x := by linarith
  have hll0 : 0 < log (log x) := by linarith
  have hZ : 2 ≤ q40 x :=
    (q49 hl).trans (q47 hx1 hZlow)
  have hlogZ : log (q40 x) ≤ log x :=
    log_le_log (by exact_mod_cast (by omega : 0 < q40 x))
      ((by exact_mod_cast q48 hx0 hZhigh : (q40 x : ℝ) ≤ ⌊x⌋₊).trans
        (Nat.floor_le hx0.le))
  have hEulerOne : q5 (q40 x) 1 ≤
      exp (7 * log (log x)) := by
    calc
      _ ≤ exp 6 * (1 + log (q40 x)) := q13 hZ
      _ ≤ exp 6 * log x ^ 2 := by
        gcongr
        nlinarith
      _ = exp (6 + 2 * log (log x)) := by
        rw [exp_add, show exp (2 * log (log x)) =
          log x ^ 2 by
            simpa [exp_log hl0] using exp_nat_mul (log (log x)) 2]
      _ ≤ _ := exp_le_exp.mpr (by linarith)
  have hEuler : q5 (q40 x) (1 - q42 x) ≤
      exp ((q32 - 3) * log (log x)) := by
    have hbound := q37 hZ
      (Nat.floor_le (exp_pos (q39 x)).le) ht ht'
    rw [log_exp, q45 hx1 hl1, exp_log hll0] at hbound
    calc
      _ ≤ q5 (q40 x) 1 *
          exp (3 * q30 * log (log x)) := hbound
      _ ≤ exp (7 * log (log x)) *
          exp (3 * q30 * log (log x)) := by
        gcongr
      _ = _ := by
        rw [← exp_add]
        congr 1
        unfold q32
        ring
  intro H hxH S hS hsmooth
  have hH0 : 0 < (H : ℝ) := hx0.trans_le hxH
  have hpower : (H : ℝ) ^ (1 - q42 x) ≤
      H * exp (-q32 * log (log x)) := by
    rw [sub_eq_add_neg, rpow_add hH0, rpow_one]
    apply mul_le_mul_of_nonneg_left _ hH0.le
    calc
      _ ≤ x ^ (-q42 x) := rpow_le_rpow_of_nonpos hx0 hxH (neg_nonpos.mpr ht)
      _ = _ := by
        rw [rpow_def_of_pos hx0]
        congr 1
        unfold q42
        field_simp
  calc
    (S.card : ℝ) ≤ (H : ℝ) ^ (1 - q42 x) *
        q5 (q40 x) (1 - q42 x) := by
      apply q38 (by linarith) S hS
      intro n hn
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp (hS hn)).1; omega
      apply Nat.mem_smoothNumbers.mpr
      refine ⟨hn0, ?_⟩
      intro p hp
      obtain ⟨hp, hpn⟩ := (Nat.mem_primeFactorsList hn0).mp hp
      exact Nat.lt_succ_of_le (hsmooth n hn p hp hpn)
    _ ≤ (H * exp (-q32 * log (log x))) *
        exp ((q32 - 3) * log (log x)) :=
      mul_le_mul hpower hEuler (q14 _ (by linarith)).le (by positivity)
    _ = (H : ℝ) / log x ^ 3 := by
      rw [mul_assoc, ← exp_add,
        show -q32 * log (log x) +
          (q32 - 3) * log (log x) =
          -(3 * log (log x)) by ring,
        exp_neg, show exp (3 * log (log x)) = log x ^ 3 by
          simpa [exp_log hl0] using exp_nat_mul (log (log x)) 3,
        div_eq_mul_inv]

/-- A logarithmic upper bound for the product of greedy survival factors. -/
lemma q51 {W Z : ℕ} (hW : 2 ≤ W) (hWZ : W ≤ Z) :
    (∏ p ∈ q15 W Z, (1 - 1 / (p : ℝ))) ≤
      exp 6 * (1 + log W) / log Z := by
  have hprod : 0 < ∏ p ∈ q15 W Z, (1 - 1 / (p : ℝ)) := by
    apply Finset.prod_pos
    intro p hp
    simpa only [one_div] using sub_pos.mpr
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast (q16 hp).one_lt))
  have hfactor := q18 hWZ 1
  simp only [rpow_neg_one] at hfactor
  rw [Finset.prod_inv_distrib, inv_mul_eq_div] at hfactor
  simp only [← one_div] at hfactor
  have hcancel := (div_eq_iff hprod.ne').mp hfactor
  have hlog : 0 < log (Z : ℝ) :=
    log_pos (by exact_mod_cast (by omega : 1 < Z))
  apply (le_div_iff₀ hlog).mpr
  calc
    _ ≤ (∏ p ∈ q15 W Z, (1 - 1 / (p : ℝ))) * q5 Z 1 :=
      mul_le_mul_of_nonneg_left (q8 Z) hprod.le
    _ = q5 W 1 := (mul_comm _ _).trans hcancel.symm
    _ ≤ exp 6 * (1 + log W) := q13 hW

/-- The chosen cutoffs give an explicit bound for the greedy survival product. -/
lemma q52 : ∀ᶠ x : ℝ in Filter.atTop,
    (∏ p ∈ q15 (q41 x) (q40 x), (1 - 1 / (p : ℝ))) ≤
      10 * q32 * exp 6 * log (log x) ^ 2 /
        (log x * log (log (log x))) := by
  filter_upwards [q46] with x hparameters
  obtain ⟨hx, hl, hll, hlll, _, _, _, hZlow, _⟩ := hparameters
  have hx1 : 1 < x := by linarith
  have hl0 : 0 < log x := by linarith
  have hll0 : 0 < log (log x) := by linarith
  have hlll0 : 0 < log (log (log x)) := by linarith
  have hW : 2 ≤ q41 x := q49 hl
  have hWZ : q41 x ≤ q40 x := q47 hx1 hZlow
  have hW0 : 0 < (q41 x : ℝ) := by exact_mod_cast (by omega : 0 < q41 x)
  have hnum : 1 + log (q41 x) ≤ 5 * log (log x) := by
    have hlogW : log (q41 x) ≤ 4 * log (log x) := by
      calc
        _ ≤ log (log x ^ 4) :=
          log_le_log hW0 (Nat.floor_le (by positivity))
        _ = _ := by rw [log_pow]; norm_num
    linarith
  have hlogZ : q39 x / 2 ≤ log (q40 x) := by
    have hexp : 2 ≤ exp (q39 x / 2) := by
      linarith [add_one_le_exp (q39 x / 2)]
    have hsquare : exp (q39 x) = exp (q39 x / 2) ^ 2 := by
      rw [pow_two, ← exp_add, add_halves]
    have hfloor : exp (q39 x) < (q40 x : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    calc
      _ = log (exp (q39 x / 2)) := (log_exp _).symm
      _ ≤ _ := log_le_log (exp_pos _) (by nlinarith)
  calc
    _ ≤ exp 6 * (1 + log (q41 x)) / log (q40 x) :=
      q51 hW hWZ
    _ ≤ exp 6 * (5 * log (log x)) / (q39 x / 2) := by
      gcongr
      linarith
    _ = _ := by
      unfold q39
      field_simp [q33.ne', hl0.ne', hll0.ne', hlll0.ne']
      ring

/-- Primes assigned residue zero before the greedy covering step. -/
def q53 (x : ℝ) : Finset ℕ :=
  (q41 x).primesLE ∪ (⌊x / 2⌋₊.primesLE \ (q40 x).primesLE)

/-- Integers in `[1, H]` surviving the initial zero-residue sieve. -/
def q54 (x : ℝ) (H : ℕ) : Finset ℕ :=
  q1 (Finset.Icc 1 H) (q53 x) (fun _ => 0)

/-- Combine a zero-residue sieve with greedy choices on a disjoint set of moduli. -/
lemma q55 (S ps₀ ps₁ ps : Finset ℕ)
    (h₀ : ps₀ ⊆ ps) (h₁ : ps₁ ⊆ ps) (hdisj : Disjoint ps₀ ps₁)
    (hpos : ∀ p ∈ ps, 0 < p) :
    ∃ a : ℕ → ℕ, (∀ p ∈ ps, a p < p) ∧
      ((q1 S ps a).card : ℝ) ≤
        ((q1 S ps₀ (fun _ => 0)).card : ℝ) * ∏ p ∈ ps₁, (1 - 1 / (p : ℝ)) := by
  classical
  obtain ⟨b, hb, hcard⟩ := q2
    (q1 S ps₀ (fun _ => 0)) ps₁ (fun p hp => hpos p (h₁ hp))
  let a : ℕ → ℕ := fun p => if p ∈ ps₁ then b p else 0
  refine ⟨a, ?_, ?_⟩
  · intro p hp
    by_cases hp₁ : p ∈ ps₁
    · simpa [a, hp₁] using hb p hp₁
    · simpa [a, hp₁] using hpos p hp
  · have hsubset : q1 S ps a ⊆
        q1 (q1 S ps₀ (fun _ => 0)) ps₁ b := by
      intro n hn
      obtain ⟨hnS, hn⟩ := Finset.mem_filter.mp hn
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hnS, ?_⟩, ?_⟩
      · intro p hp
        have hp₁ : p ∉ ps₁ := Finset.disjoint_left.mp hdisj hp
        simpa [a, hp₁] using hn p (h₀ hp)
      · intro p hp
        simpa [a, hp] using hn p (h₁ hp)
    exact (Nat.cast_le.mpr (Finset.card_le_card hsubset)).trans hcard

/-- A zero-sieve survivor is prime or has all prime factors at most the smoothness cutoff. -/
lemma q56 {x : ℝ} {H n : ℕ} (hx : 0 < x)
    (hsmall : 2 * (H : ℝ) < x * (q41 x : ℝ)) (hn : n ∈ q54 x H) :
    n.Prime ∨ ∀ p : ℕ, p.Prime → p ∣ n → p ≤ q40 x := by
  obtain ⟨hnI, hsurvives⟩ := Finset.mem_filter.mp hn
  obtain ⟨hn1, hnH⟩ := Finset.mem_Icc.mp hnI
  have h := q0 hn1 hnH hx hsmall (z := (q40 x : ℝ))
  apply Or.imp_right (fun hs p hp hpn => by exact_mod_cast hs p hp hpn) (h ?_)
  intro p hp hrange hpn
  apply hsurvives p ?_ (Nat.mod_eq_zero_of_dvd hpn)
  simp only [q53, Finset.mem_union, Finset.mem_sdiff, Nat.mem_primesLE]
  rcases hrange with hpW | ⟨hpZ, hpx⟩
  · exact Or.inl ⟨by exact_mod_cast hpW, hp⟩
  · refine Or.inr ⟨⟨Nat.le_floor hpx, hp⟩, ?_⟩
    rintro ⟨hpZ', _⟩
    exact (not_le_of_gt hpZ) (by exact_mod_cast hpZ')

/-- The small-prime cutoff exceeds `2 * (log x)^2`. -/
lemma q57 {x : ℝ} (hL : 2 ≤ log x) :
    2 * log x ^ 2 < (q41 x : ℝ) := by
  have hfloor : log x ^ 4 < (q41 x : ℝ) + 1 := Nat.lt_floor_add_one _
  nlinarith [sq_nonneg (log x ^ 2 - 2)]

/-- An explicit `H / log x` bound for the initial sieve's q1. -/
lemma q58 : ∀ᶠ x : ℝ in Filter.atTop,
    ∀ H : ℕ, x ≤ H → (H : ℝ) ≤ x * log x ^ 2 →
      ((q54 x H).card : ℝ) ≤ (log 4 + 2) * H / log x := by
  classical
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp
    (Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1))
  filter_upwards [Filter.eventually_ge_atTop B, q50,
    q46] with x hxB hsmooth hp
  obtain ⟨hx, hL, _, _, _, _, _, _, _⟩ := hp
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < log x := by linarith
  intro H hxH hH
  have hprime := hB (H : ℝ) (hxB.trans hxH)
  rw [Nat.floor_natCast, ← Nat.primesLE_card_eq_primeCounting] at hprime
  have hlog : log x ≤ log (H : ℝ) := log_le_log hx0 hxH
  have hC : 0 < log 4 + 1 := by
    have h := log_pos (by norm_num : (1 : ℝ) < 4)
    linarith
  have hprime := hprime.trans (div_le_div_of_nonneg_left (by positivity) hL0 hlog)
  have hsmall : 2 * (H : ℝ) < x * (q41 x : ℝ) := by
    have hw := mul_lt_mul_of_pos_left (q57 hL) hx0
    nlinarith
  let smooth : Finset ℕ := (Finset.Icc 1 H).filter
    (fun n => ∀ p : ℕ, p.Prime → p ∣ n → p ≤ q40 x)
  have hsub : q54 x H ⊆ H.primesLE ∪ smooth := by
    intro n hn
    have hnI := (Finset.mem_filter.mp hn).1
    rcases q56 hx0 hsmall hn with hpn | hsn
    · exact Finset.mem_union_left _ (Nat.mem_primesLE.mpr ⟨(Finset.mem_Icc.mp hnI).2, hpn⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnI, hsn⟩)
  have hcard : ((q54 x H).card : ℝ) ≤ (H.primesLE.card : ℝ) + smooth.card := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le H.primesLE smooth)
  have hsm := hsmooth H hxH smooth (Finset.filter_subset _ _)
    (fun n hn => (Finset.mem_filter.mp hn).2)
  have hpow : log x ≤ log x ^ 3 := by
    have hsq : (1 : ℝ) ≤ log x ^ 2 := one_le_pow₀ (by linarith : 1 ≤ log x)
    have hm := mul_le_mul_of_nonneg_left hsq hL0.le
    nlinarith
  have hdiv : (H : ℝ) / log x ^ 3 ≤ (H : ℝ) / log x :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) hL0 hpow
  calc
    _ ≤ (H.primesLE.card : ℝ) + smooth.card := hcard
    _ ≤ (log 4 + 1) * H / log x + (H : ℝ) / log x :=
      add_le_add hprime (hsm.trans hdiv)
    _ = _ := by ring

/-- The real scale of the interval covered by the sieve. -/
def q59 (x : ℝ) : ℝ :=
  x * log x ^ 2 * log (log (log x)) / log (log x) ^ 2

/-- The covering length is the integer part of `η * q59 x`. -/
lemma q60 (η x : ℝ) : q43 η x = ⌊η * q59 x⌋₊ := by
  simp only [q43, q59, mul_div_assoc, mul_assoc]

/-- The constant combining the initial sieve and greedy survival bounds. -/
def q61 : ℝ :=
  10 * q32 * exp 6 * (log 4 + 2)

/-- The combined covering constant is positive. -/
lemma q62 : 0 < q61 := by
  have := q33
  unfold q61
  positivity

/-- A covering scale small enough to meet the short-translate density threshold. -/
def q63 : ℝ := q27 / (2 * (1 + q61))

/-- The chosen covering scale is positive. -/
lemma q64 : 0 < q63 := by
  exact div_pos q28
    (mul_pos (by norm_num) (add_pos zero_lt_one q62))

/-- The chosen covering scale is at most one. -/
lemma q65 : q63 ≤ 1 := by
  unfold q63
  apply (div_le_one (by linarith [q62])).mpr
  linarith [q29, q62]

/-- The combined covering bound fits within the sieve density threshold. -/
lemma q66 : q61 * q63 ≤ q27 := by
  have hC := q62
  have hδ := q28
  unfold q63
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith [mul_pos hC hδ]

/-- Eventually, the rounded covering length has the required size and retains half its scale. -/
lemma q67 {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∀ᶠ x : ℝ in Filter.atTop, x < (q43 η x : ℝ) ∧
      (q43 η x : ℝ) ≤ x * log x ^ 2 ∧
      (η / 2) * q59 x ≤ (q43 η x : ℝ) := by
  filter_upwards [q46,
    tendsto_log_atTop.eventually_ge_atTop (2 / η)] with x hp hηL
  obtain ⟨hx, hL, hLL, hLLL, hquad, _, _, _, _⟩ := hp
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < log x := by linarith
  have hLL0 : 0 < log (log x) := by linarith
  have hden : log (log x) ^ 2 ≤ log x := by
    nlinarith [q44, sq_nonneg (log (log x))]
  have hlower : x * log x ≤ q59 x := by
    unfold q59
    apply (le_div_iff₀ (sq_pos_of_pos hLL0)).mpr
    calc
      _ ≤ x * log x * log x :=
        mul_le_mul_of_nonneg_left hden (by positivity)
      _ = x * log x ^ 2 := by ring
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hLLL
  have hbig : 2 * x ≤ η * q59 x := by
    calc
      _ ≤ (log x * η) * x :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ hη).mp hηL) hx0.le
      _ = η * (x * log x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlower hη.le
  have hscale0 : 0 ≤ q59 x := (by positivity : 0 ≤ x * log x).trans hlower
  have hupper : η * q59 x ≤ x * log x ^ 2 := by
    calc
      _ ≤ q59 x := mul_le_of_le_one_left hscale0 hη1
      _ ≤ _ := by
        unfold q59
        apply (div_le_iff₀ (sq_pos_of_pos hLL0)).mpr
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith [log_le_sub_one_of_pos hLL0]
  rw [q60]
  have hfloor := Nat.lt_floor_add_one (η * q59 x)
  exact ⟨by linarith, (Nat.floor_le (mul_nonneg hη.le hscale0)).trans hupper,
    by linarith⟩

/-- Every prime in the zero-residue sieve is at most `x`. -/
lemma q68 {x : ℝ} (hx : 0 ≤ x) (hW : q41 x ≤ ⌊x⌋₊) :
    q53 x ⊆ ⌊x⌋₊.primesLE := by
  intro p hp
  rcases Finset.mem_union.mp hp with hp | hp
  · exact Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans hW, (Nat.mem_primesLE.mp hp).2⟩
  · have hm := Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1
    exact Nat.mem_primesLE.mpr ⟨hm.1.trans (Nat.floor_mono (by linarith : x / 2 ≤ x)), hm.2⟩

/-- The zero-residue and greedy prime sets are disjoint. -/
lemma q69 (x : ℝ) :
    Disjoint (q53 x) (q15 (q41 x) (q40 x)) := by
  simp only [q53, q15, Finset.disjoint_left, Finset.mem_union,
    Finset.mem_sdiff]
  tauto

/-- For large `x`, residue classes leave at most `q27 * x` integers uncovered. -/
lemma q70 : ∀ᶠ x : ℝ in Filter.atTop,
    ∃ a : ℕ → ℕ, (∀ p ∈ ⌊x⌋₊.primesLE, a p < p) ∧
      ((q1 (Finset.Icc 1 (q43 q63 x)) ⌊x⌋₊.primesLE a).card : ℝ) ≤
        q27 * x := by
  classical
  filter_upwards [q46,
    q67 q64 q65,
    q58, q52]
    with x hparameters hlength hzero hgreedy
  obtain ⟨hx, hL, hLL, hLLL, _, _, _, hZlow, hZhigh⟩ := hparameters
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < log x := by linarith
  have hLL0 : 0 < log (log x) := by linarith
  have hLLL0 : 0 < log (log (log x)) := by linarith
  have hZ := q48 hx0 hZhigh
  have hW := (q47 (by linarith) hZlow).trans hZ
  obtain ⟨a, ha, hcard⟩ := q55
    (Finset.Icc 1 (q43 q63 x)) (q53 x)
    (q15 (q41 x) (q40 x)) ⌊x⌋₊.primesLE
    (q68 hx0.le hW)
    (by
      intro p hp
      obtain ⟨hp, _, hpZ⟩ := q17.mp hp
      exact Nat.mem_primesLE.mpr ⟨hpZ.trans hZ, hp⟩)
    (q69 x) (fun p hp => (Nat.mem_primesLE.mp hp).2.pos)
  refine ⟨a, ha, ?_⟩
  have hfloor : (q43 q63 x : ℝ) ≤ q63 * q59 x := by
    rw [q60]
    apply Nat.floor_le
    unfold q59
    exact mul_nonneg q64.le (by positivity)
  have hzero' := hzero (q43 q63 x) hlength.1.le hlength.2.1
  have hC := q33
  calc
    _ ≤ ((q54 x (q43 q63 x)).card : ℝ) *
        ∏ p ∈ q15 (q41 x) (q40 x), (1 - 1 / (p : ℝ)) := hcard
    _ ≤ ((q54 x (q43 q63 x)).card : ℝ) *
        (10 * q32 * exp 6 * log (log x) ^ 2 /
          (log x * log (log (log x)))) :=
      mul_le_mul_of_nonneg_left hgreedy (Nat.cast_nonneg _)
    _ ≤ ((log 4 + 2) * (q63 * q59 x) / log x) *
        (10 * q32 * exp 6 * log (log x) ^ 2 /
          (log x * log (log (log x)))) := by
      gcongr
      exact hzero'.trans (by gcongr)
    _ = (q61 * q63) * x := by
      unfold q61 q59
      field_simp
    _ ≤ q27 * x := mul_le_mul_of_nonneg_right q66 hx0.le


end
end LongGapsBetweenPrimes
open Finset Filter Real LongGapsBetweenPrimes
namespace ERankin

private lemma q71 {H y z : ℕ} (hz : z ≤ y) (a : ℕ → ℕ)
    (ha : ∀ p ∈ z.primesLE, a p < p)
    (hc : (q1 (Icc 1 H) z.primesLE a).card ≤ (y.primesLE \ z.primesLE).card) :
    ∃ x : ℕ, ∀ i ∈ Icc 1 H, ∃ p : ℕ, p.Prime ∧ p ≤ y ∧ p ∣ x+i := by
  classical
  let S := q1 (Icc 1 H) z.primesLE a
  obtain ⟨e,he⟩ := Function.Embedding.exists_of_card_le_finset (α := S)
    (s := y.primesLE \ z.primesLE) (by simpa [S] using hc)
  have hem (s : S) := mem_sdiff.mp (he ⟨s,rfl⟩)
  let r (p : ℕ) := if h : ∃ s : S, e s = p then (h.choose.val % p) else (a p % p)
  have hr p (hp : p ∈ y.primesLE) : r p < p := by
    dsimp [r]
    split <;> apply Nat.mod_lt _ (Nat.mem_primesLE.mp hp).2.pos
  have hex (i) (hi : i ∈ Icc 1 H) : ∃ p ∈ y.primesLE, i % p = r p := by
    by_cases hs : i ∈ S
    · let s : S := ⟨i,hs⟩
      have h : ∃ u : S, e u = e s := ⟨s,rfl⟩
      refine ⟨e s,(hem s).1,?_⟩
      simp only [r,dif_pos h,e.injective h.choose_spec]
      rfl
    · obtain ⟨p,hp,hmod⟩ : ∃ p ∈ z.primesLE, i % p = a p := by simpa [S,q1,hi] using hs
      have hn : ¬∃ s : S, e s = p := by rintro ⟨s,rfl⟩; exact (hem s).2 hp
      obtain ⟨hpz,hprime⟩ := Nat.mem_primesLE.mp hp
      exact ⟨p,Nat.mem_primesLE.mpr ⟨hpz.trans hz,hprime⟩,by simpa only [r,dif_neg hn,Nat.mod_eq_of_lt (ha p hp)] using hmod⟩
  let b := Nat.chineseRemainderOfFinset (fun p => p-r p) id y.primesLE
    (fun p hp => (Nat.mem_primesLE.mp hp).2.ne_zero)
    (fun p hp q hq hpq => (Nat.coprime_primes (Nat.mem_primesLE.mp hp).2 (Nat.mem_primesLE.mp hq).2).mpr hpq)
  refine ⟨b.val,?_⟩
  intro i hi
  obtain ⟨p,hp,hmod⟩ := hex i hi
  obtain ⟨hpy,hpp⟩ := Nat.mem_primesLE.mp hp
  refine ⟨p,hpp,hpy,Nat.dvd_of_mod_eq_zero ?_⟩
  have hb : b.val % p = (p-r p)%p := b.property p hp
  calc
    _ = ((p-r p)+r p)%p := by
      rw [Nat.add_mod, hb, hmod, Nat.add_mod (p-r p),Nat.mod_eq_of_lt (hr p hp)]
    _ = 0 := by rw [Nat.sub_add_cancel (hr p hp).le,Nat.mod_self]

private lemma q72 {u v : ℝ} (hv : 4 ≤ v) (hu : v/2 ≤ u) : log v/2 ≤ log u := by
  rw [← log_sqrt (by linarith)]
  apply log_le_log (sqrt_pos.2 (by linarith))
  apply le_trans _ hu
  apply (sqrt_le_iff).mpr
  constructor <;> nlinarith [mul_nonneg (show 0 ≤ v by linarith) (show 0 ≤ v-4 by linarith)]

private lemma q73 : ∀ᶠ y : ℕ in atTop, (y:ℝ)/4 ≤ (y.primeCounting:ℝ)*log y := by
  have hf : Tendsto (fun y : ℕ => (y:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  filter_upwards [hf.eventually (isLittleO_log_id_atTop.bound (show (0:ℝ)<1/8 by norm_num)),
    eventually_ge_atTop 2] with y hy hy2
  have hy2' : (2:ℝ) ≤ y := by exact_mod_cast hy2
  change ‖log ((y:ℝ)+1)‖ ≤ 1/8 * ‖(y:ℝ)+1‖ at hy
  rw [norm_of_nonneg (log_nonneg (by linarith)),norm_of_nonneg (by linarith)] at hy
  have hh := (div_le_iff₀ (log_pos (by linarith : 1 < (y:ℝ)))).mp (Chebyshev.pi_ge y)
  nlinarith [mul_le_mul_of_nonneg_left (show (1/2:ℝ) ≤ log 2 by linarith [log_two_gt_d9]) (Nat.cast_nonneg (α:=ℝ) y)]

private lemma rankin : ∃ c : ℝ, 0 < c ∧ ∃ Y : ℕ, ∀ y : ℕ, Y ≤ y → ∃ x : ℕ, ∀ i : ℕ, 1 ≤ i →
    (i:ℝ) ≤ c*y*log y*log (log (log y))/(log (log y))^2 →
    ∃ p : ℕ, p.Prime ∧ p ≤ y ∧ p ∣ x+i := by
  let f (y : ℕ) := (y:ℝ)/(16*log y)
  have hl : Tendsto (fun y : ℕ => log y) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll := tendsto_log_atTop.comp hl
  have hroot : ∀ᶠ y : ℕ in atTop, √(y:ℝ) ≤ f y := by
    have h0 := (isLittleO_log_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).bound (show (0:ℝ)<1/16 by norm_num)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h0,hl.eventually_ge_atTop 1] with y hy hly
    change ‖log (y:ℝ)‖ ≤ 1/16 * ‖(y:ℝ)^(1/2:ℝ)‖ at hy
    rw [← sqrt_eq_rpow, norm_of_nonneg (by linarith),norm_of_nonneg (sqrt_nonneg _)] at hy
    apply (le_div_iff₀ (by positivity : 0 < 16*log y)).mpr
    nlinarith [sq_sqrt (Nat.cast_nonneg (α:=ℝ) y),mul_le_mul_of_nonneg_left hy (sqrt_nonneg (y:ℝ))]
  have hf : Tendsto f atTop atTop := tendsto_atTop_mono' _ hroot (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine ⟨q63/256,div_pos q64 (by norm_num),?_⟩
  apply eventually_atTop.mp
  filter_upwards [hroot, hf.eventually q70,
    hf.eventually (q67 q64 q65),
    hf.eventually_ge_atTop 4,hl.eventually_ge_atTop 4,hll.eventually_ge_atTop 4,
    q73] with y hrt hres hlen hx hy hyy hpr
  change 4 ≤ log (log y) at hyy
  let x := f y
  have hx4 : 4 ≤ x := hx
  have hylog : 0 < log y := by linarith
  have hy0 : 0 < (y:ℝ) := by
    by_contra! hh
    have : y=0 := by exact_mod_cast (le_antisymm hh (Nat.cast_nonneg _))
    norm_num [this] at hy
  have hxy : x ≤ y := div_le_self hy0.le (by linarith)
  have hxy' : ⌊x⌋₊ ≤ y := by exact_mod_cast (Nat.floor_le (by linarith : 0 ≤ x)).trans hxy
  obtain ⟨a,ha,hS⟩ := hres
  let H := q43 q63 x
  let S := q1 (Icc 1 H) ⌊x⌋₊.primesLE a
  have hcard : S.card ≤ (y.primesLE \ ⌊x⌋₊.primesLE).card := by
    have hcount : ⌊x⌋₊.primesLE.card ≤ ⌊x⌋₊+1 := by
      calc
        _ ≤ (range (⌊x⌋₊+1)).card := card_le_card (fun p hp => mem_range.mpr
          (Nat.lt_succ_of_le (Nat.mem_primesLE.mp hp).1))
        _ = _ := card_range _
    have hh := Finset.card_le_card_sdiff_add_card (s := y.primesLE) (t := ⌊x⌋₊.primesLE)
    rw [Nat.primesLE_card_eq_primeCounting] at hh
    have hp : 4*x ≤ y.primeCounting := by
      dsimp only [x,f]
      have h := (div_le_iff₀ hylog).mpr hpr
      calc
        _ = (y:ℝ)/4/log y := by ring
        _ ≤ _ := h
    have hs : (S.card:ℝ) ≤ x := hS.trans (mul_le_of_le_one_left (by linarith) (by linarith [q29]))
    have hc' : (⌊x⌋₊.primesLE.card:ℝ) ≤ (⌊x⌋₊:ℕ)+1 := by exact_mod_cast hcount
    have hh' : (y.primeCounting:ℝ) ≤ ((y.primesLE \ ⌊x⌋₊.primesLE).card:ℝ)+⌊x⌋₊.primesLE.card := by exact_mod_cast hh
    exact_mod_cast (show (S.card:ℝ) ≤ ((y.primesLE \ ⌊x⌋₊.primesLE).card:ℝ) by linarith [Nat.floor_le (by linarith : 0 ≤ x)])
  obtain ⟨u,hu⟩ := q71 hxy' a ha hcard
  have h1 : log (y:ℝ)/2 ≤ log x := by
    rw [← log_sqrt hy0.le]
    exact log_le_log (sqrt_pos.2 hy0) hrt
  have h2 := q72 hy h1
  have h3 := q72 hyy h2
  have h4 : log (log x) ≤ log (log y) :=
    log_le_log (by linarith) (log_le_log (by linarith) hxy)
  have hyy0 : 0 < log (log (log y)) := log_pos (by linarith)
  have he := q64
  have hxpos : 0 < x := by linarith
  have hxll : 0 < log (log x) := by linarith
  have hxlll : 0 < log (log (log x)) := by linarith
  have hs : q63/256 * y * log y * log (log (log y)) / log (log y)^2 ≤
      (q63/2)*q59 x := by
    unfold q59
    calc
      _ = (q63/2)*(x*(log y/2)^2*(log (log (log y))/2)/(log (log y))^2) := by
        dsimp [x,f]; field_simp; ring
      _ ≤ _ := by gcongr
  refine ⟨u, fun i hi hle => hu i (mem_Icc.mpr ⟨hi,?_⟩)⟩
  exact_mod_cast hle.trans (hs.trans hlen.2.2)

end ERankin

theorem OMA.solution : OMA.R_Erdos4_erdos_4_variants_rankin_R1.H1 := ERankin.rankin
