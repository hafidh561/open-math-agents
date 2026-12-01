import OMAStatements.S_arxiv_2610_12489

/-!
Proof for arXiv:2610.12489: osp(1|2) admits no compatible left-symmetric superalgebra
structure over a field of characteristic different from 2.

Evaluating the axioms on the basis E, F, H, T₊, T₋ gives polynomial equations in the
structure constants of the product: parity kills the constants of wrong degree, the
supercommutator condition fixes the remaining ones up to 33 free values (dividing by 2 for
the squares of odd basis vectors), and the graded left-symmetric identity gives 270
quadratic equations. These equations have no common solution in any field; `grind` finds
the Gröbner-basis refutation.
-/

namespace OMA.P_arxiv_2610_12489

open OMA.S_arxiv_2610_12489

universe u

variable {K : Type*} [Field K]

def bv (i : Fin 5) : Fin 5 → K := fun j => if i = j then 1 else 0

def brk : Fin 5 → Fin 5 → Fin 5 → K :=
![![![0, 0, 0, 0, 0], ![0, 0, 1, 0, 0], ![-2, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, -1, 0]],
  ![![0, 0, -1, 0, 0], ![0, 0, 0, 0, 0], ![0, 2, 0, 0, 0], ![0, 0, 0, 0, -1], ![0, 0, 0, 0, 0]],
  ![![2, 0, 0, 0, 0], ![0, -2, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, -1]],
  ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 1], ![0, 0, 0, -1, 0], ![2, 0, 0, 0, 0], ![0, 0, 1, 0, 0]],
  ![![0, 0, 0, 1, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 1], ![0, 0, 1, 0, 0], ![0, -2, 0, 0, 0]]]

lemma embed_eq (v : Fin 5 → K) :
    embed K v = !![v 2, v 0, v 3; v 1, -v 2, -v 4; v 4, v 3, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [embed, matE, matF, matH, matTp, matTm]

lemma embed_inj {v w : Fin 5 → K} (h : embed K v = embed K w) : v = w := by
  rw [embed_eq, embed_eq] at h
  have h0 := congrArg (fun M => M 0 1) h
  have h1 := congrArg (fun M => M 1 0) h
  have h2 := congrArg (fun M => M 0 0) h
  have h3 := congrArg (fun M => M 0 2) h
  have h4 := congrArg (fun M => M 2 0) h
  simp at h0 h1 h2 h3 h4
  funext i; fin_cases i <;> simp [h0, h1, h2, h3, h4]

lemma hom_bv (i : Fin 5) : IsHomogeneous K (parity i) (bv i) := by
  intro j hj; simp only [bv]; rw [if_neg]; rintro rfl; exact hj rfl

lemma mul_left_expand (mul : (Fin 5 → K) →ₗ[K] (Fin 5 → K) →ₗ[K] (Fin 5 → K))
    (x y : Fin 5 → K) : mul x y = ∑ m, x m • mul (bv m) y := by
  conv_lhs => rw [pi_eq_sum_univ x]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]; rfl

lemma mul_right_expand (mul : (Fin 5 → K) →ₗ[K] (Fin 5 → K) →ₗ[K] (Fin 5 → K))
    (x y : Fin 5 → K) : mul x y = ∑ m, y m • mul x (bv m) := by
  conv_lhs => rw [pi_eq_sum_univ y]
  simp only [map_sum, map_smul]; rfl

set_option maxHeartbeats 4000000 in
lemma brk_spec (i j : Fin 5) :
    embed K (fun k => brk i j k) = embed K (bv i) * embed K (bv j) -
      superSign K (parity i) (parity j) • (embed K (bv j) * embed K (bv i)) := by
  simp only [embed_eq]
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue] <;>
    fin_cases i <;> fin_cases j <;> simp [bv, brk, superSign, parity] <;> ring

theorem bridge (mul : (Fin 5 → K) →ₗ[K] (Fin 5 → K) →ₗ[K] (Fin 5 → K))
    (h : IsCompatibleLSSA K mul) :
    (∀ i j k, parity k ≠ parity i + parity j → mul (bv i) (bv j) k = 0) ∧
    (∀ i j k, mul (bv i) (bv j) k - superSign K (parity i) (parity j) * mul (bv j) (bv i) k
        = brk i j k) ∧
    (∀ a b d k, (∑ m, mul (bv a) (bv b) m * mul (bv m) (bv d) k) -
        (∑ m, mul (bv b) (bv d) m * mul (bv a) (bv m) k) =
        superSign K (parity a) (parity b) * ((∑ m, mul (bv b) (bv a) m * mul (bv m) (bv d) k) -
        ∑ m, mul (bv a) (bv d) m * mul (bv b) (bv m) k)) := by
  obtain ⟨hhom, hcomp, hls⟩ := h
  refine ⟨fun i j k hk => hhom _ _ _ _ (hom_bv i) (hom_bv j) k hk, fun i j k => ?_, fun a b d k => ?_⟩
  · have := embed_inj ((hcomp _ _ _ _ (hom_bv i) (hom_bv j)).trans (brk_spec i j).symm)
    have := congrFun this k
    simpa using this
  · have := congrFun (hls _ _ _ _ _ _ (hom_bv a) (hom_bv b) (hom_bv d)) k
    rw [mul_left_expand mul (mul (bv a) (bv b)), mul_right_expand mul (bv a) (mul (bv b) (bv d)),
      mul_left_expand mul (mul (bv b) (bv a)), mul_right_expand mul (bv b) (mul (bv a) (bv d))]
      at this
    simpa [Finset.sum_apply, smul_eq_mul] using this

set_option maxHeartbeats 8000000 in
theorem main_proof : ∀ (K : Type u) [Field K], ringChar K ≠ 2 →
    ¬ ∃ mul : (Fin 5 → K) →ₗ[K] (Fin 5 → K) →ₗ[K] (Fin 5 → K), IsCompatibleLSSA K mul := by
  intro K _ hK
  rintro ⟨mul, hmul⟩
  have h2 : (2:K) ≠ 0 := by
    intro h
    have hd : ringChar K ∣ 2 := ringChar.dvd (by exact_mod_cast h)
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h1
    · exact CharP.ringChar_ne_one h1
    · exact hK h1
  obtain ⟨hpz, hcm, hls⟩ := bridge mul hmul
  have sg_0_0 : superSign K (parity 0) (parity 0) = 1 := by rw [superSign, if_neg (by decide)]
  have sg_0_1 : superSign K (parity 0) (parity 1) = 1 := by rw [superSign, if_neg (by decide)]
  have sg_0_2 : superSign K (parity 0) (parity 2) = 1 := by rw [superSign, if_neg (by decide)]
  have sg_0_3 : superSign K (parity 0) (parity 3) = 1 := by rw [superSign, if_neg (by decide)]
  have sg_0_4 : superSign K (parity 0) (parity 4) = 1 := by rw [superSign, if_neg (by decide)]
  have sg_1_0 : superSign K (parity 1) (parity 0) = 1 := by rw [superSign, if_neg (by decide)]
  have sg_1_1 : superSign K (parity 1) (parity 1) = 1 := by rw [superSign, if_neg (by decide)]
  have sg_1_2 : superSign K (parity 1) (parity 2) = 1 := by rw [superSign, if_neg (by decide)]
  have sg_1_3 : superSign K (parity 1) (parity 3) = 1 := by rw [superSign, if_neg (by decide)]
  have sg_1_4 : superSign K (parity 1) (parity 4) = 1 := by rw [superSign, if_neg (by decide)]
  have sg_2_0 : superSign K (parity 2) (parity 0) = 1 := by rw [superSign, if_neg (by decide)]
  have sg_2_1 : superSign K (parity 2) (parity 1) = 1 := by rw [superSign, if_neg (by decide)]
  have sg_2_2 : superSign K (parity 2) (parity 2) = 1 := by rw [superSign, if_neg (by decide)]
  have sg_2_3 : superSign K (parity 2) (parity 3) = 1 := by rw [superSign, if_neg (by decide)]
  have sg_2_4 : superSign K (parity 2) (parity 4) = 1 := by rw [superSign, if_neg (by decide)]
  have sg_3_0 : superSign K (parity 3) (parity 0) = 1 := by rw [superSign, if_neg (by decide)]
  have sg_3_1 : superSign K (parity 3) (parity 1) = 1 := by rw [superSign, if_neg (by decide)]
  have sg_3_2 : superSign K (parity 3) (parity 2) = 1 := by rw [superSign, if_neg (by decide)]
  have sg_3_3 : superSign K (parity 3) (parity 3) = -1 := by rw [superSign, if_pos (by decide)]
  have sg_3_4 : superSign K (parity 3) (parity 4) = -1 := by rw [superSign, if_pos (by decide)]
  have sg_4_0 : superSign K (parity 4) (parity 0) = 1 := by rw [superSign, if_neg (by decide)]
  have sg_4_1 : superSign K (parity 4) (parity 1) = 1 := by rw [superSign, if_neg (by decide)]
  have sg_4_2 : superSign K (parity 4) (parity 2) = 1 := by rw [superSign, if_neg (by decide)]
  have sg_4_3 : superSign K (parity 4) (parity 3) = -1 := by rw [superSign, if_pos (by decide)]
  have sg_4_4 : superSign K (parity 4) (parity 4) = -1 := by rw [superSign, if_pos (by decide)]
  have z_0_0_3 : mul (bv 0) (bv 0) 3 = 0 := hpz 0 0 3 (by decide)
  have z_0_0_4 : mul (bv 0) (bv 0) 4 = 0 := hpz 0 0 4 (by decide)
  have z_0_1_3 : mul (bv 0) (bv 1) 3 = 0 := hpz 0 1 3 (by decide)
  have z_0_1_4 : mul (bv 0) (bv 1) 4 = 0 := hpz 0 1 4 (by decide)
  have z_0_2_3 : mul (bv 0) (bv 2) 3 = 0 := hpz 0 2 3 (by decide)
  have z_0_2_4 : mul (bv 0) (bv 2) 4 = 0 := hpz 0 2 4 (by decide)
  have z_0_3_0 : mul (bv 0) (bv 3) 0 = 0 := hpz 0 3 0 (by decide)
  have z_0_3_1 : mul (bv 0) (bv 3) 1 = 0 := hpz 0 3 1 (by decide)
  have z_0_3_2 : mul (bv 0) (bv 3) 2 = 0 := hpz 0 3 2 (by decide)
  have z_0_4_0 : mul (bv 0) (bv 4) 0 = 0 := hpz 0 4 0 (by decide)
  have z_0_4_1 : mul (bv 0) (bv 4) 1 = 0 := hpz 0 4 1 (by decide)
  have z_0_4_2 : mul (bv 0) (bv 4) 2 = 0 := hpz 0 4 2 (by decide)
  have v_1_0_0 : mul (bv 1) (bv 0) 0 = (1) * (mul (bv 0) (bv 1) 0 - (0)) := by
    have h := hcm 0 1 0; rw [sg_0_1, show brk 0 1 0 = (0 : K) from rfl] at h
    linear_combination (-1) * h
  have v_1_0_1 : mul (bv 1) (bv 0) 1 = (1) * (mul (bv 0) (bv 1) 1 - (0)) := by
    have h := hcm 0 1 1; rw [sg_0_1, show brk 0 1 1 = (0 : K) from rfl] at h
    linear_combination (-1) * h
  have v_1_0_2 : mul (bv 1) (bv 0) 2 = (1) * (mul (bv 0) (bv 1) 2 - (1)) := by
    have h := hcm 0 1 2; rw [sg_0_1, show brk 0 1 2 = (1 : K) from rfl] at h
    linear_combination (-1) * h
  have z_1_0_3 : mul (bv 1) (bv 0) 3 = 0 := hpz 1 0 3 (by decide)
  have z_1_0_4 : mul (bv 1) (bv 0) 4 = 0 := hpz 1 0 4 (by decide)
  have z_1_1_3 : mul (bv 1) (bv 1) 3 = 0 := hpz 1 1 3 (by decide)
  have z_1_1_4 : mul (bv 1) (bv 1) 4 = 0 := hpz 1 1 4 (by decide)
  have z_1_2_3 : mul (bv 1) (bv 2) 3 = 0 := hpz 1 2 3 (by decide)
  have z_1_2_4 : mul (bv 1) (bv 2) 4 = 0 := hpz 1 2 4 (by decide)
  have z_1_3_0 : mul (bv 1) (bv 3) 0 = 0 := hpz 1 3 0 (by decide)
  have z_1_3_1 : mul (bv 1) (bv 3) 1 = 0 := hpz 1 3 1 (by decide)
  have z_1_3_2 : mul (bv 1) (bv 3) 2 = 0 := hpz 1 3 2 (by decide)
  have z_1_4_0 : mul (bv 1) (bv 4) 0 = 0 := hpz 1 4 0 (by decide)
  have z_1_4_1 : mul (bv 1) (bv 4) 1 = 0 := hpz 1 4 1 (by decide)
  have z_1_4_2 : mul (bv 1) (bv 4) 2 = 0 := hpz 1 4 2 (by decide)
  have v_2_0_0 : mul (bv 2) (bv 0) 0 = (1) * (mul (bv 0) (bv 2) 0 - (-2)) := by
    have h := hcm 0 2 0; rw [sg_0_2, show brk 0 2 0 = (-2 : K) from rfl] at h
    linear_combination (-1) * h
  have v_2_0_1 : mul (bv 2) (bv 0) 1 = (1) * (mul (bv 0) (bv 2) 1 - (0)) := by
    have h := hcm 0 2 1; rw [sg_0_2, show brk 0 2 1 = (0 : K) from rfl] at h
    linear_combination (-1) * h
  have v_2_0_2 : mul (bv 2) (bv 0) 2 = (1) * (mul (bv 0) (bv 2) 2 - (0)) := by
    have h := hcm 0 2 2; rw [sg_0_2, show brk 0 2 2 = (0 : K) from rfl] at h
    linear_combination (-1) * h
  have z_2_0_3 : mul (bv 2) (bv 0) 3 = 0 := hpz 2 0 3 (by decide)
  have z_2_0_4 : mul (bv 2) (bv 0) 4 = 0 := hpz 2 0 4 (by decide)
  have v_2_1_0 : mul (bv 2) (bv 1) 0 = (1) * (mul (bv 1) (bv 2) 0 - (0)) := by
    have h := hcm 1 2 0; rw [sg_1_2, show brk 1 2 0 = (0 : K) from rfl] at h
    linear_combination (-1) * h
  have v_2_1_1 : mul (bv 2) (bv 1) 1 = (1) * (mul (bv 1) (bv 2) 1 - (2)) := by
    have h := hcm 1 2 1; rw [sg_1_2, show brk 1 2 1 = (2 : K) from rfl] at h
    linear_combination (-1) * h
  have v_2_1_2 : mul (bv 2) (bv 1) 2 = (1) * (mul (bv 1) (bv 2) 2 - (0)) := by
    have h := hcm 1 2 2; rw [sg_1_2, show brk 1 2 2 = (0 : K) from rfl] at h
    linear_combination (-1) * h
  have z_2_1_3 : mul (bv 2) (bv 1) 3 = 0 := hpz 2 1 3 (by decide)
  have z_2_1_4 : mul (bv 2) (bv 1) 4 = 0 := hpz 2 1 4 (by decide)
  have z_2_2_3 : mul (bv 2) (bv 2) 3 = 0 := hpz 2 2 3 (by decide)
  have z_2_2_4 : mul (bv 2) (bv 2) 4 = 0 := hpz 2 2 4 (by decide)
  have z_2_3_0 : mul (bv 2) (bv 3) 0 = 0 := hpz 2 3 0 (by decide)
  have z_2_3_1 : mul (bv 2) (bv 3) 1 = 0 := hpz 2 3 1 (by decide)
  have z_2_3_2 : mul (bv 2) (bv 3) 2 = 0 := hpz 2 3 2 (by decide)
  have z_2_4_0 : mul (bv 2) (bv 4) 0 = 0 := hpz 2 4 0 (by decide)
  have z_2_4_1 : mul (bv 2) (bv 4) 1 = 0 := hpz 2 4 1 (by decide)
  have z_2_4_2 : mul (bv 2) (bv 4) 2 = 0 := hpz 2 4 2 (by decide)
  have z_3_0_0 : mul (bv 3) (bv 0) 0 = 0 := hpz 3 0 0 (by decide)
  have z_3_0_1 : mul (bv 3) (bv 0) 1 = 0 := hpz 3 0 1 (by decide)
  have z_3_0_2 : mul (bv 3) (bv 0) 2 = 0 := hpz 3 0 2 (by decide)
  have v_3_0_3 : mul (bv 3) (bv 0) 3 = (1) * (mul (bv 0) (bv 3) 3 - (0)) := by
    have h := hcm 0 3 3; rw [sg_0_3, show brk 0 3 3 = (0 : K) from rfl] at h
    linear_combination (-1) * h
  have v_3_0_4 : mul (bv 3) (bv 0) 4 = (1) * (mul (bv 0) (bv 3) 4 - (0)) := by
    have h := hcm 0 3 4; rw [sg_0_3, show brk 0 3 4 = (0 : K) from rfl] at h
    linear_combination (-1) * h
  have z_3_1_0 : mul (bv 3) (bv 1) 0 = 0 := hpz 3 1 0 (by decide)
  have z_3_1_1 : mul (bv 3) (bv 1) 1 = 0 := hpz 3 1 1 (by decide)
  have z_3_1_2 : mul (bv 3) (bv 1) 2 = 0 := hpz 3 1 2 (by decide)
  have v_3_1_3 : mul (bv 3) (bv 1) 3 = (1) * (mul (bv 1) (bv 3) 3 - (0)) := by
    have h := hcm 1 3 3; rw [sg_1_3, show brk 1 3 3 = (0 : K) from rfl] at h
    linear_combination (-1) * h
  have v_3_1_4 : mul (bv 3) (bv 1) 4 = (1) * (mul (bv 1) (bv 3) 4 - (-1)) := by
    have h := hcm 1 3 4; rw [sg_1_3, show brk 1 3 4 = (-1 : K) from rfl] at h
    linear_combination (-1) * h
  have z_3_2_0 : mul (bv 3) (bv 2) 0 = 0 := hpz 3 2 0 (by decide)
  have z_3_2_1 : mul (bv 3) (bv 2) 1 = 0 := hpz 3 2 1 (by decide)
  have z_3_2_2 : mul (bv 3) (bv 2) 2 = 0 := hpz 3 2 2 (by decide)
  have v_3_2_3 : mul (bv 3) (bv 2) 3 = (1) * (mul (bv 2) (bv 3) 3 - (1)) := by
    have h := hcm 2 3 3; rw [sg_2_3, show brk 2 3 3 = (1 : K) from rfl] at h
    linear_combination (-1) * h
  have v_3_2_4 : mul (bv 3) (bv 2) 4 = (1) * (mul (bv 2) (bv 3) 4 - (0)) := by
    have h := hcm 2 3 4; rw [sg_2_3, show brk 2 3 4 = (0 : K) from rfl] at h
    linear_combination (-1) * h
  have v_3_3_0 : mul (bv 3) (bv 3) 0 = (1) := by
    have h := hcm 3 3 0; rw [sg_3_3, show brk 3 3 0 = (2 : K) from rfl] at h
    exact mul_left_cancel₀ h2 (by linear_combination h)
  have v_3_3_1 : mul (bv 3) (bv 3) 1 = (0) := by
    have h := hcm 3 3 1; rw [sg_3_3, show brk 3 3 1 = (0 : K) from rfl] at h
    exact mul_left_cancel₀ h2 (by linear_combination h)
  have v_3_3_2 : mul (bv 3) (bv 3) 2 = (0) := by
    have h := hcm 3 3 2; rw [sg_3_3, show brk 3 3 2 = (0 : K) from rfl] at h
    exact mul_left_cancel₀ h2 (by linear_combination h)
  have z_3_3_3 : mul (bv 3) (bv 3) 3 = 0 := hpz 3 3 3 (by decide)
  have z_3_3_4 : mul (bv 3) (bv 3) 4 = 0 := hpz 3 3 4 (by decide)
  have z_3_4_3 : mul (bv 3) (bv 4) 3 = 0 := hpz 3 4 3 (by decide)
  have z_3_4_4 : mul (bv 3) (bv 4) 4 = 0 := hpz 3 4 4 (by decide)
  have z_4_0_0 : mul (bv 4) (bv 0) 0 = 0 := hpz 4 0 0 (by decide)
  have z_4_0_1 : mul (bv 4) (bv 0) 1 = 0 := hpz 4 0 1 (by decide)
  have z_4_0_2 : mul (bv 4) (bv 0) 2 = 0 := hpz 4 0 2 (by decide)
  have v_4_0_3 : mul (bv 4) (bv 0) 3 = (1) * (mul (bv 0) (bv 4) 3 - (-1)) := by
    have h := hcm 0 4 3; rw [sg_0_4, show brk 0 4 3 = (-1 : K) from rfl] at h
    linear_combination (-1) * h
  have v_4_0_4 : mul (bv 4) (bv 0) 4 = (1) * (mul (bv 0) (bv 4) 4 - (0)) := by
    have h := hcm 0 4 4; rw [sg_0_4, show brk 0 4 4 = (0 : K) from rfl] at h
    linear_combination (-1) * h
  have z_4_1_0 : mul (bv 4) (bv 1) 0 = 0 := hpz 4 1 0 (by decide)
  have z_4_1_1 : mul (bv 4) (bv 1) 1 = 0 := hpz 4 1 1 (by decide)
  have z_4_1_2 : mul (bv 4) (bv 1) 2 = 0 := hpz 4 1 2 (by decide)
  have v_4_1_3 : mul (bv 4) (bv 1) 3 = (1) * (mul (bv 1) (bv 4) 3 - (0)) := by
    have h := hcm 1 4 3; rw [sg_1_4, show brk 1 4 3 = (0 : K) from rfl] at h
    linear_combination (-1) * h
  have v_4_1_4 : mul (bv 4) (bv 1) 4 = (1) * (mul (bv 1) (bv 4) 4 - (0)) := by
    have h := hcm 1 4 4; rw [sg_1_4, show brk 1 4 4 = (0 : K) from rfl] at h
    linear_combination (-1) * h
  have z_4_2_0 : mul (bv 4) (bv 2) 0 = 0 := hpz 4 2 0 (by decide)
  have z_4_2_1 : mul (bv 4) (bv 2) 1 = 0 := hpz 4 2 1 (by decide)
  have z_4_2_2 : mul (bv 4) (bv 2) 2 = 0 := hpz 4 2 2 (by decide)
  have v_4_2_3 : mul (bv 4) (bv 2) 3 = (1) * (mul (bv 2) (bv 4) 3 - (0)) := by
    have h := hcm 2 4 3; rw [sg_2_4, show brk 2 4 3 = (0 : K) from rfl] at h
    linear_combination (-1) * h
  have v_4_2_4 : mul (bv 4) (bv 2) 4 = (1) * (mul (bv 2) (bv 4) 4 - (-1)) := by
    have h := hcm 2 4 4; rw [sg_2_4, show brk 2 4 4 = (-1 : K) from rfl] at h
    linear_combination (-1) * h
  have v_4_3_0 : mul (bv 4) (bv 3) 0 = (-1) * (mul (bv 3) (bv 4) 0 - (0)) := by
    have h := hcm 3 4 0; rw [sg_3_4, show brk 3 4 0 = (0 : K) from rfl] at h
    linear_combination (1) * h
  have v_4_3_1 : mul (bv 4) (bv 3) 1 = (-1) * (mul (bv 3) (bv 4) 1 - (0)) := by
    have h := hcm 3 4 1; rw [sg_3_4, show brk 3 4 1 = (0 : K) from rfl] at h
    linear_combination (1) * h
  have v_4_3_2 : mul (bv 4) (bv 3) 2 = (-1) * (mul (bv 3) (bv 4) 2 - (1)) := by
    have h := hcm 3 4 2; rw [sg_3_4, show brk 3 4 2 = (1 : K) from rfl] at h
    linear_combination (1) * h
  have z_4_3_3 : mul (bv 4) (bv 3) 3 = 0 := hpz 4 3 3 (by decide)
  have z_4_3_4 : mul (bv 4) (bv 3) 4 = 0 := hpz 4 3 4 (by decide)
  have v_4_4_0 : mul (bv 4) (bv 4) 0 = (0) := by
    have h := hcm 4 4 0; rw [sg_4_4, show brk 4 4 0 = (0 : K) from rfl] at h
    exact mul_left_cancel₀ h2 (by linear_combination h)
  have v_4_4_1 : mul (bv 4) (bv 4) 1 = (-1) := by
    have h := hcm 4 4 1; rw [sg_4_4, show brk 4 4 1 = (-2 : K) from rfl] at h
    exact mul_left_cancel₀ h2 (by linear_combination h)
  have v_4_4_2 : mul (bv 4) (bv 4) 2 = (0) := by
    have h := hcm 4 4 2; rw [sg_4_4, show brk 4 4 2 = (0 : K) from rfl] at h
    exact mul_left_cancel₀ h2 (by linear_combination h)
  have z_4_4_3 : mul (bv 4) (bv 4) 3 = 0 := hpz 4 4 3 (by decide)
  have z_4_4_4 : mul (bv 4) (bv 4) 4 = 0 := hpz 4 4 4 (by decide)
  have := hls 0 1 0 0
  have := hls 0 1 0 1
  have := hls 0 1 0 2
  have := hls 0 1 1 0
  have := hls 0 1 1 1
  have := hls 0 1 1 2
  have := hls 0 1 2 0
  have := hls 0 1 2 1
  have := hls 0 1 2 2
  have := hls 0 1 3 3
  have := hls 0 1 3 4
  have := hls 0 1 4 3
  have := hls 0 1 4 4
  have := hls 0 2 0 0
  have := hls 0 2 0 1
  have := hls 0 2 0 2
  have := hls 0 2 1 0
  have := hls 0 2 1 1
  have := hls 0 2 1 2
  have := hls 0 2 2 0
  have := hls 0 2 2 1
  have := hls 0 2 2 2
  have := hls 0 2 3 3
  have := hls 0 2 3 4
  have := hls 0 2 4 3
  have := hls 0 2 4 4
  have := hls 0 3 0 3
  have := hls 0 3 0 4
  have := hls 0 3 1 3
  have := hls 0 3 1 4
  have := hls 0 3 2 3
  have := hls 0 3 2 4
  have := hls 0 3 3 0
  have := hls 0 3 3 1
  have := hls 0 3 3 2
  have := hls 0 3 4 0
  have := hls 0 3 4 1
  have := hls 0 3 4 2
  have := hls 0 4 0 3
  have := hls 0 4 0 4
  have := hls 0 4 1 3
  have := hls 0 4 1 4
  have := hls 0 4 2 3
  have := hls 0 4 2 4
  have := hls 0 4 3 0
  have := hls 0 4 3 1
  have := hls 0 4 3 2
  have := hls 0 4 4 0
  have := hls 0 4 4 1
  have := hls 0 4 4 2
  have := hls 1 0 0 0
  have := hls 1 0 0 1
  have := hls 1 0 0 2
  have := hls 1 0 1 0
  have := hls 1 0 1 1
  have := hls 1 0 1 2
  have := hls 1 0 2 0
  have := hls 1 0 2 1
  have := hls 1 0 2 2
  have := hls 1 0 3 3
  have := hls 1 0 3 4
  have := hls 1 0 4 3
  have := hls 1 0 4 4
  have := hls 1 2 0 0
  have := hls 1 2 0 1
  have := hls 1 2 0 2
  have := hls 1 2 1 0
  have := hls 1 2 1 1
  have := hls 1 2 1 2
  have := hls 1 2 2 0
  have := hls 1 2 2 1
  have := hls 1 2 2 2
  have := hls 1 2 3 3
  have := hls 1 2 3 4
  have := hls 1 2 4 3
  have := hls 1 2 4 4
  have := hls 1 3 0 3
  have := hls 1 3 0 4
  have := hls 1 3 1 3
  have := hls 1 3 1 4
  have := hls 1 3 2 3
  have := hls 1 3 2 4
  have := hls 1 3 3 0
  have := hls 1 3 3 1
  have := hls 1 3 3 2
  have := hls 1 3 4 0
  have := hls 1 3 4 1
  have := hls 1 3 4 2
  have := hls 1 4 0 3
  have := hls 1 4 0 4
  have := hls 1 4 1 3
  have := hls 1 4 1 4
  have := hls 1 4 2 3
  have := hls 1 4 2 4
  have := hls 1 4 3 0
  have := hls 1 4 3 1
  have := hls 1 4 3 2
  have := hls 1 4 4 0
  have := hls 1 4 4 1
  have := hls 1 4 4 2
  have := hls 2 0 0 0
  have := hls 2 0 0 1
  have := hls 2 0 0 2
  have := hls 2 0 1 0
  have := hls 2 0 1 1
  have := hls 2 0 1 2
  have := hls 2 0 2 0
  have := hls 2 0 2 1
  have := hls 2 0 2 2
  have := hls 2 0 3 3
  have := hls 2 0 3 4
  have := hls 2 0 4 3
  have := hls 2 0 4 4
  have := hls 2 1 0 0
  have := hls 2 1 0 1
  have := hls 2 1 0 2
  have := hls 2 1 1 0
  have := hls 2 1 1 1
  have := hls 2 1 1 2
  have := hls 2 1 2 0
  have := hls 2 1 2 1
  have := hls 2 1 2 2
  have := hls 2 1 3 3
  have := hls 2 1 3 4
  have := hls 2 1 4 3
  have := hls 2 1 4 4
  have := hls 2 3 0 3
  have := hls 2 3 0 4
  have := hls 2 3 1 3
  have := hls 2 3 1 4
  have := hls 2 3 2 3
  have := hls 2 3 2 4
  have := hls 2 3 3 0
  have := hls 2 3 3 1
  have := hls 2 3 3 2
  have := hls 2 3 4 0
  have := hls 2 3 4 1
  have := hls 2 3 4 2
  have := hls 2 4 0 3
  have := hls 2 4 0 4
  have := hls 2 4 1 3
  have := hls 2 4 1 4
  have := hls 2 4 2 3
  have := hls 2 4 2 4
  have := hls 2 4 3 0
  have := hls 2 4 3 1
  have := hls 2 4 3 2
  have := hls 2 4 4 0
  have := hls 2 4 4 1
  have := hls 2 4 4 2
  have := hls 3 0 0 3
  have := hls 3 0 0 4
  have := hls 3 0 1 3
  have := hls 3 0 1 4
  have := hls 3 0 2 3
  have := hls 3 0 2 4
  have := hls 3 0 3 0
  have := hls 3 0 3 1
  have := hls 3 0 3 2
  have := hls 3 0 4 0
  have := hls 3 0 4 1
  have := hls 3 0 4 2
  have := hls 3 1 0 3
  have := hls 3 1 0 4
  have := hls 3 1 1 3
  have := hls 3 1 1 4
  have := hls 3 1 2 3
  have := hls 3 1 2 4
  have := hls 3 1 3 0
  have := hls 3 1 3 1
  have := hls 3 1 3 2
  have := hls 3 1 4 0
  have := hls 3 1 4 1
  have := hls 3 1 4 2
  have := hls 3 2 0 3
  have := hls 3 2 0 4
  have := hls 3 2 1 3
  have := hls 3 2 1 4
  have := hls 3 2 2 3
  have := hls 3 2 2 4
  have := hls 3 2 3 0
  have := hls 3 2 3 1
  have := hls 3 2 3 2
  have := hls 3 2 4 0
  have := hls 3 2 4 1
  have := hls 3 2 4 2
  have := hls 3 3 0 0
  have := hls 3 3 0 1
  have := hls 3 3 0 2
  have := hls 3 3 1 0
  have := hls 3 3 1 1
  have := hls 3 3 1 2
  have := hls 3 3 2 0
  have := hls 3 3 2 1
  have := hls 3 3 2 2
  have := hls 3 3 4 3
  have := hls 3 3 4 4
  have := hls 3 4 0 0
  have := hls 3 4 0 1
  have := hls 3 4 0 2
  have := hls 3 4 1 0
  have := hls 3 4 1 1
  have := hls 3 4 1 2
  have := hls 3 4 2 0
  have := hls 3 4 2 1
  have := hls 3 4 2 2
  have := hls 3 4 3 3
  have := hls 3 4 3 4
  have := hls 3 4 4 3
  have := hls 3 4 4 4
  have := hls 4 0 0 3
  have := hls 4 0 0 4
  have := hls 4 0 1 3
  have := hls 4 0 1 4
  have := hls 4 0 2 3
  have := hls 4 0 2 4
  have := hls 4 0 3 0
  have := hls 4 0 3 1
  have := hls 4 0 3 2
  have := hls 4 0 4 0
  have := hls 4 0 4 1
  have := hls 4 0 4 2
  have := hls 4 1 0 3
  have := hls 4 1 0 4
  have := hls 4 1 1 3
  have := hls 4 1 1 4
  have := hls 4 1 2 3
  have := hls 4 1 2 4
  have := hls 4 1 3 0
  have := hls 4 1 3 1
  have := hls 4 1 3 2
  have := hls 4 1 4 0
  have := hls 4 1 4 1
  have := hls 4 1 4 2
  have := hls 4 2 0 3
  have := hls 4 2 0 4
  have := hls 4 2 1 3
  have := hls 4 2 1 4
  have := hls 4 2 2 3
  have := hls 4 2 2 4
  have := hls 4 2 3 0
  have := hls 4 2 3 1
  have := hls 4 2 3 2
  have := hls 4 2 4 0
  have := hls 4 2 4 1
  have := hls 4 2 4 2
  have := hls 4 3 0 0
  have := hls 4 3 0 1
  have := hls 4 3 0 2
  have := hls 4 3 1 0
  have := hls 4 3 1 1
  have := hls 4 3 1 2
  have := hls 4 3 2 0
  have := hls 4 3 2 1
  have := hls 4 3 2 2
  have := hls 4 3 3 3
  have := hls 4 3 3 4
  have := hls 4 3 4 3
  have := hls 4 3 4 4
  have := hls 4 4 0 0
  have := hls 4 4 0 1
  have := hls 4 4 0 2
  have := hls 4 4 1 0
  have := hls 4 4 1 1
  have := hls 4 4 1 2
  have := hls 4 4 2 0
  have := hls 4 4 2 1
  have := hls 4 4 2 2
  have := hls 4 4 3 3
  have := hls 4 4 3 4
  simp only [sg_0_0, sg_0_1, sg_0_2, sg_0_3, sg_0_4, sg_1_0, sg_1_1, sg_1_2, sg_1_3, sg_1_4, sg_2_0, sg_2_1, sg_2_2, sg_2_3, sg_2_4, sg_3_0, sg_3_1, sg_3_2, sg_3_3, sg_3_4, sg_4_0, sg_4_1, sg_4_2, sg_4_3, sg_4_4, Fin.sum_univ_five, z_0_0_3, z_0_0_4, z_0_1_3, z_0_1_4, z_0_2_3, z_0_2_4, z_0_3_0, z_0_3_1, z_0_3_2, z_0_4_0, z_0_4_1, z_0_4_2, v_1_0_0, v_1_0_1, v_1_0_2, z_1_0_3, z_1_0_4, z_1_1_3, z_1_1_4, z_1_2_3, z_1_2_4, z_1_3_0, z_1_3_1, z_1_3_2, z_1_4_0, z_1_4_1, z_1_4_2, v_2_0_0, v_2_0_1, v_2_0_2, z_2_0_3, z_2_0_4, v_2_1_0, v_2_1_1, v_2_1_2, z_2_1_3, z_2_1_4, z_2_2_3, z_2_2_4, z_2_3_0, z_2_3_1, z_2_3_2, z_2_4_0, z_2_4_1, z_2_4_2, z_3_0_0, z_3_0_1, z_3_0_2, v_3_0_3, v_3_0_4, z_3_1_0, z_3_1_1, z_3_1_2, v_3_1_3, v_3_1_4, z_3_2_0, z_3_2_1, z_3_2_2, v_3_2_3, v_3_2_4, v_3_3_0, v_3_3_1, v_3_3_2, z_3_3_3, z_3_3_4, z_3_4_3, z_3_4_4, z_4_0_0, z_4_0_1, z_4_0_2, v_4_0_3, v_4_0_4, z_4_1_0, z_4_1_1, z_4_1_2, v_4_1_3, v_4_1_4, z_4_2_0, z_4_2_1, z_4_2_2, v_4_2_3, v_4_2_4, v_4_3_0, v_4_3_1, v_4_3_2, z_4_3_3, z_4_3_4, v_4_4_0, v_4_4_1, v_4_4_2, z_4_4_3, z_4_4_4] at *
  grind

end OMA.P_arxiv_2610_12489

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_12489.main :=
  OMA.P_arxiv_2610_12489.main_proof
