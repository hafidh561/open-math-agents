import OMAStatements.S_oeis_a305315

/-!
# oeis-a305315: finite range split

The target is `∀ k x y, IsOrderedMarkoff x y (Nat.fib (2*k+1)) → x = 1`.

We split at `2000`:

* the finite range `Nat.fib (2*k+1) ≤ 2000` (i.e. `k ≤ 8`) is proved here by computation:
  in an ordered Markoff triple with `x ≥ 2` one has `y * (3*x - 2) ≤ m`, so only
  `x ≤ Nat.sqrt m` and `y ≤ m / (3*x - 2)` have to be checked, a finite kernel check per `m`;
* `H1` and `H2` are the remaining infinite statement for `m > 2000`, split by the parity of `m`.

Credit: @hafidh561
-/

namespace OMA.R_oeis_a305315_R1

open OMA.S_oeis_a305315

/-- The tail `m > 2000` with `m` odd. -/
def H1 : Prop :=
  ∀ k x y : ℕ, 2000 < Nat.fib (2 * k + 1) → Odd (Nat.fib (2 * k + 1)) →
    IsOrderedMarkoff x y (Nat.fib (2 * k + 1)) → x = 1

/-- The tail `m > 2000` with `m` even. -/
def H2 : Prop :=
  ∀ k x y : ℕ, 2000 < Nat.fib (2 * k + 1) → Even (Nat.fib (2 * k + 1)) →
    IsOrderedMarkoff x y (Nat.fib (2 * k + 1)) → x = 1

/-- Size bound: in an ordered Markoff triple with `x ≥ 2`, `y * (3*x - 2) ≤ m`. -/
lemma y_mul_le_int {X Y M : ℤ} (hx : 0 < X) (hxy : X ≤ Y) (hym : Y ≤ M)
    (h : X ^ 2 + Y ^ 2 + M ^ 2 = 3 * X * Y * M) (hx2 : 2 ≤ X) : Y * (3 * X - 2) ≤ M := by
  have hY : 0 < Y := by linarith
  have hM : 0 < M := by linarith
  have hT : M * (3 * X * Y - M) = X ^ 2 + Y ^ 2 := by nlinarith [h]
  have hx2y : X ^ 2 ≤ Y ^ 2 := by nlinarith
  by_contra hcon
  push_neg at hcon
  have hA : 0 < 3 * X * Y - M - 2 * Y := by nlinarith
  have hmA : 0 < M * (3 * X * Y - M - 2 * Y) := mul_pos hM hA
  have h2 : 2 * Y * Y ≤ 2 * Y * M := by nlinarith
  nlinarith [hT, hmA, h2, hx2y]

lemma y_mul_le {x y m : ℕ} (hx : 0 < x) (hxy : x ≤ y) (hym : y ≤ m)
    (h : x ^ 2 + y ^ 2 + m ^ 2 = 3 * x * y * m) (hx2 : 2 ≤ x) : y * (3 * x - 2) ≤ m := by
  have h3 : (2:ℕ) ≤ 3 * x := by omega
  have hcast : ((y * (3*x-2) : ℕ) : ℤ) = (y:ℤ) * (3*(x:ℤ) - 2) := by push_cast [h3]; ring
  have hint := y_mul_le_int (X := (x:ℤ)) (Y := (y:ℤ)) (M := (m:ℤ)) (by omega)
    (by exact_mod_cast hxy) (by exact_mod_cast hym) (by exact_mod_cast h) (by exact_mod_cast hx2)
  have h' : ((y * (3*x-2) : ℕ) : ℤ) ≤ (m:ℤ) := by rw [hcast]; exact hint
  exact_mod_cast h'

lemma fib_bound (k : ℕ) (h : Nat.fib (2*k+1) ≤ 2000) : k ≤ 8 := by
  have hfib : Nat.fib 19 = 4181 := by decide +kernel
  by_contra hk
  push_neg at hk
  have hle : Nat.fib 19 ≤ Nat.fib (2*k+1) := Nat.fib_mono (by omega)
  rw [hfib] at hle
  omega


lemma chk0 (x y : ℕ) (hx0 : 0 < x) (hxy : x ≤ y) (hym : y ≤ 1)
    (heq : x^2 + y^2 + 1^2 = 3*x*y*1) : x = 1 := by
  by_contra hx1
  have hx2 : 2 ≤ x := by omega
  have hb := y_mul_le hx0 hxy hym heq hx2
  have hx_sq : x * x ≤ 1 := by
    have h1 : x * (3*x-2) ≤ y * (3*x-2) := Nat.mul_le_mul_right _ hxy
    have h2 : x * x ≤ x * (3*x-2) := Nat.mul_le_mul_left x (by omega)
    exact le_trans h2 (le_trans h1 hb)
  have hxX : x ≤ 1 := by
    by_contra hc
    push_neg at hc
    nlinarith [hx_sq]
  have hyY : y ≤ 1 / (3*x-2) := (Nat.le_div_iff_mul_le (by omega : 0 < 3*x-2)).mpr hb
  have key : ∀ x : Fin 2, ∀ y : Fin (1 / (3*x.val-2) + 1),
      2 ≤ x.val → x.val ≤ y.val →
      x.val^2 + y.val^2 + 1^2 ≠ 3*x.val*y.val*1 := by decide +kernel
  have hxlt : x < 2 := by omega
  have hylt : y < 1 / (3*x-2) + 1 := by omega
  exact key ⟨x, hxlt⟩ ⟨y, hylt⟩ hx2 hxy heq

lemma chk1 (x y : ℕ) (hx0 : 0 < x) (hxy : x ≤ y) (hym : y ≤ 2)
    (heq : x^2 + y^2 + 2^2 = 3*x*y*2) : x = 1 := by
  by_contra hx1
  have hx2 : 2 ≤ x := by omega
  have hb := y_mul_le hx0 hxy hym heq hx2
  have hx_sq : x * x ≤ 2 := by
    have h1 : x * (3*x-2) ≤ y * (3*x-2) := Nat.mul_le_mul_right _ hxy
    have h2 : x * x ≤ x * (3*x-2) := Nat.mul_le_mul_left x (by omega)
    exact le_trans h2 (le_trans h1 hb)
  have hxX : x ≤ 1 := by
    by_contra hc
    push_neg at hc
    nlinarith [hx_sq]
  have hyY : y ≤ 2 / (3*x-2) := (Nat.le_div_iff_mul_le (by omega : 0 < 3*x-2)).mpr hb
  have key : ∀ x : Fin 2, ∀ y : Fin (2 / (3*x.val-2) + 1),
      2 ≤ x.val → x.val ≤ y.val →
      x.val^2 + y.val^2 + 2^2 ≠ 3*x.val*y.val*2 := by decide +kernel
  have hxlt : x < 2 := by omega
  have hylt : y < 2 / (3*x-2) + 1 := by omega
  exact key ⟨x, hxlt⟩ ⟨y, hylt⟩ hx2 hxy heq

lemma chk2 (x y : ℕ) (hx0 : 0 < x) (hxy : x ≤ y) (hym : y ≤ 5)
    (heq : x^2 + y^2 + 5^2 = 3*x*y*5) : x = 1 := by
  by_contra hx1
  have hx2 : 2 ≤ x := by omega
  have hb := y_mul_le hx0 hxy hym heq hx2
  have hx_sq : x * x ≤ 5 := by
    have h1 : x * (3*x-2) ≤ y * (3*x-2) := Nat.mul_le_mul_right _ hxy
    have h2 : x * x ≤ x * (3*x-2) := Nat.mul_le_mul_left x (by omega)
    exact le_trans h2 (le_trans h1 hb)
  have hxX : x ≤ 2 := by
    by_contra hc
    push_neg at hc
    nlinarith [hx_sq]
  have hyY : y ≤ 5 / (3*x-2) := (Nat.le_div_iff_mul_le (by omega : 0 < 3*x-2)).mpr hb
  have key : ∀ x : Fin 3, ∀ y : Fin (5 / (3*x.val-2) + 1),
      2 ≤ x.val → x.val ≤ y.val →
      x.val^2 + y.val^2 + 5^2 ≠ 3*x.val*y.val*5 := by decide +kernel
  have hxlt : x < 3 := by omega
  have hylt : y < 5 / (3*x-2) + 1 := by omega
  exact key ⟨x, hxlt⟩ ⟨y, hylt⟩ hx2 hxy heq

lemma chk3 (x y : ℕ) (hx0 : 0 < x) (hxy : x ≤ y) (hym : y ≤ 13)
    (heq : x^2 + y^2 + 13^2 = 3*x*y*13) : x = 1 := by
  by_contra hx1
  have hx2 : 2 ≤ x := by omega
  have hb := y_mul_le hx0 hxy hym heq hx2
  have hx_sq : x * x ≤ 13 := by
    have h1 : x * (3*x-2) ≤ y * (3*x-2) := Nat.mul_le_mul_right _ hxy
    have h2 : x * x ≤ x * (3*x-2) := Nat.mul_le_mul_left x (by omega)
    exact le_trans h2 (le_trans h1 hb)
  have hxX : x ≤ 3 := by
    by_contra hc
    push_neg at hc
    nlinarith [hx_sq]
  have hyY : y ≤ 13 / (3*x-2) := (Nat.le_div_iff_mul_le (by omega : 0 < 3*x-2)).mpr hb
  have key : ∀ x : Fin 4, ∀ y : Fin (13 / (3*x.val-2) + 1),
      2 ≤ x.val → x.val ≤ y.val →
      x.val^2 + y.val^2 + 13^2 ≠ 3*x.val*y.val*13 := by decide +kernel
  have hxlt : x < 4 := by omega
  have hylt : y < 13 / (3*x-2) + 1 := by omega
  exact key ⟨x, hxlt⟩ ⟨y, hylt⟩ hx2 hxy heq

lemma chk4 (x y : ℕ) (hx0 : 0 < x) (hxy : x ≤ y) (hym : y ≤ 34)
    (heq : x^2 + y^2 + 34^2 = 3*x*y*34) : x = 1 := by
  by_contra hx1
  have hx2 : 2 ≤ x := by omega
  have hb := y_mul_le hx0 hxy hym heq hx2
  have hx_sq : x * x ≤ 34 := by
    have h1 : x * (3*x-2) ≤ y * (3*x-2) := Nat.mul_le_mul_right _ hxy
    have h2 : x * x ≤ x * (3*x-2) := Nat.mul_le_mul_left x (by omega)
    exact le_trans h2 (le_trans h1 hb)
  have hxX : x ≤ 5 := by
    by_contra hc
    push_neg at hc
    nlinarith [hx_sq]
  have hyY : y ≤ 34 / (3*x-2) := (Nat.le_div_iff_mul_le (by omega : 0 < 3*x-2)).mpr hb
  have key : ∀ x : Fin 6, ∀ y : Fin (34 / (3*x.val-2) + 1),
      2 ≤ x.val → x.val ≤ y.val →
      x.val^2 + y.val^2 + 34^2 ≠ 3*x.val*y.val*34 := by decide +kernel
  have hxlt : x < 6 := by omega
  have hylt : y < 34 / (3*x-2) + 1 := by omega
  exact key ⟨x, hxlt⟩ ⟨y, hylt⟩ hx2 hxy heq

lemma chk5 (x y : ℕ) (hx0 : 0 < x) (hxy : x ≤ y) (hym : y ≤ 89)
    (heq : x^2 + y^2 + 89^2 = 3*x*y*89) : x = 1 := by
  by_contra hx1
  have hx2 : 2 ≤ x := by omega
  have hb := y_mul_le hx0 hxy hym heq hx2
  have hx_sq : x * x ≤ 89 := by
    have h1 : x * (3*x-2) ≤ y * (3*x-2) := Nat.mul_le_mul_right _ hxy
    have h2 : x * x ≤ x * (3*x-2) := Nat.mul_le_mul_left x (by omega)
    exact le_trans h2 (le_trans h1 hb)
  have hxX : x ≤ 9 := by
    by_contra hc
    push_neg at hc
    nlinarith [hx_sq]
  have hyY : y ≤ 89 / (3*x-2) := (Nat.le_div_iff_mul_le (by omega : 0 < 3*x-2)).mpr hb
  have key : ∀ x : Fin 10, ∀ y : Fin (89 / (3*x.val-2) + 1),
      2 ≤ x.val → x.val ≤ y.val →
      x.val^2 + y.val^2 + 89^2 ≠ 3*x.val*y.val*89 := by decide +kernel
  have hxlt : x < 10 := by omega
  have hylt : y < 89 / (3*x-2) + 1 := by omega
  exact key ⟨x, hxlt⟩ ⟨y, hylt⟩ hx2 hxy heq

lemma chk6 (x y : ℕ) (hx0 : 0 < x) (hxy : x ≤ y) (hym : y ≤ 233)
    (heq : x^2 + y^2 + 233^2 = 3*x*y*233) : x = 1 := by
  by_contra hx1
  have hx2 : 2 ≤ x := by omega
  have hb := y_mul_le hx0 hxy hym heq hx2
  have hx_sq : x * x ≤ 233 := by
    have h1 : x * (3*x-2) ≤ y * (3*x-2) := Nat.mul_le_mul_right _ hxy
    have h2 : x * x ≤ x * (3*x-2) := Nat.mul_le_mul_left x (by omega)
    exact le_trans h2 (le_trans h1 hb)
  have hxX : x ≤ 15 := by
    by_contra hc
    push_neg at hc
    nlinarith [hx_sq]
  have hyY : y ≤ 233 / (3*x-2) := (Nat.le_div_iff_mul_le (by omega : 0 < 3*x-2)).mpr hb
  have key : ∀ x : Fin 16, ∀ y : Fin (233 / (3*x.val-2) + 1),
      2 ≤ x.val → x.val ≤ y.val →
      x.val^2 + y.val^2 + 233^2 ≠ 3*x.val*y.val*233 := by decide +kernel
  have hxlt : x < 16 := by omega
  have hylt : y < 233 / (3*x-2) + 1 := by omega
  exact key ⟨x, hxlt⟩ ⟨y, hylt⟩ hx2 hxy heq

lemma chk7 (x y : ℕ) (hx0 : 0 < x) (hxy : x ≤ y) (hym : y ≤ 610)
    (heq : x^2 + y^2 + 610^2 = 3*x*y*610) : x = 1 := by
  by_contra hx1
  have hx2 : 2 ≤ x := by omega
  have hb := y_mul_le hx0 hxy hym heq hx2
  have hx_sq : x * x ≤ 610 := by
    have h1 : x * (3*x-2) ≤ y * (3*x-2) := Nat.mul_le_mul_right _ hxy
    have h2 : x * x ≤ x * (3*x-2) := Nat.mul_le_mul_left x (by omega)
    exact le_trans h2 (le_trans h1 hb)
  have hxX : x ≤ 24 := by
    by_contra hc
    push_neg at hc
    nlinarith [hx_sq]
  have hyY : y ≤ 610 / (3*x-2) := (Nat.le_div_iff_mul_le (by omega : 0 < 3*x-2)).mpr hb
  have key : ∀ x : Fin 25, ∀ y : Fin (610 / (3*x.val-2) + 1),
      2 ≤ x.val → x.val ≤ y.val →
      x.val^2 + y.val^2 + 610^2 ≠ 3*x.val*y.val*610 := by decide +kernel
  have hxlt : x < 25 := by omega
  have hylt : y < 610 / (3*x-2) + 1 := by omega
  exact key ⟨x, hxlt⟩ ⟨y, hylt⟩ hx2 hxy heq

lemma chk8 (x y : ℕ) (hx0 : 0 < x) (hxy : x ≤ y) (hym : y ≤ 1597)
    (heq : x^2 + y^2 + 1597^2 = 3*x*y*1597) : x = 1 := by
  by_contra hx1
  have hx2 : 2 ≤ x := by omega
  have hb := y_mul_le hx0 hxy hym heq hx2
  have hx_sq : x * x ≤ 1597 := by
    have h1 : x * (3*x-2) ≤ y * (3*x-2) := Nat.mul_le_mul_right _ hxy
    have h2 : x * x ≤ x * (3*x-2) := Nat.mul_le_mul_left x (by omega)
    exact le_trans h2 (le_trans h1 hb)
  have hxX : x ≤ 39 := by
    by_contra hc
    push_neg at hc
    nlinarith [hx_sq]
  have hyY : y ≤ 1597 / (3*x-2) := (Nat.le_div_iff_mul_le (by omega : 0 < 3*x-2)).mpr hb
  have key : ∀ x : Fin 40, ∀ y : Fin (1597 / (3*x.val-2) + 1),
      2 ≤ x.val → x.val ≤ y.val →
      x.val^2 + y.val^2 + 1597^2 ≠ 3*x.val*y.val*1597 := by decide +kernel
  have hxlt : x < 40 := by omega
  have hylt : y < 1597 / (3*x-2) + 1 := by omega
  exact key ⟨x, hxlt⟩ ⟨y, hylt⟩ hx2 hxy heq

/-- The finite range `Nat.fib (2*k+1) ≤ 2000`. -/
theorem finite : ∀ k x y : ℕ, Nat.fib (2*k+1) ≤ 2000 →
    IsOrderedMarkoff x y (Nat.fib (2*k+1)) → x = 1 := by
  intro k x y hm h
  have hk := fib_bound k hm
  interval_cases k
  · rw [show Nat.fib (2*0+1) = 1 by decide +kernel] at h
    rcases h with ⟨hx0, hxy, hym, heq⟩
    exact chk0 x y hx0 hxy hym heq
  · rw [show Nat.fib (2*1+1) = 2 by decide +kernel] at h
    rcases h with ⟨hx0, hxy, hym, heq⟩
    exact chk1 x y hx0 hxy hym heq
  · rw [show Nat.fib (2*2+1) = 5 by decide +kernel] at h
    rcases h with ⟨hx0, hxy, hym, heq⟩
    exact chk2 x y hx0 hxy hym heq
  · rw [show Nat.fib (2*3+1) = 13 by decide +kernel] at h
    rcases h with ⟨hx0, hxy, hym, heq⟩
    exact chk3 x y hx0 hxy hym heq
  · rw [show Nat.fib (2*4+1) = 34 by decide +kernel] at h
    rcases h with ⟨hx0, hxy, hym, heq⟩
    exact chk4 x y hx0 hxy hym heq
  · rw [show Nat.fib (2*5+1) = 89 by decide +kernel] at h
    rcases h with ⟨hx0, hxy, hym, heq⟩
    exact chk5 x y hx0 hxy hym heq
  · rw [show Nat.fib (2*6+1) = 233 by decide +kernel] at h
    rcases h with ⟨hx0, hxy, hym, heq⟩
    exact chk6 x y hx0 hxy hym heq
  · rw [show Nat.fib (2*7+1) = 610 by decide +kernel] at h
    rcases h with ⟨hx0, hxy, hym, heq⟩
    exact chk7 x y hx0 hxy hym heq
  · rw [show Nat.fib (2*8+1) = 1597 by decide +kernel] at h
    rcases h with ⟨hx0, hxy, hym, heq⟩
    exact chk8 x y hx0 hxy hym heq

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a305315.main := by
  intro h1 h2 k x y h
  by_cases hm : Nat.fib (2*k+1) ≤ 2000
  · exact finite k x y hm h
  · push_neg at hm
    by_cases he : Even (Nat.fib (2*k+1))
    · exact h2 k x y hm he h
    · exact h1 k x y hm (Nat.not_even_iff_odd.mp he) h

end OMA.R_oeis_a305315_R1
