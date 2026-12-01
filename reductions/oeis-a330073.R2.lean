import OMAStatements.S_oeis_a330073

/-!
Reduction oeis-a330073.R2 of A330073 (the map `f n = n/5` if `5 | n`, else `5*(n/5 + n + 1)`).

It strengthens reduction R1: R1 proved the descent `exists k, f^[k] y < y` for 36 of the 100
classes of non-multiples of 5 modulo 125 and left 64 such classes as hypotheses.  Here every
residue class modulo 625 whose divisibility pattern is forced is settled by an explicit chain of
at most seven steps, and the class of multiples of 5 is settled by one division.  Only the 256
classes of `y % 625` that are not settled remain, grouped into four hypotheses by `y % 5`.
Each remaining class is an infinite family, and it is not covered by any class of R1.
-/

namespace OMA.R_oeis_a330073_R2

open OMA.S_oeis_a330073

/-- Descent for the unsettled classes with `y % 5 = 1`. -/
def H1 : Prop := ∀ y : ℕ, 2 ≤ y → (
  y % 625 = 1 ∨
  y % 625 = 11 ∨
  y % 625 = 21 ∨
  y % 625 = 26 ∨
  y % 625 = 31 ∨
  y % 625 = 36 ∨
  y % 625 = 46 ∨
  y % 625 = 56 ∨
  y % 625 = 61 ∨
  y % 625 = 76 ∨
  y % 625 = 81 ∨
  y % 625 = 101 ∨
  y % 625 = 111 ∨
  y % 625 = 121 ∨
  y % 625 = 136 ∨
  y % 625 = 151 ∨
  y % 625 = 156 ∨
  y % 625 = 171 ∨
  y % 625 = 186 ∨
  y % 625 = 196 ∨
  y % 625 = 206 ∨
  y % 625 = 226 ∨
  y % 625 = 231 ∨
  y % 625 = 246 ∨
  y % 625 = 251 ∨
  y % 625 = 261 ∨
  y % 625 = 271 ∨
  y % 625 = 276 ∨
  y % 625 = 281 ∨
  y % 625 = 286 ∨
  y % 625 = 296 ∨
  y % 625 = 306 ∨
  y % 625 = 311 ∨
  y % 625 = 321 ∨
  y % 625 = 326 ∨
  y % 625 = 331 ∨
  y % 625 = 351 ∨
  y % 625 = 356 ∨
  y % 625 = 361 ∨
  y % 625 = 371 ∨
  y % 625 = 376 ∨
  y % 625 = 386 ∨
  y % 625 = 396 ∨
  y % 625 = 406 ∨
  y % 625 = 411 ∨
  y % 625 = 431 ∨
  y % 625 = 446 ∨
  y % 625 = 451 ∨
  y % 625 = 481 ∨
  y % 625 = 486 ∨
  y % 625 = 501 ∨
  y % 625 = 521 ∨
  y % 625 = 526 ∨
  y % 625 = 536 ∨
  y % 625 = 546 ∨
  y % 625 = 556 ∨
  y % 625 = 561 ∨
  y % 625 = 571 ∨
  y % 625 = 576 ∨
  y % 625 = 581 ∨
  y % 625 = 601 ∨
  y % 625 = 606 ∨
  y % 625 = 611 ∨
  y % 625 = 621 ) →
  ∃ k : ℕ, (f^[k]) y < y

/-- Descent for the unsettled classes with `y % 5 = 2`. -/
def H2 : Prop := ∀ y : ℕ, 2 ≤ y → (
  y % 625 = 7 ∨
  y % 625 = 17 ∨
  y % 625 = 32 ∨
  y % 625 = 47 ∨
  y % 625 = 52 ∨
  y % 625 = 67 ∨
  y % 625 = 82 ∨
  y % 625 = 92 ∨
  y % 625 = 102 ∨
  y % 625 = 122 ∨
  y % 625 = 127 ∨
  y % 625 = 142 ∨
  y % 625 = 147 ∨
  y % 625 = 157 ∨
  y % 625 = 167 ∨
  y % 625 = 172 ∨
  y % 625 = 177 ∨
  y % 625 = 182 ∨
  y % 625 = 192 ∨
  y % 625 = 202 ∨
  y % 625 = 207 ∨
  y % 625 = 217 ∨
  y % 625 = 222 ∨
  y % 625 = 227 ∨
  y % 625 = 247 ∨
  y % 625 = 252 ∨
  y % 625 = 257 ∨
  y % 625 = 267 ∨
  y % 625 = 272 ∨
  y % 625 = 282 ∨
  y % 625 = 292 ∨
  y % 625 = 302 ∨
  y % 625 = 307 ∨
  y % 625 = 327 ∨
  y % 625 = 342 ∨
  y % 625 = 347 ∨
  y % 625 = 377 ∨
  y % 625 = 382 ∨
  y % 625 = 397 ∨
  y % 625 = 417 ∨
  y % 625 = 422 ∨
  y % 625 = 432 ∨
  y % 625 = 442 ∨
  y % 625 = 452 ∨
  y % 625 = 457 ∨
  y % 625 = 467 ∨
  y % 625 = 472 ∨
  y % 625 = 477 ∨
  y % 625 = 497 ∨
  y % 625 = 502 ∨
  y % 625 = 507 ∨
  y % 625 = 517 ∨
  y % 625 = 522 ∨
  y % 625 = 532 ∨
  y % 625 = 542 ∨
  y % 625 = 547 ∨
  y % 625 = 552 ∨
  y % 625 = 557 ∨
  y % 625 = 567 ∨
  y % 625 = 577 ∨
  y % 625 = 582 ∨
  y % 625 = 597 ∨
  y % 625 = 602 ∨
  y % 625 = 622 ) →
  ∃ k : ℕ, (f^[k]) y < y

/-- Descent for the unsettled classes with `y % 5 = 3`. -/
def H3 : Prop := ∀ y : ℕ, 2 ≤ y → (
  y % 625 = 18 ∨
  y % 625 = 23 ∨
  y % 625 = 38 ∨
  y % 625 = 43 ∨
  y % 625 = 53 ∨
  y % 625 = 63 ∨
  y % 625 = 68 ∨
  y % 625 = 73 ∨
  y % 625 = 78 ∨
  y % 625 = 88 ∨
  y % 625 = 98 ∨
  y % 625 = 103 ∨
  y % 625 = 113 ∨
  y % 625 = 118 ∨
  y % 625 = 123 ∨
  y % 625 = 143 ∨
  y % 625 = 148 ∨
  y % 625 = 153 ∨
  y % 625 = 163 ∨
  y % 625 = 168 ∨
  y % 625 = 178 ∨
  y % 625 = 188 ∨
  y % 625 = 198 ∨
  y % 625 = 203 ∨
  y % 625 = 223 ∨
  y % 625 = 238 ∨
  y % 625 = 243 ∨
  y % 625 = 273 ∨
  y % 625 = 278 ∨
  y % 625 = 293 ∨
  y % 625 = 313 ∨
  y % 625 = 318 ∨
  y % 625 = 328 ∨
  y % 625 = 338 ∨
  y % 625 = 348 ∨
  y % 625 = 353 ∨
  y % 625 = 363 ∨
  y % 625 = 368 ∨
  y % 625 = 373 ∨
  y % 625 = 393 ∨
  y % 625 = 398 ∨
  y % 625 = 403 ∨
  y % 625 = 413 ∨
  y % 625 = 418 ∨
  y % 625 = 428 ∨
  y % 625 = 438 ∨
  y % 625 = 443 ∨
  y % 625 = 448 ∨
  y % 625 = 453 ∨
  y % 625 = 463 ∨
  y % 625 = 473 ∨
  y % 625 = 478 ∨
  y % 625 = 493 ∨
  y % 625 = 498 ∨
  y % 625 = 518 ∨
  y % 625 = 528 ∨
  y % 625 = 538 ∨
  y % 625 = 553 ∨
  y % 625 = 568 ∨
  y % 625 = 573 ∨
  y % 625 = 588 ∨
  y % 625 = 603 ∨
  y % 625 = 613 ∨
  y % 625 = 623 ) →
  ∃ k : ℕ, (f^[k]) y < y

/-- Descent for the unsettled classes with `y % 5 = 4`. -/
def H4 : Prop := ∀ y : ℕ, 2 ≤ y → (
  y % 625 = 9 ∨
  y % 625 = 14 ∨
  y % 625 = 19 ∨
  y % 625 = 39 ∨
  y % 625 = 44 ∨
  y % 625 = 49 ∨
  y % 625 = 59 ∨
  y % 625 = 64 ∨
  y % 625 = 74 ∨
  y % 625 = 84 ∨
  y % 625 = 94 ∨
  y % 625 = 99 ∨
  y % 625 = 119 ∨
  y % 625 = 134 ∨
  y % 625 = 139 ∨
  y % 625 = 169 ∨
  y % 625 = 174 ∨
  y % 625 = 189 ∨
  y % 625 = 209 ∨
  y % 625 = 214 ∨
  y % 625 = 224 ∨
  y % 625 = 234 ∨
  y % 625 = 244 ∨
  y % 625 = 249 ∨
  y % 625 = 259 ∨
  y % 625 = 264 ∨
  y % 625 = 269 ∨
  y % 625 = 289 ∨
  y % 625 = 294 ∨
  y % 625 = 299 ∨
  y % 625 = 309 ∨
  y % 625 = 314 ∨
  y % 625 = 324 ∨
  y % 625 = 334 ∨
  y % 625 = 339 ∨
  y % 625 = 344 ∨
  y % 625 = 349 ∨
  y % 625 = 359 ∨
  y % 625 = 369 ∨
  y % 625 = 374 ∨
  y % 625 = 389 ∨
  y % 625 = 394 ∨
  y % 625 = 414 ∨
  y % 625 = 424 ∨
  y % 625 = 434 ∨
  y % 625 = 449 ∨
  y % 625 = 464 ∨
  y % 625 = 469 ∨
  y % 625 = 484 ∨
  y % 625 = 499 ∨
  y % 625 = 509 ∨
  y % 625 = 519 ∨
  y % 625 = 539 ∨
  y % 625 = 544 ∨
  y % 625 = 559 ∨
  y % 625 = 564 ∨
  y % 625 = 574 ∨
  y % 625 = 584 ∨
  y % 625 = 589 ∨
  y % 625 = 594 ∨
  y % 625 = 599 ∨
  y % 625 = 609 ∨
  y % 625 = 619 ∨
  y % 625 = 624 ) →
  ∃ k : ℕ, (f^[k]) y < y

lemma s_val (y v : ℕ) (h : (y % 5 = 0 ∧ 5 * v = y) ∨ (y % 5 ≠ 0 ∧ v = 5 * (y / 5 + y + 1))) : f y = v := by
  unfold f
  split_ifs <;> omega

lemma f_pos (y : ℕ) (hy : 1 ≤ y) : 1 ≤ f y := by
  unfold f
  split_ifs <;> omega

lemma iter_pos (k y : ℕ) (hy : 1 ≤ y) : 1 ≤ (f^[k]) y := by
  induction k with
  | zero => exact hy
  | succ k ih => rw [Function.iterate_succ_apply']; exact f_pos _ ih

lemma desc_zero (y : ℕ) (h : y % 5 = 0) (hy : 1 ≤ y) : ∃ k : ℕ, (f^[k]) y < y :=
  ⟨1, by rw [show (f^[1]) y = f y from rfl, s_val y (y / 5) (by omega)]; omega⟩

lemma d125_3 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 3) < 125 * t + 3 := by
  refine ⟨5, ?_⟩
  rw [show (f^[5]) (125 * t + 3) = f (f (f (f (f (125 * t + 3))))) from rfl,
    s_val (125 * t + 3) (750 * t + 20) (by omega),
    s_val (750 * t + 20) (150 * t + 4) (by omega),
    s_val (150 * t + 4) (900 * t + 25) (by omega),
    s_val (900 * t + 25) (180 * t + 5) (by omega),
    s_val (180 * t + 5) (36 * t + 1) (by omega)]
  omega
lemma d125_4 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 4) < 125 * t + 4 := by
  refine ⟨3, ?_⟩
  rw [show (f^[3]) (125 * t + 4) = f (f (f (125 * t + 4))) from rfl,
    s_val (125 * t + 4) (750 * t + 25) (by omega),
    s_val (750 * t + 25) (150 * t + 5) (by omega),
    s_val (150 * t + 5) (30 * t + 1) (by omega)]
  omega
lemma d125_6 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 6) < 125 * t + 6 := by
  refine ⟨5, ?_⟩
  rw [show (f^[5]) (125 * t + 6) = f (f (f (f (f (125 * t + 6))))) from rfl,
    s_val (125 * t + 6) (750 * t + 40) (by omega),
    s_val (750 * t + 40) (150 * t + 8) (by omega),
    s_val (150 * t + 8) (900 * t + 50) (by omega),
    s_val (900 * t + 50) (180 * t + 10) (by omega),
    s_val (180 * t + 10) (36 * t + 2) (by omega)]
  omega
lemma d125_8 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 8) < 125 * t + 8 := by
  refine ⟨3, ?_⟩
  rw [show (f^[3]) (125 * t + 8) = f (f (f (125 * t + 8))) from rfl,
    s_val (125 * t + 8) (750 * t + 50) (by omega),
    s_val (750 * t + 50) (150 * t + 10) (by omega),
    s_val (150 * t + 10) (30 * t + 2) (by omega)]
  omega
lemma d125_12 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 12) < 125 * t + 12 := by
  refine ⟨3, ?_⟩
  rw [show (f^[3]) (125 * t + 12) = f (f (f (125 * t + 12))) from rfl,
    s_val (125 * t + 12) (750 * t + 75) (by omega),
    s_val (750 * t + 75) (150 * t + 15) (by omega),
    s_val (150 * t + 15) (30 * t + 3) (by omega)]
  omega
lemma d125_13 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 13) < 125 * t + 13 := by
  refine ⟨5, ?_⟩
  rw [show (f^[5]) (125 * t + 13) = f (f (f (f (f (125 * t + 13))))) from rfl,
    s_val (125 * t + 13) (750 * t + 80) (by omega),
    s_val (750 * t + 80) (150 * t + 16) (by omega),
    s_val (150 * t + 16) (900 * t + 100) (by omega),
    s_val (900 * t + 100) (180 * t + 20) (by omega),
    s_val (180 * t + 20) (36 * t + 4) (by omega)]
  omega
lemma d125_16 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 16) < 125 * t + 16 := by
  refine ⟨3, ?_⟩
  rw [show (f^[3]) (125 * t + 16) = f (f (f (125 * t + 16))) from rfl,
    s_val (125 * t + 16) (750 * t + 100) (by omega),
    s_val (750 * t + 100) (150 * t + 20) (by omega),
    s_val (150 * t + 20) (30 * t + 4) (by omega)]
  omega
lemma d125_24 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 24) < 125 * t + 24 := by
  refine ⟨5, ?_⟩
  rw [show (f^[5]) (125 * t + 24) = f (f (f (f (f (125 * t + 24))))) from rfl,
    s_val (125 * t + 24) (750 * t + 145) (by omega),
    s_val (750 * t + 145) (150 * t + 29) (by omega),
    s_val (150 * t + 29) (900 * t + 175) (by omega),
    s_val (900 * t + 175) (180 * t + 35) (by omega),
    s_val (180 * t + 35) (36 * t + 7) (by omega)]
  omega
lemma d125_27 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 27) < 125 * t + 27 := by
  refine ⟨5, ?_⟩
  rw [show (f^[5]) (125 * t + 27) = f (f (f (f (f (125 * t + 27))))) from rfl,
    s_val (125 * t + 27) (750 * t + 165) (by omega),
    s_val (750 * t + 165) (150 * t + 33) (by omega),
    s_val (150 * t + 33) (900 * t + 200) (by omega),
    s_val (900 * t + 200) (180 * t + 40) (by omega),
    s_val (180 * t + 40) (36 * t + 8) (by omega)]
  omega
lemma d125_29 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 29) < 125 * t + 29 := by
  refine ⟨3, ?_⟩
  rw [show (f^[3]) (125 * t + 29) = f (f (f (125 * t + 29))) from rfl,
    s_val (125 * t + 29) (750 * t + 175) (by omega),
    s_val (750 * t + 175) (150 * t + 35) (by omega),
    s_val (150 * t + 35) (30 * t + 7) (by omega)]
  omega
lemma d125_33 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 33) < 125 * t + 33 := by
  refine ⟨3, ?_⟩
  rw [show (f^[3]) (125 * t + 33) = f (f (f (125 * t + 33))) from rfl,
    s_val (125 * t + 33) (750 * t + 200) (by omega),
    s_val (750 * t + 200) (150 * t + 40) (by omega),
    s_val (150 * t + 40) (30 * t + 8) (by omega)]
  omega
lemma d125_34 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 34) < 125 * t + 34 := by
  refine ⟨5, ?_⟩
  rw [show (f^[5]) (125 * t + 34) = f (f (f (f (f (125 * t + 34))))) from rfl,
    s_val (125 * t + 34) (750 * t + 205) (by omega),
    s_val (750 * t + 205) (150 * t + 41) (by omega),
    s_val (150 * t + 41) (900 * t + 250) (by omega),
    s_val (900 * t + 250) (180 * t + 50) (by omega),
    s_val (180 * t + 50) (36 * t + 10) (by omega)]
  omega
lemma d125_37 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 37) < 125 * t + 37 := by
  refine ⟨3, ?_⟩
  rw [show (f^[3]) (125 * t + 37) = f (f (f (125 * t + 37))) from rfl,
    s_val (125 * t + 37) (750 * t + 225) (by omega),
    s_val (750 * t + 225) (150 * t + 45) (by omega),
    s_val (150 * t + 45) (30 * t + 9) (by omega)]
  omega
lemma d125_41 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 41) < 125 * t + 41 := by
  refine ⟨3, ?_⟩
  rw [show (f^[3]) (125 * t + 41) = f (f (f (125 * t + 41))) from rfl,
    s_val (125 * t + 41) (750 * t + 250) (by omega),
    s_val (750 * t + 250) (150 * t + 50) (by omega),
    s_val (150 * t + 50) (30 * t + 10) (by omega)]
  omega
lemma d125_48 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 48) < 125 * t + 48 := by
  refine ⟨5, ?_⟩
  rw [show (f^[5]) (125 * t + 48) = f (f (f (f (f (125 * t + 48))))) from rfl,
    s_val (125 * t + 48) (750 * t + 290) (by omega),
    s_val (750 * t + 290) (150 * t + 58) (by omega),
    s_val (150 * t + 58) (900 * t + 350) (by omega),
    s_val (900 * t + 350) (180 * t + 70) (by omega),
    s_val (180 * t + 70) (36 * t + 14) (by omega)]
  omega
lemma d125_51 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 51) < 125 * t + 51 := by
  refine ⟨5, ?_⟩
  rw [show (f^[5]) (125 * t + 51) = f (f (f (f (f (125 * t + 51))))) from rfl,
    s_val (125 * t + 51) (750 * t + 310) (by omega),
    s_val (750 * t + 310) (150 * t + 62) (by omega),
    s_val (150 * t + 62) (900 * t + 375) (by omega),
    s_val (900 * t + 375) (180 * t + 75) (by omega),
    s_val (180 * t + 75) (36 * t + 15) (by omega)]
  omega
lemma d125_54 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 54) < 125 * t + 54 := by
  refine ⟨3, ?_⟩
  rw [show (f^[3]) (125 * t + 54) = f (f (f (125 * t + 54))) from rfl,
    s_val (125 * t + 54) (750 * t + 325) (by omega),
    s_val (750 * t + 325) (150 * t + 65) (by omega),
    s_val (150 * t + 65) (30 * t + 13) (by omega)]
  omega
lemma d125_58 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 58) < 125 * t + 58 := by
  refine ⟨3, ?_⟩
  rw [show (f^[3]) (125 * t + 58) = f (f (f (125 * t + 58))) from rfl,
    s_val (125 * t + 58) (750 * t + 350) (by omega),
    s_val (750 * t + 350) (150 * t + 70) (by omega),
    s_val (150 * t + 70) (30 * t + 14) (by omega)]
  omega
lemma d125_62 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 62) < 125 * t + 62 := by
  refine ⟨3, ?_⟩
  rw [show (f^[3]) (125 * t + 62) = f (f (f (125 * t + 62))) from rfl,
    s_val (125 * t + 62) (750 * t + 375) (by omega),
    s_val (750 * t + 375) (150 * t + 75) (by omega),
    s_val (150 * t + 75) (30 * t + 15) (by omega)]
  omega
lemma d125_66 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 66) < 125 * t + 66 := by
  refine ⟨3, ?_⟩
  rw [show (f^[3]) (125 * t + 66) = f (f (f (125 * t + 66))) from rfl,
    s_val (125 * t + 66) (750 * t + 400) (by omega),
    s_val (750 * t + 400) (150 * t + 80) (by omega),
    s_val (150 * t + 80) (30 * t + 16) (by omega)]
  omega
lemma d125_69 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 69) < 125 * t + 69 := by
  refine ⟨5, ?_⟩
  rw [show (f^[5]) (125 * t + 69) = f (f (f (f (f (125 * t + 69))))) from rfl,
    s_val (125 * t + 69) (750 * t + 415) (by omega),
    s_val (750 * t + 415) (150 * t + 83) (by omega),
    s_val (150 * t + 83) (900 * t + 500) (by omega),
    s_val (900 * t + 500) (180 * t + 100) (by omega),
    s_val (180 * t + 100) (36 * t + 20) (by omega)]
  omega
lemma d125_72 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 72) < 125 * t + 72 := by
  refine ⟨5, ?_⟩
  rw [show (f^[5]) (125 * t + 72) = f (f (f (f (f (125 * t + 72))))) from rfl,
    s_val (125 * t + 72) (750 * t + 435) (by omega),
    s_val (750 * t + 435) (150 * t + 87) (by omega),
    s_val (150 * t + 87) (900 * t + 525) (by omega),
    s_val (900 * t + 525) (180 * t + 105) (by omega),
    s_val (180 * t + 105) (36 * t + 21) (by omega)]
  omega
lemma d125_79 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 79) < 125 * t + 79 := by
  refine ⟨3, ?_⟩
  rw [show (f^[3]) (125 * t + 79) = f (f (f (125 * t + 79))) from rfl,
    s_val (125 * t + 79) (750 * t + 475) (by omega),
    s_val (750 * t + 475) (150 * t + 95) (by omega),
    s_val (150 * t + 95) (30 * t + 19) (by omega)]
  omega
lemma d125_83 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 83) < 125 * t + 83 := by
  refine ⟨3, ?_⟩
  rw [show (f^[3]) (125 * t + 83) = f (f (f (125 * t + 83))) from rfl,
    s_val (125 * t + 83) (750 * t + 500) (by omega),
    s_val (750 * t + 500) (150 * t + 100) (by omega),
    s_val (150 * t + 100) (30 * t + 20) (by omega)]
  omega
lemma d125_86 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 86) < 125 * t + 86 := by
  refine ⟨5, ?_⟩
  rw [show (f^[5]) (125 * t + 86) = f (f (f (f (f (125 * t + 86))))) from rfl,
    s_val (125 * t + 86) (750 * t + 520) (by omega),
    s_val (750 * t + 520) (150 * t + 104) (by omega),
    s_val (150 * t + 104) (900 * t + 625) (by omega),
    s_val (900 * t + 625) (180 * t + 125) (by omega),
    s_val (180 * t + 125) (36 * t + 25) (by omega)]
  omega
lemma d125_87 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 87) < 125 * t + 87 := by
  refine ⟨3, ?_⟩
  rw [show (f^[3]) (125 * t + 87) = f (f (f (125 * t + 87))) from rfl,
    s_val (125 * t + 87) (750 * t + 525) (by omega),
    s_val (750 * t + 525) (150 * t + 105) (by omega),
    s_val (150 * t + 105) (30 * t + 21) (by omega)]
  omega
lemma d125_91 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 91) < 125 * t + 91 := by
  refine ⟨3, ?_⟩
  rw [show (f^[3]) (125 * t + 91) = f (f (f (125 * t + 91))) from rfl,
    s_val (125 * t + 91) (750 * t + 550) (by omega),
    s_val (750 * t + 550) (150 * t + 110) (by omega),
    s_val (150 * t + 110) (30 * t + 22) (by omega)]
  omega
lemma d125_93 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 93) < 125 * t + 93 := by
  refine ⟨5, ?_⟩
  rw [show (f^[5]) (125 * t + 93) = f (f (f (f (f (125 * t + 93))))) from rfl,
    s_val (125 * t + 93) (750 * t + 560) (by omega),
    s_val (750 * t + 560) (150 * t + 112) (by omega),
    s_val (150 * t + 112) (900 * t + 675) (by omega),
    s_val (900 * t + 675) (180 * t + 135) (by omega),
    s_val (180 * t + 135) (36 * t + 27) (by omega)]
  omega
lemma d125_96 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 96) < 125 * t + 96 := by
  refine ⟨5, ?_⟩
  rw [show (f^[5]) (125 * t + 96) = f (f (f (f (f (125 * t + 96))))) from rfl,
    s_val (125 * t + 96) (750 * t + 580) (by omega),
    s_val (750 * t + 580) (150 * t + 116) (by omega),
    s_val (150 * t + 116) (900 * t + 700) (by omega),
    s_val (900 * t + 700) (180 * t + 140) (by omega),
    s_val (180 * t + 140) (36 * t + 28) (by omega)]
  omega
lemma d125_104 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 104) < 125 * t + 104 := by
  refine ⟨3, ?_⟩
  rw [show (f^[3]) (125 * t + 104) = f (f (f (125 * t + 104))) from rfl,
    s_val (125 * t + 104) (750 * t + 625) (by omega),
    s_val (750 * t + 625) (150 * t + 125) (by omega),
    s_val (150 * t + 125) (30 * t + 25) (by omega)]
  omega
lemma d125_107 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 107) < 125 * t + 107 := by
  refine ⟨5, ?_⟩
  rw [show (f^[5]) (125 * t + 107) = f (f (f (f (f (125 * t + 107))))) from rfl,
    s_val (125 * t + 107) (750 * t + 645) (by omega),
    s_val (750 * t + 645) (150 * t + 129) (by omega),
    s_val (150 * t + 129) (900 * t + 775) (by omega),
    s_val (900 * t + 775) (180 * t + 155) (by omega),
    s_val (180 * t + 155) (36 * t + 31) (by omega)]
  omega
lemma d125_108 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 108) < 125 * t + 108 := by
  refine ⟨3, ?_⟩
  rw [show (f^[3]) (125 * t + 108) = f (f (f (125 * t + 108))) from rfl,
    s_val (125 * t + 108) (750 * t + 650) (by omega),
    s_val (750 * t + 650) (150 * t + 130) (by omega),
    s_val (150 * t + 130) (30 * t + 26) (by omega)]
  omega
lemma d125_112 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 112) < 125 * t + 112 := by
  refine ⟨3, ?_⟩
  rw [show (f^[3]) (125 * t + 112) = f (f (f (125 * t + 112))) from rfl,
    s_val (125 * t + 112) (750 * t + 675) (by omega),
    s_val (750 * t + 675) (150 * t + 135) (by omega),
    s_val (150 * t + 135) (30 * t + 27) (by omega)]
  omega
lemma d125_114 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 114) < 125 * t + 114 := by
  refine ⟨5, ?_⟩
  rw [show (f^[5]) (125 * t + 114) = f (f (f (f (f (125 * t + 114))))) from rfl,
    s_val (125 * t + 114) (750 * t + 685) (by omega),
    s_val (750 * t + 685) (150 * t + 137) (by omega),
    s_val (150 * t + 137) (900 * t + 825) (by omega),
    s_val (900 * t + 825) (180 * t + 165) (by omega),
    s_val (180 * t + 165) (36 * t + 33) (by omega)]
  omega
lemma d125_116 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 116) < 125 * t + 116 := by
  refine ⟨3, ?_⟩
  rw [show (f^[3]) (125 * t + 116) = f (f (f (125 * t + 116))) from rfl,
    s_val (125 * t + 116) (750 * t + 700) (by omega),
    s_val (750 * t + 700) (150 * t + 140) (by omega),
    s_val (150 * t + 140) (30 * t + 28) (by omega)]
  omega
lemma d125_117 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * t + 117) < 125 * t + 117 := by
  refine ⟨5, ?_⟩
  rw [show (f^[5]) (125 * t + 117) = f (f (f (f (f (125 * t + 117))))) from rfl,
    s_val (125 * t + 117) (750 * t + 705) (by omega),
    s_val (750 * t + 705) (150 * t + 141) (by omega),
    s_val (150 * t + 141) (900 * t + 850) (by omega),
    s_val (900 * t + 850) (180 * t + 170) (by omega),
    s_val (180 * t + 170) (36 * t + 34) (by omega)]
  omega
lemma d625_0_2 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 0) + 2) < 125 * (5 * t + 0) + 2 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 0) + 2) = f (f (f (f (f (f (f (125 * (5 * t + 0) + 2))))))) from rfl,
    s_val (125 * (5 * t + 0) + 2) (3750 * t + 15) (by omega),
    s_val (3750 * t + 15) (750 * t + 3) (by omega),
    s_val (750 * t + 3) (4500 * t + 20) (by omega),
    s_val (4500 * t + 20) (900 * t + 4) (by omega),
    s_val (900 * t + 4) (5400 * t + 25) (by omega),
    s_val (5400 * t + 25) (1080 * t + 5) (by omega),
    s_val (1080 * t + 5) (216 * t + 1) (by omega)]
  omega
lemma d625_0_22 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 0) + 22) < 125 * (5 * t + 0) + 22 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 0) + 22) = f (f (f (f (f (f (f (125 * (5 * t + 0) + 22))))))) from rfl,
    s_val (125 * (5 * t + 0) + 22) (3750 * t + 135) (by omega),
    s_val (3750 * t + 135) (750 * t + 27) (by omega),
    s_val (750 * t + 27) (4500 * t + 165) (by omega),
    s_val (4500 * t + 165) (900 * t + 33) (by omega),
    s_val (900 * t + 33) (5400 * t + 200) (by omega),
    s_val (5400 * t + 200) (1080 * t + 40) (by omega),
    s_val (1080 * t + 40) (216 * t + 8) (by omega)]
  omega
lemma d625_0_28 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 0) + 28) < 125 * (5 * t + 0) + 28 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 0) + 28) = f (f (f (f (f (f (f (125 * (5 * t + 0) + 28))))))) from rfl,
    s_val (125 * (5 * t + 0) + 28) (3750 * t + 170) (by omega),
    s_val (3750 * t + 170) (750 * t + 34) (by omega),
    s_val (750 * t + 34) (4500 * t + 205) (by omega),
    s_val (4500 * t + 205) (900 * t + 41) (by omega),
    s_val (900 * t + 41) (5400 * t + 250) (by omega),
    s_val (5400 * t + 250) (1080 * t + 50) (by omega),
    s_val (1080 * t + 50) (216 * t + 10) (by omega)]
  omega
lemma d625_0_42 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 0) + 42) < 125 * (5 * t + 0) + 42 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 0) + 42) = f (f (f (f (f (f (f (125 * (5 * t + 0) + 42))))))) from rfl,
    s_val (125 * (5 * t + 0) + 42) (3750 * t + 255) (by omega),
    s_val (3750 * t + 255) (750 * t + 51) (by omega),
    s_val (750 * t + 51) (4500 * t + 310) (by omega),
    s_val (4500 * t + 310) (900 * t + 62) (by omega),
    s_val (900 * t + 62) (5400 * t + 375) (by omega),
    s_val (5400 * t + 375) (1080 * t + 75) (by omega),
    s_val (1080 * t + 75) (216 * t + 15) (by omega)]
  omega
lemma d625_0_57 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 0) + 57) < 125 * (5 * t + 0) + 57 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 0) + 57) = f (f (f (f (f (f (f (125 * (5 * t + 0) + 57))))))) from rfl,
    s_val (125 * (5 * t + 0) + 57) (3750 * t + 345) (by omega),
    s_val (3750 * t + 345) (750 * t + 69) (by omega),
    s_val (750 * t + 69) (4500 * t + 415) (by omega),
    s_val (4500 * t + 415) (900 * t + 83) (by omega),
    s_val (900 * t + 83) (5400 * t + 500) (by omega),
    s_val (5400 * t + 500) (1080 * t + 100) (by omega),
    s_val (1080 * t + 100) (216 * t + 20) (by omega)]
  omega
lemma d625_0_71 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 0) + 71) < 125 * (5 * t + 0) + 71 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 0) + 71) = f (f (f (f (f (f (f (125 * (5 * t + 0) + 71))))))) from rfl,
    s_val (125 * (5 * t + 0) + 71) (3750 * t + 430) (by omega),
    s_val (3750 * t + 430) (750 * t + 86) (by omega),
    s_val (750 * t + 86) (4500 * t + 520) (by omega),
    s_val (4500 * t + 520) (900 * t + 104) (by omega),
    s_val (900 * t + 104) (5400 * t + 625) (by omega),
    s_val (5400 * t + 625) (1080 * t + 125) (by omega),
    s_val (1080 * t + 125) (216 * t + 25) (by omega)]
  omega
lemma d625_0_77 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 0) + 77) < 125 * (5 * t + 0) + 77 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 0) + 77) = f (f (f (f (f (f (f (125 * (5 * t + 0) + 77))))))) from rfl,
    s_val (125 * (5 * t + 0) + 77) (3750 * t + 465) (by omega),
    s_val (3750 * t + 465) (750 * t + 93) (by omega),
    s_val (750 * t + 93) (4500 * t + 560) (by omega),
    s_val (4500 * t + 560) (900 * t + 112) (by omega),
    s_val (900 * t + 112) (5400 * t + 675) (by omega),
    s_val (5400 * t + 675) (1080 * t + 135) (by omega),
    s_val (1080 * t + 135) (216 * t + 27) (by omega)]
  omega
lemma d625_0_89 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 0) + 89) < 125 * (5 * t + 0) + 89 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 0) + 89) = f (f (f (f (f (f (f (125 * (5 * t + 0) + 89))))))) from rfl,
    s_val (125 * (5 * t + 0) + 89) (3750 * t + 535) (by omega),
    s_val (3750 * t + 535) (750 * t + 107) (by omega),
    s_val (750 * t + 107) (4500 * t + 645) (by omega),
    s_val (4500 * t + 645) (900 * t + 129) (by omega),
    s_val (900 * t + 129) (5400 * t + 775) (by omega),
    s_val (5400 * t + 775) (1080 * t + 155) (by omega),
    s_val (1080 * t + 155) (216 * t + 31) (by omega)]
  omega
lemma d625_0_97 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 0) + 97) < 125 * (5 * t + 0) + 97 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 0) + 97) = f (f (f (f (f (f (f (125 * (5 * t + 0) + 97))))))) from rfl,
    s_val (125 * (5 * t + 0) + 97) (3750 * t + 585) (by omega),
    s_val (3750 * t + 585) (750 * t + 117) (by omega),
    s_val (750 * t + 117) (4500 * t + 705) (by omega),
    s_val (4500 * t + 705) (900 * t + 141) (by omega),
    s_val (900 * t + 141) (5400 * t + 850) (by omega),
    s_val (5400 * t + 850) (1080 * t + 170) (by omega),
    s_val (1080 * t + 170) (216 * t + 34) (by omega)]
  omega
lemma d625_0_106 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 0) + 106) < 125 * (5 * t + 0) + 106 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 0) + 106) = f (f (f (f (f (f (f (125 * (5 * t + 0) + 106))))))) from rfl,
    s_val (125 * (5 * t + 0) + 106) (3750 * t + 640) (by omega),
    s_val (3750 * t + 640) (750 * t + 128) (by omega),
    s_val (750 * t + 128) (4500 * t + 770) (by omega),
    s_val (4500 * t + 770) (900 * t + 154) (by omega),
    s_val (900 * t + 154) (5400 * t + 925) (by omega),
    s_val (5400 * t + 925) (1080 * t + 185) (by omega),
    s_val (1080 * t + 185) (216 * t + 37) (by omega)]
  omega
lemma d625_0_109 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 0) + 109) < 125 * (5 * t + 0) + 109 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 0) + 109) = f (f (f (f (f (f (f (125 * (5 * t + 0) + 109))))))) from rfl,
    s_val (125 * (5 * t + 0) + 109) (3750 * t + 655) (by omega),
    s_val (3750 * t + 655) (750 * t + 131) (by omega),
    s_val (750 * t + 131) (4500 * t + 790) (by omega),
    s_val (4500 * t + 790) (900 * t + 158) (by omega),
    s_val (900 * t + 158) (5400 * t + 950) (by omega),
    s_val (5400 * t + 950) (1080 * t + 190) (by omega),
    s_val (1080 * t + 190) (216 * t + 38) (by omega)]
  omega
lemma d625_0_124 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 0) + 124) < 125 * (5 * t + 0) + 124 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 0) + 124) = f (f (f (f (f (f (f (125 * (5 * t + 0) + 124))))))) from rfl,
    s_val (125 * (5 * t + 0) + 124) (3750 * t + 745) (by omega),
    s_val (3750 * t + 745) (750 * t + 149) (by omega),
    s_val (750 * t + 149) (4500 * t + 895) (by omega),
    s_val (4500 * t + 895) (900 * t + 179) (by omega),
    s_val (900 * t + 179) (5400 * t + 1075) (by omega),
    s_val (5400 * t + 1075) (1080 * t + 215) (by omega),
    s_val (1080 * t + 215) (216 * t + 43) (by omega)]
  omega
lemma d625_1_1 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 1) + 1) < 125 * (5 * t + 1) + 1 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 1) + 1) = f (f (f (f (f (f (f (125 * (5 * t + 1) + 1))))))) from rfl,
    s_val (125 * (5 * t + 1) + 1) (3750 * t + 760) (by omega),
    s_val (3750 * t + 760) (750 * t + 152) (by omega),
    s_val (750 * t + 152) (4500 * t + 915) (by omega),
    s_val (4500 * t + 915) (900 * t + 183) (by omega),
    s_val (900 * t + 183) (5400 * t + 1100) (by omega),
    s_val (5400 * t + 1100) (1080 * t + 220) (by omega),
    s_val (1080 * t + 220) (216 * t + 44) (by omega)]
  omega
lemma d625_1_7 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 1) + 7) < 125 * (5 * t + 1) + 7 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 1) + 7) = f (f (f (f (f (f (f (125 * (5 * t + 1) + 7))))))) from rfl,
    s_val (125 * (5 * t + 1) + 7) (3750 * t + 795) (by omega),
    s_val (3750 * t + 795) (750 * t + 159) (by omega),
    s_val (750 * t + 159) (4500 * t + 955) (by omega),
    s_val (4500 * t + 955) (900 * t + 191) (by omega),
    s_val (900 * t + 191) (5400 * t + 1150) (by omega),
    s_val (5400 * t + 1150) (1080 * t + 230) (by omega),
    s_val (1080 * t + 230) (216 * t + 46) (by omega)]
  omega
lemma d625_1_19 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 1) + 19) < 125 * (5 * t + 1) + 19 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 1) + 19) = f (f (f (f (f (f (f (125 * (5 * t + 1) + 19))))))) from rfl,
    s_val (125 * (5 * t + 1) + 19) (3750 * t + 865) (by omega),
    s_val (3750 * t + 865) (750 * t + 173) (by omega),
    s_val (750 * t + 173) (4500 * t + 1040) (by omega),
    s_val (4500 * t + 1040) (900 * t + 208) (by omega),
    s_val (900 * t + 208) (5400 * t + 1250) (by omega),
    s_val (5400 * t + 1250) (1080 * t + 250) (by omega),
    s_val (1080 * t + 250) (216 * t + 50) (by omega)]
  omega
lemma d625_1_21 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 1) + 21) < 125 * (5 * t + 1) + 21 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 1) + 21) = f (f (f (f (f (f (f (125 * (5 * t + 1) + 21))))))) from rfl,
    s_val (125 * (5 * t + 1) + 21) (3750 * t + 880) (by omega),
    s_val (3750 * t + 880) (750 * t + 176) (by omega),
    s_val (750 * t + 176) (4500 * t + 1060) (by omega),
    s_val (4500 * t + 1060) (900 * t + 212) (by omega),
    s_val (900 * t + 212) (5400 * t + 1275) (by omega),
    s_val (5400 * t + 1275) (1080 * t + 255) (by omega),
    s_val (1080 * t + 255) (216 * t + 51) (by omega)]
  omega
lemma d625_1_36 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 1) + 36) < 125 * (5 * t + 1) + 36 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 1) + 36) = f (f (f (f (f (f (f (125 * (5 * t + 1) + 36))))))) from rfl,
    s_val (125 * (5 * t + 1) + 36) (3750 * t + 970) (by omega),
    s_val (3750 * t + 970) (750 * t + 194) (by omega),
    s_val (750 * t + 194) (4500 * t + 1165) (by omega),
    s_val (4500 * t + 1165) (900 * t + 233) (by omega),
    s_val (900 * t + 233) (5400 * t + 1400) (by omega),
    s_val (5400 * t + 1400) (1080 * t + 280) (by omega),
    s_val (1080 * t + 280) (216 * t + 56) (by omega)]
  omega
lemma d625_1_39 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 1) + 39) < 125 * (5 * t + 1) + 39 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 1) + 39) = f (f (f (f (f (f (f (125 * (5 * t + 1) + 39))))))) from rfl,
    s_val (125 * (5 * t + 1) + 39) (3750 * t + 985) (by omega),
    s_val (3750 * t + 985) (750 * t + 197) (by omega),
    s_val (750 * t + 197) (4500 * t + 1185) (by omega),
    s_val (4500 * t + 1185) (900 * t + 237) (by omega),
    s_val (900 * t + 237) (5400 * t + 1425) (by omega),
    s_val (5400 * t + 1425) (1080 * t + 285) (by omega),
    s_val (1080 * t + 285) (216 * t + 57) (by omega)]
  omega
lemma d625_1_56 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 1) + 56) < 125 * (5 * t + 1) + 56 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 1) + 56) = f (f (f (f (f (f (f (125 * (5 * t + 1) + 56))))))) from rfl,
    s_val (125 * (5 * t + 1) + 56) (3750 * t + 1090) (by omega),
    s_val (3750 * t + 1090) (750 * t + 218) (by omega),
    s_val (750 * t + 218) (4500 * t + 1310) (by omega),
    s_val (4500 * t + 1310) (900 * t + 262) (by omega),
    s_val (900 * t + 262) (5400 * t + 1575) (by omega),
    s_val (5400 * t + 1575) (1080 * t + 315) (by omega),
    s_val (1080 * t + 315) (216 * t + 63) (by omega)]
  omega
lemma d625_1_59 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 1) + 59) < 125 * (5 * t + 1) + 59 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 1) + 59) = f (f (f (f (f (f (f (125 * (5 * t + 1) + 59))))))) from rfl,
    s_val (125 * (5 * t + 1) + 59) (3750 * t + 1105) (by omega),
    s_val (3750 * t + 1105) (750 * t + 221) (by omega),
    s_val (750 * t + 221) (4500 * t + 1330) (by omega),
    s_val (4500 * t + 1330) (900 * t + 266) (by omega),
    s_val (900 * t + 266) (5400 * t + 1600) (by omega),
    s_val (5400 * t + 1600) (1080 * t + 320) (by omega),
    s_val (1080 * t + 320) (216 * t + 64) (by omega)]
  omega
lemma d625_1_68 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 1) + 68) < 125 * (5 * t + 1) + 68 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 1) + 68) = f (f (f (f (f (f (f (125 * (5 * t + 1) + 68))))))) from rfl,
    s_val (125 * (5 * t + 1) + 68) (3750 * t + 1160) (by omega),
    s_val (3750 * t + 1160) (750 * t + 232) (by omega),
    s_val (750 * t + 232) (4500 * t + 1395) (by omega),
    s_val (4500 * t + 1395) (900 * t + 279) (by omega),
    s_val (900 * t + 279) (5400 * t + 1675) (by omega),
    s_val (5400 * t + 1675) (1080 * t + 335) (by omega),
    s_val (1080 * t + 335) (216 * t + 67) (by omega)]
  omega
lemma d625_1_74 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 1) + 74) < 125 * (5 * t + 1) + 74 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 1) + 74) = f (f (f (f (f (f (f (125 * (5 * t + 1) + 74))))))) from rfl,
    s_val (125 * (5 * t + 1) + 74) (3750 * t + 1195) (by omega),
    s_val (3750 * t + 1195) (750 * t + 239) (by omega),
    s_val (750 * t + 239) (4500 * t + 1435) (by omega),
    s_val (4500 * t + 1435) (900 * t + 287) (by omega),
    s_val (900 * t + 287) (5400 * t + 1725) (by omega),
    s_val (5400 * t + 1725) (1080 * t + 345) (by omega),
    s_val (1080 * t + 345) (216 * t + 69) (by omega)]
  omega
lemma d625_1_76 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 1) + 76) < 125 * (5 * t + 1) + 76 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 1) + 76) = f (f (f (f (f (f (f (125 * (5 * t + 1) + 76))))))) from rfl,
    s_val (125 * (5 * t + 1) + 76) (3750 * t + 1210) (by omega),
    s_val (3750 * t + 1210) (750 * t + 242) (by omega),
    s_val (750 * t + 242) (4500 * t + 1455) (by omega),
    s_val (4500 * t + 1455) (900 * t + 291) (by omega),
    s_val (900 * t + 291) (5400 * t + 1750) (by omega),
    s_val (5400 * t + 1750) (1080 * t + 350) (by omega),
    s_val (1080 * t + 350) (216 * t + 70) (by omega)]
  omega
lemma d625_1_88 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 1) + 88) < 125 * (5 * t + 1) + 88 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 1) + 88) = f (f (f (f (f (f (f (125 * (5 * t + 1) + 88))))))) from rfl,
    s_val (125 * (5 * t + 1) + 88) (3750 * t + 1280) (by omega),
    s_val (3750 * t + 1280) (750 * t + 256) (by omega),
    s_val (750 * t + 256) (4500 * t + 1540) (by omega),
    s_val (4500 * t + 1540) (900 * t + 308) (by omega),
    s_val (900 * t + 308) (5400 * t + 1850) (by omega),
    s_val (5400 * t + 1850) (1080 * t + 370) (by omega),
    s_val (1080 * t + 370) (216 * t + 74) (by omega)]
  omega
lemma d625_1_94 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 1) + 94) < 125 * (5 * t + 1) + 94 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 1) + 94) = f (f (f (f (f (f (f (125 * (5 * t + 1) + 94))))))) from rfl,
    s_val (125 * (5 * t + 1) + 94) (3750 * t + 1315) (by omega),
    s_val (3750 * t + 1315) (750 * t + 263) (by omega),
    s_val (750 * t + 263) (4500 * t + 1580) (by omega),
    s_val (4500 * t + 1580) (900 * t + 316) (by omega),
    s_val (900 * t + 316) (5400 * t + 1900) (by omega),
    s_val (5400 * t + 1900) (1080 * t + 380) (by omega),
    s_val (1080 * t + 380) (216 * t + 76) (by omega)]
  omega
lemma d625_1_103 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 1) + 103) < 125 * (5 * t + 1) + 103 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 1) + 103) = f (f (f (f (f (f (f (125 * (5 * t + 1) + 103))))))) from rfl,
    s_val (125 * (5 * t + 1) + 103) (3750 * t + 1370) (by omega),
    s_val (3750 * t + 1370) (750 * t + 274) (by omega),
    s_val (750 * t + 274) (4500 * t + 1645) (by omega),
    s_val (4500 * t + 1645) (900 * t + 329) (by omega),
    s_val (900 * t + 329) (5400 * t + 1975) (by omega),
    s_val (5400 * t + 1975) (1080 * t + 395) (by omega),
    s_val (1080 * t + 395) (216 * t + 79) (by omega)]
  omega
lemma d625_1_111 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 1) + 111) < 125 * (5 * t + 1) + 111 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 1) + 111) = f (f (f (f (f (f (f (125 * (5 * t + 1) + 111))))))) from rfl,
    s_val (125 * (5 * t + 1) + 111) (3750 * t + 1420) (by omega),
    s_val (3750 * t + 1420) (750 * t + 284) (by omega),
    s_val (750 * t + 284) (4500 * t + 1705) (by omega),
    s_val (4500 * t + 1705) (900 * t + 341) (by omega),
    s_val (900 * t + 341) (5400 * t + 2050) (by omega),
    s_val (5400 * t + 2050) (1080 * t + 410) (by omega),
    s_val (1080 * t + 410) (216 * t + 82) (by omega)]
  omega
lemma d625_1_123 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 1) + 123) < 125 * (5 * t + 1) + 123 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 1) + 123) = f (f (f (f (f (f (f (125 * (5 * t + 1) + 123))))))) from rfl,
    s_val (125 * (5 * t + 1) + 123) (3750 * t + 1490) (by omega),
    s_val (3750 * t + 1490) (750 * t + 298) (by omega),
    s_val (750 * t + 298) (4500 * t + 1790) (by omega),
    s_val (4500 * t + 1790) (900 * t + 358) (by omega),
    s_val (900 * t + 358) (5400 * t + 2150) (by omega),
    s_val (5400 * t + 2150) (1080 * t + 430) (by omega),
    s_val (1080 * t + 430) (216 * t + 86) (by omega)]
  omega
lemma d625_2_18 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 2) + 18) < 125 * (5 * t + 2) + 18 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 2) + 18) = f (f (f (f (f (f (f (125 * (5 * t + 2) + 18))))))) from rfl,
    s_val (125 * (5 * t + 2) + 18) (3750 * t + 1610) (by omega),
    s_val (3750 * t + 1610) (750 * t + 322) (by omega),
    s_val (750 * t + 322) (4500 * t + 1935) (by omega),
    s_val (4500 * t + 1935) (900 * t + 387) (by omega),
    s_val (900 * t + 387) (5400 * t + 2325) (by omega),
    s_val (5400 * t + 2325) (1080 * t + 465) (by omega),
    s_val (1080 * t + 465) (216 * t + 93) (by omega)]
  omega
lemma d625_2_38 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 2) + 38) < 125 * (5 * t + 2) + 38 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 2) + 38) = f (f (f (f (f (f (f (125 * (5 * t + 2) + 38))))))) from rfl,
    s_val (125 * (5 * t + 2) + 38) (3750 * t + 1730) (by omega),
    s_val (3750 * t + 1730) (750 * t + 346) (by omega),
    s_val (750 * t + 346) (4500 * t + 2080) (by omega),
    s_val (4500 * t + 2080) (900 * t + 416) (by omega),
    s_val (900 * t + 416) (5400 * t + 2500) (by omega),
    s_val (5400 * t + 2500) (1080 * t + 500) (by omega),
    s_val (1080 * t + 500) (216 * t + 100) (by omega)]
  omega
lemma d625_2_47 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 2) + 47) < 125 * (5 * t + 2) + 47 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 2) + 47) = f (f (f (f (f (f (f (125 * (5 * t + 2) + 47))))))) from rfl,
    s_val (125 * (5 * t + 2) + 47) (3750 * t + 1785) (by omega),
    s_val (3750 * t + 1785) (750 * t + 357) (by omega),
    s_val (750 * t + 357) (4500 * t + 2145) (by omega),
    s_val (4500 * t + 2145) (900 * t + 429) (by omega),
    s_val (900 * t + 429) (5400 * t + 2575) (by omega),
    s_val (5400 * t + 2575) (1080 * t + 515) (by omega),
    s_val (1080 * t + 515) (216 * t + 103) (by omega)]
  omega
lemma d625_2_53 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 2) + 53) < 125 * (5 * t + 2) + 53 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 2) + 53) = f (f (f (f (f (f (f (125 * (5 * t + 2) + 53))))))) from rfl,
    s_val (125 * (5 * t + 2) + 53) (3750 * t + 1820) (by omega),
    s_val (3750 * t + 1820) (750 * t + 364) (by omega),
    s_val (750 * t + 364) (4500 * t + 2185) (by omega),
    s_val (4500 * t + 2185) (900 * t + 437) (by omega),
    s_val (900 * t + 437) (5400 * t + 2625) (by omega),
    s_val (5400 * t + 2625) (1080 * t + 525) (by omega),
    s_val (1080 * t + 525) (216 * t + 105) (by omega)]
  omega
lemma d625_2_67 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 2) + 67) < 125 * (5 * t + 2) + 67 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 2) + 67) = f (f (f (f (f (f (f (125 * (5 * t + 2) + 67))))))) from rfl,
    s_val (125 * (5 * t + 2) + 67) (3750 * t + 1905) (by omega),
    s_val (3750 * t + 1905) (750 * t + 381) (by omega),
    s_val (750 * t + 381) (4500 * t + 2290) (by omega),
    s_val (4500 * t + 2290) (900 * t + 458) (by omega),
    s_val (900 * t + 458) (5400 * t + 2750) (by omega),
    s_val (5400 * t + 2750) (1080 * t + 550) (by omega),
    s_val (1080 * t + 550) (216 * t + 110) (by omega)]
  omega
lemma d625_2_73 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 2) + 73) < 125 * (5 * t + 2) + 73 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 2) + 73) = f (f (f (f (f (f (f (125 * (5 * t + 2) + 73))))))) from rfl,
    s_val (125 * (5 * t + 2) + 73) (3750 * t + 1940) (by omega),
    s_val (3750 * t + 1940) (750 * t + 388) (by omega),
    s_val (750 * t + 388) (4500 * t + 2330) (by omega),
    s_val (4500 * t + 2330) (900 * t + 466) (by omega),
    s_val (900 * t + 466) (5400 * t + 2800) (by omega),
    s_val (5400 * t + 2800) (1080 * t + 560) (by omega),
    s_val (1080 * t + 560) (216 * t + 112) (by omega)]
  omega
lemma d625_2_82 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 2) + 82) < 125 * (5 * t + 2) + 82 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 2) + 82) = f (f (f (f (f (f (f (125 * (5 * t + 2) + 82))))))) from rfl,
    s_val (125 * (5 * t + 2) + 82) (3750 * t + 1995) (by omega),
    s_val (3750 * t + 1995) (750 * t + 399) (by omega),
    s_val (750 * t + 399) (4500 * t + 2395) (by omega),
    s_val (4500 * t + 2395) (900 * t + 479) (by omega),
    s_val (900 * t + 479) (5400 * t + 2875) (by omega),
    s_val (5400 * t + 2875) (1080 * t + 575) (by omega),
    s_val (1080 * t + 575) (216 * t + 115) (by omega)]
  omega
lemma d625_2_102 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 2) + 102) < 125 * (5 * t + 2) + 102 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 2) + 102) = f (f (f (f (f (f (f (125 * (5 * t + 2) + 102))))))) from rfl,
    s_val (125 * (5 * t + 2) + 102) (3750 * t + 2115) (by omega),
    s_val (3750 * t + 2115) (750 * t + 423) (by omega),
    s_val (750 * t + 423) (4500 * t + 2540) (by omega),
    s_val (4500 * t + 2540) (900 * t + 508) (by omega),
    s_val (900 * t + 508) (5400 * t + 3050) (by omega),
    s_val (5400 * t + 3050) (1080 * t + 610) (by omega),
    s_val (1080 * t + 610) (216 * t + 122) (by omega)]
  omega
lemma d625_2_122 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 2) + 122) < 125 * (5 * t + 2) + 122 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 2) + 122) = f (f (f (f (f (f (f (125 * (5 * t + 2) + 122))))))) from rfl,
    s_val (125 * (5 * t + 2) + 122) (3750 * t + 2235) (by omega),
    s_val (3750 * t + 2235) (750 * t + 447) (by omega),
    s_val (750 * t + 447) (4500 * t + 2685) (by omega),
    s_val (4500 * t + 2685) (900 * t + 537) (by omega),
    s_val (900 * t + 537) (5400 * t + 3225) (by omega),
    s_val (5400 * t + 3225) (1080 * t + 645) (by omega),
    s_val (1080 * t + 645) (216 * t + 129) (by omega)]
  omega
lemma d625_3_9 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 3) + 9) < 125 * (5 * t + 3) + 9 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 3) + 9) = f (f (f (f (f (f (f (125 * (5 * t + 3) + 9))))))) from rfl,
    s_val (125 * (5 * t + 3) + 9) (3750 * t + 2305) (by omega),
    s_val (3750 * t + 2305) (750 * t + 461) (by omega),
    s_val (750 * t + 461) (4500 * t + 2770) (by omega),
    s_val (4500 * t + 2770) (900 * t + 554) (by omega),
    s_val (900 * t + 554) (5400 * t + 3325) (by omega),
    s_val (5400 * t + 3325) (1080 * t + 665) (by omega),
    s_val (1080 * t + 665) (216 * t + 133) (by omega)]
  omega
lemma d625_3_17 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 3) + 17) < 125 * (5 * t + 3) + 17 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 3) + 17) = f (f (f (f (f (f (f (125 * (5 * t + 3) + 17))))))) from rfl,
    s_val (125 * (5 * t + 3) + 17) (3750 * t + 2355) (by omega),
    s_val (3750 * t + 2355) (750 * t + 471) (by omega),
    s_val (750 * t + 471) (4500 * t + 2830) (by omega),
    s_val (4500 * t + 2830) (900 * t + 566) (by omega),
    s_val (900 * t + 566) (5400 * t + 3400) (by omega),
    s_val (5400 * t + 3400) (1080 * t + 680) (by omega),
    s_val (1080 * t + 680) (216 * t + 136) (by omega)]
  omega
lemma d625_3_26 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 3) + 26) < 125 * (5 * t + 3) + 26 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 3) + 26) = f (f (f (f (f (f (f (125 * (5 * t + 3) + 26))))))) from rfl,
    s_val (125 * (5 * t + 3) + 26) (3750 * t + 2410) (by omega),
    s_val (3750 * t + 2410) (750 * t + 482) (by omega),
    s_val (750 * t + 482) (4500 * t + 2895) (by omega),
    s_val (4500 * t + 2895) (900 * t + 579) (by omega),
    s_val (900 * t + 579) (5400 * t + 3475) (by omega),
    s_val (5400 * t + 3475) (1080 * t + 695) (by omega),
    s_val (1080 * t + 695) (216 * t + 139) (by omega)]
  omega
lemma d625_3_32 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 3) + 32) < 125 * (5 * t + 3) + 32 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 3) + 32) = f (f (f (f (f (f (f (125 * (5 * t + 3) + 32))))))) from rfl,
    s_val (125 * (5 * t + 3) + 32) (3750 * t + 2445) (by omega),
    s_val (3750 * t + 2445) (750 * t + 489) (by omega),
    s_val (750 * t + 489) (4500 * t + 2935) (by omega),
    s_val (4500 * t + 2935) (900 * t + 587) (by omega),
    s_val (900 * t + 587) (5400 * t + 3525) (by omega),
    s_val (5400 * t + 3525) (1080 * t + 705) (by omega),
    s_val (1080 * t + 705) (216 * t + 141) (by omega)]
  omega
lemma d625_3_44 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 3) + 44) < 125 * (5 * t + 3) + 44 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 3) + 44) = f (f (f (f (f (f (f (125 * (5 * t + 3) + 44))))))) from rfl,
    s_val (125 * (5 * t + 3) + 44) (3750 * t + 2515) (by omega),
    s_val (3750 * t + 2515) (750 * t + 503) (by omega),
    s_val (750 * t + 503) (4500 * t + 3020) (by omega),
    s_val (4500 * t + 3020) (900 * t + 604) (by omega),
    s_val (900 * t + 604) (5400 * t + 3625) (by omega),
    s_val (5400 * t + 3625) (1080 * t + 725) (by omega),
    s_val (1080 * t + 725) (216 * t + 145) (by omega)]
  omega
lemma d625_3_46 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 3) + 46) < 125 * (5 * t + 3) + 46 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 3) + 46) = f (f (f (f (f (f (f (125 * (5 * t + 3) + 46))))))) from rfl,
    s_val (125 * (5 * t + 3) + 46) (3750 * t + 2530) (by omega),
    s_val (3750 * t + 2530) (750 * t + 506) (by omega),
    s_val (750 * t + 506) (4500 * t + 3040) (by omega),
    s_val (4500 * t + 3040) (900 * t + 608) (by omega),
    s_val (900 * t + 608) (5400 * t + 3650) (by omega),
    s_val (5400 * t + 3650) (1080 * t + 730) (by omega),
    s_val (1080 * t + 730) (216 * t + 146) (by omega)]
  omega
lemma d625_3_52 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 3) + 52) < 125 * (5 * t + 3) + 52 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 3) + 52) = f (f (f (f (f (f (f (125 * (5 * t + 3) + 52))))))) from rfl,
    s_val (125 * (5 * t + 3) + 52) (3750 * t + 2565) (by omega),
    s_val (3750 * t + 2565) (750 * t + 513) (by omega),
    s_val (750 * t + 513) (4500 * t + 3080) (by omega),
    s_val (4500 * t + 3080) (900 * t + 616) (by omega),
    s_val (900 * t + 616) (5400 * t + 3700) (by omega),
    s_val (5400 * t + 3700) (1080 * t + 740) (by omega),
    s_val (1080 * t + 740) (216 * t + 148) (by omega)]
  omega
lemma d625_3_61 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 3) + 61) < 125 * (5 * t + 3) + 61 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 3) + 61) = f (f (f (f (f (f (f (125 * (5 * t + 3) + 61))))))) from rfl,
    s_val (125 * (5 * t + 3) + 61) (3750 * t + 2620) (by omega),
    s_val (3750 * t + 2620) (750 * t + 524) (by omega),
    s_val (750 * t + 524) (4500 * t + 3145) (by omega),
    s_val (4500 * t + 3145) (900 * t + 629) (by omega),
    s_val (900 * t + 629) (5400 * t + 3775) (by omega),
    s_val (5400 * t + 3775) (1080 * t + 755) (by omega),
    s_val (1080 * t + 755) (216 * t + 151) (by omega)]
  omega
lemma d625_3_64 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 3) + 64) < 125 * (5 * t + 3) + 64 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 3) + 64) = f (f (f (f (f (f (f (125 * (5 * t + 3) + 64))))))) from rfl,
    s_val (125 * (5 * t + 3) + 64) (3750 * t + 2635) (by omega),
    s_val (3750 * t + 2635) (750 * t + 527) (by omega),
    s_val (750 * t + 527) (4500 * t + 3165) (by omega),
    s_val (4500 * t + 3165) (900 * t + 633) (by omega),
    s_val (900 * t + 633) (5400 * t + 3800) (by omega),
    s_val (5400 * t + 3800) (1080 * t + 760) (by omega),
    s_val (1080 * t + 760) (216 * t + 152) (by omega)]
  omega
lemma d625_3_81 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 3) + 81) < 125 * (5 * t + 3) + 81 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 3) + 81) = f (f (f (f (f (f (f (125 * (5 * t + 3) + 81))))))) from rfl,
    s_val (125 * (5 * t + 3) + 81) (3750 * t + 2740) (by omega),
    s_val (3750 * t + 2740) (750 * t + 548) (by omega),
    s_val (750 * t + 548) (4500 * t + 3290) (by omega),
    s_val (4500 * t + 3290) (900 * t + 658) (by omega),
    s_val (900 * t + 658) (5400 * t + 3950) (by omega),
    s_val (5400 * t + 3950) (1080 * t + 790) (by omega),
    s_val (1080 * t + 790) (216 * t + 158) (by omega)]
  omega
lemma d625_3_84 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 3) + 84) < 125 * (5 * t + 3) + 84 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 3) + 84) = f (f (f (f (f (f (f (125 * (5 * t + 3) + 84))))))) from rfl,
    s_val (125 * (5 * t + 3) + 84) (3750 * t + 2755) (by omega),
    s_val (3750 * t + 2755) (750 * t + 551) (by omega),
    s_val (750 * t + 551) (4500 * t + 3310) (by omega),
    s_val (4500 * t + 3310) (900 * t + 662) (by omega),
    s_val (900 * t + 662) (5400 * t + 3975) (by omega),
    s_val (5400 * t + 3975) (1080 * t + 795) (by omega),
    s_val (1080 * t + 795) (216 * t + 159) (by omega)]
  omega
lemma d625_3_99 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 3) + 99) < 125 * (5 * t + 3) + 99 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 3) + 99) = f (f (f (f (f (f (f (125 * (5 * t + 3) + 99))))))) from rfl,
    s_val (125 * (5 * t + 3) + 99) (3750 * t + 2845) (by omega),
    s_val (3750 * t + 2845) (750 * t + 569) (by omega),
    s_val (750 * t + 569) (4500 * t + 3415) (by omega),
    s_val (4500 * t + 3415) (900 * t + 683) (by omega),
    s_val (900 * t + 683) (5400 * t + 4100) (by omega),
    s_val (5400 * t + 4100) (1080 * t + 820) (by omega),
    s_val (1080 * t + 820) (216 * t + 164) (by omega)]
  omega
lemma d625_3_101 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 3) + 101) < 125 * (5 * t + 3) + 101 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 3) + 101) = f (f (f (f (f (f (f (125 * (5 * t + 3) + 101))))))) from rfl,
    s_val (125 * (5 * t + 3) + 101) (3750 * t + 2860) (by omega),
    s_val (3750 * t + 2860) (750 * t + 572) (by omega),
    s_val (750 * t + 572) (4500 * t + 3435) (by omega),
    s_val (4500 * t + 3435) (900 * t + 687) (by omega),
    s_val (900 * t + 687) (5400 * t + 4125) (by omega),
    s_val (5400 * t + 4125) (1080 * t + 825) (by omega),
    s_val (1080 * t + 825) (216 * t + 165) (by omega)]
  omega
lemma d625_3_113 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 3) + 113) < 125 * (5 * t + 3) + 113 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 3) + 113) = f (f (f (f (f (f (f (125 * (5 * t + 3) + 113))))))) from rfl,
    s_val (125 * (5 * t + 3) + 113) (3750 * t + 2930) (by omega),
    s_val (3750 * t + 2930) (750 * t + 586) (by omega),
    s_val (750 * t + 586) (4500 * t + 3520) (by omega),
    s_val (4500 * t + 3520) (900 * t + 704) (by omega),
    s_val (900 * t + 704) (5400 * t + 4225) (by omega),
    s_val (5400 * t + 4225) (1080 * t + 845) (by omega),
    s_val (1080 * t + 845) (216 * t + 169) (by omega)]
  omega
lemma d625_3_119 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 3) + 119) < 125 * (5 * t + 3) + 119 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 3) + 119) = f (f (f (f (f (f (f (125 * (5 * t + 3) + 119))))))) from rfl,
    s_val (125 * (5 * t + 3) + 119) (3750 * t + 2965) (by omega),
    s_val (3750 * t + 2965) (750 * t + 593) (by omega),
    s_val (750 * t + 593) (4500 * t + 3560) (by omega),
    s_val (4500 * t + 3560) (900 * t + 712) (by omega),
    s_val (900 * t + 712) (5400 * t + 4275) (by omega),
    s_val (5400 * t + 4275) (1080 * t + 855) (by omega),
    s_val (1080 * t + 855) (216 * t + 171) (by omega)]
  omega
lemma d625_3_121 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 3) + 121) < 125 * (5 * t + 3) + 121 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 3) + 121) = f (f (f (f (f (f (f (125 * (5 * t + 3) + 121))))))) from rfl,
    s_val (125 * (5 * t + 3) + 121) (3750 * t + 2980) (by omega),
    s_val (3750 * t + 2980) (750 * t + 596) (by omega),
    s_val (750 * t + 596) (4500 * t + 3580) (by omega),
    s_val (4500 * t + 3580) (900 * t + 716) (by omega),
    s_val (900 * t + 716) (5400 * t + 4300) (by omega),
    s_val (5400 * t + 4300) (1080 * t + 860) (by omega),
    s_val (1080 * t + 860) (216 * t + 172) (by omega)]
  omega
lemma d625_4_11 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 4) + 11) < 125 * (5 * t + 4) + 11 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 4) + 11) = f (f (f (f (f (f (f (125 * (5 * t + 4) + 11))))))) from rfl,
    s_val (125 * (5 * t + 4) + 11) (3750 * t + 3070) (by omega),
    s_val (3750 * t + 3070) (750 * t + 614) (by omega),
    s_val (750 * t + 614) (4500 * t + 3685) (by omega),
    s_val (4500 * t + 3685) (900 * t + 737) (by omega),
    s_val (900 * t + 737) (5400 * t + 4425) (by omega),
    s_val (5400 * t + 4425) (1080 * t + 885) (by omega),
    s_val (1080 * t + 885) (216 * t + 177) (by omega)]
  omega
lemma d625_4_14 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 4) + 14) < 125 * (5 * t + 4) + 14 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 4) + 14) = f (f (f (f (f (f (f (125 * (5 * t + 4) + 14))))))) from rfl,
    s_val (125 * (5 * t + 4) + 14) (3750 * t + 3085) (by omega),
    s_val (3750 * t + 3085) (750 * t + 617) (by omega),
    s_val (750 * t + 617) (4500 * t + 3705) (by omega),
    s_val (4500 * t + 3705) (900 * t + 741) (by omega),
    s_val (900 * t + 741) (5400 * t + 4450) (by omega),
    s_val (5400 * t + 4450) (1080 * t + 890) (by omega),
    s_val (1080 * t + 890) (216 * t + 178) (by omega)]
  omega
lemma d625_4_23 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 4) + 23) < 125 * (5 * t + 4) + 23 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 4) + 23) = f (f (f (f (f (f (f (125 * (5 * t + 4) + 23))))))) from rfl,
    s_val (125 * (5 * t + 4) + 23) (3750 * t + 3140) (by omega),
    s_val (3750 * t + 3140) (750 * t + 628) (by omega),
    s_val (750 * t + 628) (4500 * t + 3770) (by omega),
    s_val (4500 * t + 3770) (900 * t + 754) (by omega),
    s_val (900 * t + 754) (5400 * t + 4525) (by omega),
    s_val (5400 * t + 4525) (1080 * t + 905) (by omega),
    s_val (1080 * t + 905) (216 * t + 181) (by omega)]
  omega
lemma d625_4_31 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 4) + 31) < 125 * (5 * t + 4) + 31 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 4) + 31) = f (f (f (f (f (f (f (125 * (5 * t + 4) + 31))))))) from rfl,
    s_val (125 * (5 * t + 4) + 31) (3750 * t + 3190) (by omega),
    s_val (3750 * t + 3190) (750 * t + 638) (by omega),
    s_val (750 * t + 638) (4500 * t + 3830) (by omega),
    s_val (4500 * t + 3830) (900 * t + 766) (by omega),
    s_val (900 * t + 766) (5400 * t + 4600) (by omega),
    s_val (5400 * t + 4600) (1080 * t + 920) (by omega),
    s_val (1080 * t + 920) (216 * t + 184) (by omega)]
  omega
lemma d625_4_43 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 4) + 43) < 125 * (5 * t + 4) + 43 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 4) + 43) = f (f (f (f (f (f (f (125 * (5 * t + 4) + 43))))))) from rfl,
    s_val (125 * (5 * t + 4) + 43) (3750 * t + 3260) (by omega),
    s_val (3750 * t + 3260) (750 * t + 652) (by omega),
    s_val (750 * t + 652) (4500 * t + 3915) (by omega),
    s_val (4500 * t + 3915) (900 * t + 783) (by omega),
    s_val (900 * t + 783) (5400 * t + 4700) (by omega),
    s_val (5400 * t + 4700) (1080 * t + 940) (by omega),
    s_val (1080 * t + 940) (216 * t + 188) (by omega)]
  omega
lemma d625_4_49 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 4) + 49) < 125 * (5 * t + 4) + 49 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 4) + 49) = f (f (f (f (f (f (f (125 * (5 * t + 4) + 49))))))) from rfl,
    s_val (125 * (5 * t + 4) + 49) (3750 * t + 3295) (by omega),
    s_val (3750 * t + 3295) (750 * t + 659) (by omega),
    s_val (750 * t + 659) (4500 * t + 3955) (by omega),
    s_val (4500 * t + 3955) (900 * t + 791) (by omega),
    s_val (900 * t + 791) (5400 * t + 4750) (by omega),
    s_val (5400 * t + 4750) (1080 * t + 950) (by omega),
    s_val (1080 * t + 950) (216 * t + 190) (by omega)]
  omega
lemma d625_4_63 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 4) + 63) < 125 * (5 * t + 4) + 63 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 4) + 63) = f (f (f (f (f (f (f (125 * (5 * t + 4) + 63))))))) from rfl,
    s_val (125 * (5 * t + 4) + 63) (3750 * t + 3380) (by omega),
    s_val (3750 * t + 3380) (750 * t + 676) (by omega),
    s_val (750 * t + 676) (4500 * t + 4060) (by omega),
    s_val (4500 * t + 4060) (900 * t + 812) (by omega),
    s_val (900 * t + 812) (5400 * t + 4875) (by omega),
    s_val (5400 * t + 4875) (1080 * t + 975) (by omega),
    s_val (1080 * t + 975) (216 * t + 195) (by omega)]
  omega
lemma d625_4_78 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 4) + 78) < 125 * (5 * t + 4) + 78 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 4) + 78) = f (f (f (f (f (f (f (125 * (5 * t + 4) + 78))))))) from rfl,
    s_val (125 * (5 * t + 4) + 78) (3750 * t + 3470) (by omega),
    s_val (3750 * t + 3470) (750 * t + 694) (by omega),
    s_val (750 * t + 694) (4500 * t + 4165) (by omega),
    s_val (4500 * t + 4165) (900 * t + 833) (by omega),
    s_val (900 * t + 833) (5400 * t + 5000) (by omega),
    s_val (5400 * t + 5000) (1080 * t + 1000) (by omega),
    s_val (1080 * t + 1000) (216 * t + 200) (by omega)]
  omega
lemma d625_4_92 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 4) + 92) < 125 * (5 * t + 4) + 92 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 4) + 92) = f (f (f (f (f (f (f (125 * (5 * t + 4) + 92))))))) from rfl,
    s_val (125 * (5 * t + 4) + 92) (3750 * t + 3555) (by omega),
    s_val (3750 * t + 3555) (750 * t + 711) (by omega),
    s_val (750 * t + 711) (4500 * t + 4270) (by omega),
    s_val (4500 * t + 4270) (900 * t + 854) (by omega),
    s_val (900 * t + 854) (5400 * t + 5125) (by omega),
    s_val (5400 * t + 5125) (1080 * t + 1025) (by omega),
    s_val (1080 * t + 1025) (216 * t + 205) (by omega)]
  omega
lemma d625_4_98 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 4) + 98) < 125 * (5 * t + 4) + 98 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 4) + 98) = f (f (f (f (f (f (f (125 * (5 * t + 4) + 98))))))) from rfl,
    s_val (125 * (5 * t + 4) + 98) (3750 * t + 3590) (by omega),
    s_val (3750 * t + 3590) (750 * t + 718) (by omega),
    s_val (750 * t + 718) (4500 * t + 4310) (by omega),
    s_val (4500 * t + 4310) (900 * t + 862) (by omega),
    s_val (900 * t + 862) (5400 * t + 5175) (by omega),
    s_val (5400 * t + 5175) (1080 * t + 1035) (by omega),
    s_val (1080 * t + 1035) (216 * t + 207) (by omega)]
  omega
lemma d625_4_118 (t : ℕ) : ∃ k : ℕ, (f^[k]) (125 * (5 * t + 4) + 118) < 125 * (5 * t + 4) + 118 := by
  refine ⟨7, ?_⟩
  rw [show (f^[7]) (125 * (5 * t + 4) + 118) = f (f (f (f (f (f (f (125 * (5 * t + 4) + 118))))))) from rfl,
    s_val (125 * (5 * t + 4) + 118) (3750 * t + 3710) (by omega),
    s_val (3750 * t + 3710) (750 * t + 742) (by omega),
    s_val (750 * t + 742) (4500 * t + 4455) (by omega),
    s_val (4500 * t + 4455) (900 * t + 891) (by omega),
    s_val (900 * t + 891) (5400 * t + 5350) (by omega),
    s_val (5400 * t + 5350) (1080 * t + 1070) (by omega),
    s_val (1080 * t + 1070) (216 * t + 214) (by omega)]
  omega
set_option maxHeartbeats 1000000 in
lemma descent (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (y : ℕ) (hy : 2 ≤ y) :
    ∃ k : ℕ, (f^[k]) y < y := by
  by_cases h0 : y % 5 = 0
  · exact desc_zero y h0 (by omega)
  obtain ⟨t, r, hr, rfl⟩ : ∃ t r, r < 125 ∧ y = 125 * t + r :=
    ⟨y / 125, y % 125, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod y 125).symm⟩
  interval_cases r
  · omega
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact h1 _ hy (Or.inl (by omega))
    · exact d625_1_1 s
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))))))
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))))))))))))))))
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact d625_0_2 s
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))))))))))))))))
  · exact d125_3 t
  · exact d125_4 t
  · omega
  · exact d125_6 t
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact h2 _ hy (Or.inl (by omega))
    · exact d625_1_7 s
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))))
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))))))))))))))))
  · exact d125_8 t
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact h4 _ hy (Or.inl (by omega))
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))
    · exact d625_3_9 s
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))))))))))))))))
  · omega
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact h1 _ hy (Or.inr (Or.inl (by omega)))
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))))))))
    · exact d625_4_11 s
  · exact d125_12 t
  · exact d125_13 t
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact h4 _ hy (Or.inr (Or.inl (by omega)))
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))))))
    · exact d625_4_14 s
  · omega
  · exact d125_16 t
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact h2 _ hy (Or.inr (Or.inl (by omega)))
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))
    · exact d625_3_17 s
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))))))))))))))))))
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact h3 _ hy (Or.inl (by omega))
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))
    · exact d625_2_18 s
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))))))
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact h4 _ hy (Or.inr (Or.inr (Or.inl (by omega))))
    · exact d625_1_19 s
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))))))))
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))))))))))))))))))
  · omega
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact h1 _ hy (Or.inr (Or.inr (Or.inl (by omega))))
    · exact d625_1_21 s
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))))))))
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))))))))))))))))))
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact d625_0_22 s
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))))
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact h3 _ hy (Or.inr (Or.inl (by omega)))
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))))))
    · exact d625_4_23 s
  · exact d125_24 t
  · omega
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))
    · exact d625_3_26 s
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · exact d125_27 t
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact d625_0_28 s
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))))))))
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · exact d125_29 t
  · omega
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))))))))))
    · exact d625_4_31 s
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact h2 _ hy (Or.inr (Or.inr (Or.inl (by omega))))
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))
    · exact d625_3_32 s
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · exact d125_33 t
  · exact d125_34 t
  · omega
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
    · exact d625_1_36 s
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))))))))))
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · exact d125_37 t
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact h3 _ hy (Or.inr (Or.inr (Or.inl (by omega))))
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))
    · exact d625_2_38 s
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))))))))
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
    · exact d625_1_39 s
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))))))))
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · omega
  · exact d125_41 t
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact d625_0_42 s
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))))))
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))))))))))
    · exact d625_4_43 s
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))
    · exact d625_3_44 s
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · omega
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))
    · exact d625_3_46 s
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))
    · exact d625_2_47 s
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))))))
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · exact d125_48 t
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))))))))))
    · exact d625_4_49 s
  · omega
  · exact d125_51 t
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))
    · exact d625_3_52 s
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))
    · exact d625_2_53 s
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))))))))))
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · exact d125_54 t
  · omega
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
    · exact d625_1_56 s
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))))))))))))
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact d625_0_57 s
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))))))))
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · exact d125_58 t
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
    · exact d625_1_59 s
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))))))))))
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · omega
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))
    · exact d625_3_61 s
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · exact d125_62 t
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))))))))))))
    · exact d625_4_63 s
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))
    · exact d625_3_64 s
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · omega
  · exact d125_66 t
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))
    · exact d625_2_67 s
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))))))))
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
    · exact d625_1_68 s
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))))))))))))
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · exact d125_69 t
  · omega
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact d625_0_71 s
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))))))))))))
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · exact d125_72 t
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))
    · exact d625_2_73 s
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))))))))))))))
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))
    · exact d625_1_74 s
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))))))))))))
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · omega
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))
    · exact d625_1_76 s
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))))))))))))))
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact d625_0_77 s
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))))))))))
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))))))))))))))
    · exact d625_4_78 s
  · exact d125_79 t
  · omega
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))
    · exact d625_3_81 s
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))
    · exact d625_2_82 s
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))))))))))
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · exact d125_83 t
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))
    · exact d625_3_84 s
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · omega
  · exact d125_86 t
  · exact d125_87 t
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))
    · exact d625_1_88 s
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))))))))))))))))
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact d625_0_89 s
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))))))))))))
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · omega
  · exact d125_91 t
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))))))))))))
    · exact d625_4_92 s
  · exact d125_93 t
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))
    · exact d625_1_94 s
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))))))))))))))
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · omega
  · exact d125_96 t
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact d625_0_97 s
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))))))))))))
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))))))))))))))))
    · exact d625_4_98 s
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))
    · exact d625_3_99 s
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · omega
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))
    · exact d625_3_101 s
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))
    · exact d625_2_102 s
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))))))))))))))
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))
    · exact d625_1_103 s
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))))))))))))))))))
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · exact d125_104 t
  · omega
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact d625_0_106 s
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))))
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))))))))))))))
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · exact d125_107 t
  · exact d125_108 t
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact d625_0_109 s
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))))
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))))))))))))))
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · omega
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))
    · exact d625_1_111 s
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))))
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))))))))))))))))
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · exact d125_112 t
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))
    · exact d625_3_113 s
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · exact d125_114 t
  · omega
  · exact d125_116 t
  · exact d125_117 t
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))))
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))))))))))))))))))
    · exact d625_4_118 s
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))))
    · exact d625_3_119 s
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · omega
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))))))
    · exact d625_3_121 s
    · exact h1 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))
    · exact d625_2_122 s
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))))))))))))))
    · exact h2 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))
    · exact d625_1_123 s
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))))
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))))))))))))))))))))
    · exact h3 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · obtain ⟨s, a, ha, rfl⟩ : ∃ s a, a < 5 ∧ t = 5 * s + a :=
      ⟨t / 5, t % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 5).symm⟩
    interval_cases a
    · exact d625_0_124 s
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))))))
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))))))))))))))))
    · exact h4 _ hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a330073.main := by
  intro h1 h2 h3 h4
  have key : ∀ y : ℕ, 1 ≤ y → ∃ j, (f^[j]) y = 1 := by
    intro y
    induction y using Nat.strong_induction_on with
    | _ y ih =>
      intro hy
      rcases Nat.lt_or_ge y 2 with hl | hl
      · exact ⟨0, by simp only [Function.iterate_zero, id]; omega⟩
      · obtain ⟨k, hk⟩ := descent h1 h2 h3 h4 y hl
        obtain ⟨j, hj⟩ := ih _ hk (iter_pos k y hy)
        exact ⟨j + k, by rw [Function.iterate_add_apply, hj]⟩
  exact key

end OMA.R_oeis_a330073_R2