import OMAStatements.S_oeis_a000364

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a000364.main) := by
  open OMA.S_oeis_a000364 in
  intro h
  obtain ⟨p, hp, hd, hmod⟩ := h 27 (by norm_num)
  have ht : Nat.totient 27 = 18 := by decide
  rw [ht] at hd
  have hp18 : p ≤ 18 := Nat.le_of_dvd (by norm_num) hd
  have h1 := hmod 1 le_rfl
  have h2 := hmod 2 (by norm_num)
  interval_cases p <;> first
    | (exfalso; revert hd; decide)
    | (norm_num [Int.ModEq] at h1; done)
    | (norm_num [Int.ModEq] at h2; done)
