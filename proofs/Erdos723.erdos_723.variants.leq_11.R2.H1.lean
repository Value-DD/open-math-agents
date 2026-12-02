import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R2

-- Step Erdos723.erdos_723.variants.leq_11.R2.H1: hypothesis H1 of reduction Erdos723.erdos_723.variants.leq_11.R2

/-! RESEARCH ATTEMPT (local). Case check over 2..11: every n is a prime power (2,3,5,7,11 prime; 4=2^2, 8=2^3, 9=3^2) except 6 and 10. -/

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R2.H1 := by
  intro n h1 h2
  interval_cases n
  · exact Or.inl Nat.prime_two.isPrimePow
  · exact Or.inl Nat.prime_three.isPrimePow
  · exact Or.inl ((isPrimePow_nat_iff _).2 ⟨2, 2, Nat.prime_two, by norm_num, by norm_num⟩)
  · exact Or.inl Nat.prime_five.isPrimePow
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl (by norm_num : Nat.Prime 7).isPrimePow
  · exact Or.inl ((isPrimePow_nat_iff _).2 ⟨2, 3, Nat.prime_two, by norm_num, by norm_num⟩)
  · exact Or.inl ((isPrimePow_nat_iff _).2 ⟨3, 2, Nat.prime_three, by norm_num, by norm_num⟩)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl (by norm_num : Nat.Prime 11).isPrimePow
