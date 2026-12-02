import OMAReductions.R_FibonacciPrimes_fib_primes_infinite_variant_R1_H1_R1

-- Step FibonacciPrimes.fib_primes_infinite.variant.R1.H1.R1.H1: hypothesis H1 of reduction FibonacciPrimes.fib_primes_infinite.variant.R1.H1.R1

/-! see research11 note -/

theorem OMA.solution : OMA.R_FibonacciPrimes_fib_primes_infinite_variant_R1_H1_R1.H1 := by
  intro h
  apply Set.infinite_of_not_bddAbove
  rintro ⟨M, hM⟩
  obtain ⟨p, hNp, h5, _, hfp⟩ := h M
  have hmem : p.fib ∈ {n : ℕ | (∃ m : ℕ, m.fib = n) ∧ n.Prime} := ⟨⟨p, rfl⟩, hfp⟩
  have h1 : p.fib ≤ M := hM hmem
  have h2 : p ≤ p.fib := Nat.le_fib_self h5
  omega
