import OMAReductions.R_oeis_a223088_R1

-- Step oeis-a223088.R1.H1: hypothesis H1 of reduction oeis-a223088.R1

/-! RESEARCH ATTEMPT (local). Finite check: the first 300 iterates of the map starting from a(1) are computed in the kernel (decide +kernel over List.range 301) and none returns to a(1). -/

theorem OMA.solution : OMA.R_oeis_a223088_R1.H1 := by
  have key : ∀ n ∈ List.range 301, 2 ≤ n →
      OMA.S_oeis_a223088.a n ≠ OMA.S_oeis_a223088.a 1 := by
    decide +kernel
  intro n h1 h2
  exact key n (List.mem_range.mpr (by omega)) h2
