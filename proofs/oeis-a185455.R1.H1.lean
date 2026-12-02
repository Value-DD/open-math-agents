import OMAReductions.R_oeis_a185455_R1

-- Step oeis-a185455.R1.H1: hypothesis H1 of reduction oeis-a185455.R1

/-! RESEARCH ATTEMPT (local). One explicit witness covers the whole range: the 160th iterate of the 5x+1 map starting at 7 is 1329318938708 > 10^12, computed in the kernel (decide +kernel), so for every M <= 10^12 step 160 exceeds M. -/

theorem OMA.solution : OMA.R_oeis_a185455_R1.H1 := by
  intro M hM
  refine ⟨160, lt_of_le_of_lt hM ?_⟩
  decide +kernel
