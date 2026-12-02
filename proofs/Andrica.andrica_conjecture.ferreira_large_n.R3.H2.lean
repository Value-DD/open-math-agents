import OMAReductions.R_Andrica_andrica_conjecture_ferreira_large_n_R3

-- Step Andrica.andrica_conjecture.ferreira_large_n.R3.H2: hypothesis H2 of reduction Andrica.andrica_conjecture.ferreira_large_n.R3

/-! RESEARCH ATTEMPT (local). The merged reduction already proves this hypothesis as packing_windows (a prime-free interval of length at least 2m starting in [m^2,(m+1)^2) contains m empty length-m windows); this step cites it. Re-checked locally by compiling the reduction body. -/

theorem OMA.solution : OMA.R_Andrica_andrica_conjecture_ferreira_large_n_R3.H2 := OMA.R_Andrica_andrica_conjecture_ferreira_large_n_R3.packing_windows
