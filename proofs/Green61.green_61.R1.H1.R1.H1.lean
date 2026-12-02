import OMAReductions.R_Green61_green_61_R1_H1_R1

-- Step Green61.green_61.R1.H1.R1.H1: hypothesis H1 of reduction Green61.green_61.R1.H1.R1

/-! see research11 note -/

namespace OMA.P3Green61

/-- If `n^(k-1) ≤ c^k` in `ℕ` with `k ≥ 1`, then `n^(1 - 1/k) ≤ c` in `ℝ`. -/
theorem real_bound (n c k : ℕ) (hk : 1 ≤ k) (h : n ^ (k - 1) ≤ c ^ k) :
    (n : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ)) ≤ (c : ℝ) := by
  have hle : ((n : ℝ)) ^ (k - 1) ≤ (c : ℝ) ^ k := by exact_mod_cast h
  by_contra hlt
  push_neg at hlt
  have hp := pow_lt_pow_left₀ hlt (Nat.cast_nonneg c) (show k ≠ 0 by omega)
  rw [← Real.rpow_natCast ((n : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ))) k,
    ← Real.rpow_mul (Nat.cast_nonneg n)] at hp
  have hkr : (k : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have e : (1 - (1 : ℝ) / (k : ℝ)) * (k : ℝ) = ((k - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hk]; field_simp; push_cast; ring
  rw [e, Real.rpow_natCast] at hp
  linarith

end OMA.P3Green61

theorem OMA.solution : OMA.R_Green61_green_61_R1_H1_R1.H1 := by
  intro h ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := h (m + 2) (by omega)
  refine Filter.eventually_atTop.2 ⟨max N 1, fun n hn A hA => ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hb := OMA.P3Green61.real_bound n A.card (m + 2) (by omega) (hN n (le_of_max_le_left hn) A hA)
  have hexp : 1 - ε ≤ 1 - (1 : ℝ) / ((m + 2 : ℕ) : ℝ) := by
    have h1 : (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ≤ 1 / ((m : ℝ) + 1) := by
      push_cast
      apply one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  exact le_trans (Real.rpow_le_rpow_of_exponent_le hnr hexp) hb
