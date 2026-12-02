import OMAReductions.R_Green70_green_70_R1_H2_R1

-- Step Green70.green_70.R1.H2.R1.H1: hypothesis H1 of reduction Green70.green_70.R1.H2.R1

/-! RESEARCH ATTEMPT (local). Small regimes discharged directly: for k <= 2 any k points are collinear; for k = 3, either P has 3 collinear points or every pair is visible (a point of P strictly between u and v would make u, w, v collinear); for k >= 4 the assumed case l >= 6 applies directly, and for l <= 4 it applies at l = 6 followed by HasMutuallyVisible.mono. -/

theorem OMA.solution : OMA.R_Green70_green_70_R1_H2_R1.H1 := by
  intro h k ℓ hℓ
  rcases Nat.lt_or_ge k 3 with hk | hk
  · refine ⟨k, fun P hP => Or.inl ?_⟩
    obtain ⟨S, hSP, hS⟩ := Finset.exists_subset_card_eq hP
    refine ⟨S, hSP, hS, ?_⟩
    interval_cases k
    · rw [Finset.card_eq_zero] at hS
      subst hS
      simp [collinear_empty]
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hS
      simp [collinear_singleton]
    · obtain ⟨a, b, -, rfl⟩ := Finset.card_eq_two.1 hS
      simpa using collinear_pair ℝ a b
  rcases eq_or_lt_of_le hk with hk3 | hk4
  · subst hk3
    refine ⟨ℓ, fun P hP => ?_⟩
    by_cases hc : Green70.HasCollinear 3 P
    · exact Or.inl hc
    right
    obtain ⟨S, hSP, hS⟩ := Finset.exists_subset_card_eq hP
    refine ⟨S, hSP, hS, ?_⟩
    intro u hu v hv huv w hw hwseg
    apply hc
    have hwu : w ≠ u := by
      rintro rfl
      exact huv ((left_mem_openSegment_iff).1 hwseg)
    have hwv : w ≠ v := by
      rintro rfl
      exact huv ((right_mem_openSegment_iff).1 hwseg)
    refine ⟨{u, w, v}, ?_, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx | hx <;> subst hx
      · exact hSP (Finset.mem_coe.1 hu)
      · exact hw
      · exact hSP (Finset.mem_coe.1 hv)
    · exact Finset.card_eq_three.2 ⟨u, w, v, hwu.symm, huv, hwv, rfl⟩
    · have hcol := (mem_segment_iff_wbtw.1 (openSegment_subset_segment ℝ u v hwseg)).collinear
      simpa using hcol
  · have hk4' : 4 ≤ k := hk4
    rcases Nat.lt_or_ge ℓ 6 with hl | hl
    · obtain ⟨n₀, hn⟩ := h k 6 hk4' le_rfl
      refine ⟨n₀, fun P hP => ?_⟩
      rcases hn P hP with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Green70.HasMutuallyVisible.mono (by omega) h2)
    · exact h k ℓ hk4' hl
