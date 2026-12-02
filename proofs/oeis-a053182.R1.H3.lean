import OMAReductions.R_oeis_a053182_R1

-- Step oeis-a053182.R1.H3: hypothesis H3 of reduction oeis-a053182.R1

/-! RESEARCH ATTEMPT (local). With F(t) = t/log(t)^2, F'(t) = 1/log^2 t - 2/log^3 t, so by the fundamental theorem of calculus the integral equals F(x) - F(2) + 2*int_2^x dt/log^3 t. Splitting the last integral at sqrt x bounds it by sqrt(x)/log(2)^3 + 8x/log(x)^3, and both sqrt x and x/log^3 x are o(x/log^2 x); hence the ratio tends to 1. -/

lemma OMA.A053182.hasDerivAt_F {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun t : ℝ => t / Real.log t ^ 2)
      (1 / Real.log t ^ 2 - 2 * (1 / Real.log t ^ 3)) t := by
  have hl : 0 < Real.log t := Real.log_pos ht
  have ht0 : t ≠ 0 := ne_of_gt (by linarith)
  have hl0 : Real.log t ≠ 0 := hl.ne'
  have h1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0
  have h2 : HasDerivAt (fun t : ℝ => t / Real.log t ^ 2)
      ((1 * Real.log t ^ 2 - t * (((2:ℕ):ℝ) * Real.log t ^ (2 - 1) * t⁻¹)) /
        (Real.log t ^ 2) ^ 2) t :=
    (hasDerivAt_id' t).div (h1.fun_pow 2) (pow_ne_zero 2 hl0)
  refine h2.congr_deriv ?_
  norm_num
  field_simp

lemma OMA.A053182.cont (n : ℕ) :
    ContinuousOn (fun t : ℝ => 1 / Real.log t ^ n) (Set.Ici 2) := by
  intro t ht
  have ht2 : (2:ℝ) ≤ t := ht
  have hl : 0 < Real.log t := Real.log_pos (by linarith)
  apply ContinuousAt.continuousWithinAt
  apply ContinuousAt.div continuousAt_const
  · exact (Real.continuousAt_log (by linarith)).pow n
  · exact pow_ne_zero n hl.ne'

lemma OMA.A053182.ii (n : ℕ) {a b : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    IntervalIntegrable (fun t : ℝ => 1 / Real.log t ^ n) MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply (OMA.A053182.cont n).mono
  intro t ht
  rcases Set.mem_uIcc.1 ht with h | h
  · simp only [Set.mem_Ici]; linarith [h.1]
  · simp only [Set.mem_Ici]; linarith [h.1]

lemma OMA.A053182.f_eq {x : ℝ} (hx : 2 ≤ x) :
    (∫ t in (2:ℝ)..x, 1 / Real.log t ^ 2) =
      x / Real.log x ^ 2 - 2 / Real.log 2 ^ 2 + 2 * ∫ t in (2:ℝ)..x, 1 / Real.log t ^ 3 := by
  have hd : ∀ t ∈ Set.uIcc 2 x, HasDerivAt (fun t : ℝ => t / Real.log t ^ 2)
      (1 / Real.log t ^ 2 - 2 * (1 / Real.log t ^ 3)) t := by
    intro t ht
    apply OMA.A053182.hasDerivAt_F
    rcases Set.mem_uIcc.1 ht with h | h
    · linarith [h.1]
    · linarith [h.1, h.2]
  have hint : IntervalIntegrable (fun t : ℝ => 1 / Real.log t ^ 2 - 2 * (1 / Real.log t ^ 3))
      MeasureTheory.volume 2 x :=
    (OMA.A053182.ii 2 le_rfl hx).sub ((OMA.A053182.ii 3 le_rfl hx).const_mul 2)
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  rw [intervalIntegral.integral_sub (OMA.A053182.ii 2 le_rfl hx)
    ((OMA.A053182.ii 3 le_rfl hx).const_mul 2), intervalIntegral.integral_const_mul] at this

  linarith

lemma OMA.A053182.g_nonneg {x : ℝ} (hx : 2 ≤ x) :
    0 ≤ ∫ t in (2:ℝ)..x, 1 / Real.log t ^ 3 := by
  apply intervalIntegral.integral_nonneg hx
  intro u hu
  have : 0 < Real.log u := Real.log_pos (by linarith [hu.1])
  exact div_nonneg zero_le_one (pow_nonneg this.le 3)

lemma OMA.A053182.g_le {x : ℝ} (hx : 4 ≤ x) :
    (∫ t in (2:ℝ)..x, 1 / Real.log t ^ 3) ≤
      √x * (1 / Real.log 2 ^ 3) + 8 * (x / Real.log x ^ 3) := by
  have hx0 : (0:ℝ) ≤ x := by linarith
  have hs2 : (2:ℝ) ≤ √x := by
    have h := Real.sqrt_le_sqrt hx
    rwa [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  have hss : √x * √x = x := Real.mul_self_sqrt hx0
  have hsx : √x ≤ x := by nlinarith
  have hlogs : Real.log (√x) = Real.log x / 2 := Real.log_sqrt hx0
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  rw [← intervalIntegral.integral_add_adjacent_intervals (OMA.A053182.ii 3 le_rfl hs2)
    (OMA.A053182.ii 3 hs2 (by linarith))]
  have p1 : (∫ t in (2:ℝ)..√x, 1 / Real.log t ^ 3) ≤ ∫ t in (2:ℝ)..√x, 1 / Real.log 2 ^ 3 := by
    apply intervalIntegral.integral_mono_on hs2 (OMA.A053182.ii 3 le_rfl hs2)
      intervalIntegrable_const
    intro t ht
    have h1 : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht.1
    apply one_div_le_one_div_of_le (pow_pos hl2 3)
    exact pow_le_pow_left₀ hl2.le h1 3
  have p2 : (∫ t in √x..x, 1 / Real.log t ^ 3) ≤ ∫ t in √x..x, 8 / Real.log x ^ 3 := by
    apply intervalIntegral.integral_mono_on hsx (OMA.A053182.ii 3 hs2 (by linarith))
      intervalIntegrable_const
    intro t ht
    have h1 : Real.log x / 2 ≤ Real.log t := by
      rw [← hlogs]; exact Real.log_le_log (by linarith) ht.1
    have h2 : 8 / Real.log x ^ 3 = 1 / (Real.log x / 2) ^ 3 := by
      field_simp; ring
    rw [h2]
    apply one_div_le_one_div_of_le (pow_pos (half_pos hlx) 3)
    exact pow_le_pow_left₀ (half_pos hlx).le h1 3
  rw [intervalIntegral.integral_const, smul_eq_mul] at p1
  rw [intervalIntegral.integral_const, smul_eq_mul] at p2
  have c1 : 0 < 1 / Real.log 2 ^ 3 := div_pos one_pos (pow_pos hl2 3)
  have c2 : 0 < 8 / Real.log x ^ 3 := div_pos (by norm_num) (pow_pos hlx 3)
  have e2 : 8 * (x / Real.log x ^ 3) = x * (8 / Real.log x ^ 3) := by ring
  rw [e2]
  nlinarith

lemma OMA.A053182.hsq :
    (fun x : ℝ => √x) =o[Filter.atTop] (fun x : ℝ => x / Real.log x ^ 2) := by
  have h1 : (fun x : ℝ => Real.log x ^ 2) =o[Filter.atTop] (fun x : ℝ => √x) :=
    (isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ) < 1 / 2)).congr
      (fun x => Real.rpow_two _) (fun x => (Real.sqrt_eq_rpow x).symm)
  have h2 := h1.mul_isBigO
    (Asymptotics.isBigO_refl (fun x : ℝ => √x / Real.log x ^ 2) Filter.atTop)
  refine h2.congr' ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (1:ℝ)] with x hx
    have : Real.log x ≠ 0 := (Real.log_pos hx).ne'
    field_simp
  · filter_upwards [Filter.eventually_gt_atTop (1:ℝ)] with x hx
    have hss : √x * √x = x := Real.mul_self_sqrt (by linarith)
    rw [← mul_div_assoc, hss]

lemma OMA.A053182.hL3 :
    (fun x : ℝ => x / Real.log x ^ 3) =o[Filter.atTop] (fun x : ℝ => x / Real.log x ^ 2) := by
  have h1 : (fun x : ℝ => (Real.log x)⁻¹) =o[Filter.atTop] (fun _ => (1:ℝ)) :=
    (Asymptotics.isLittleO_one_iff ℝ).2 Real.tendsto_log_atTop.inv_tendsto_atTop
  have h2 := h1.mul_isBigO
    (Asymptotics.isBigO_refl (fun x : ℝ => x / Real.log x ^ 2) Filter.atTop)
  exact h2.congr (fun x => by ring) (fun x => one_mul _)

theorem OMA.solution : OMA.R_oeis_a053182_R1.H3 := by
  unfold OMA.R_oeis_a053182_R1.H3 Asymptotics.IsEquivalent
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB : (fun x : ℝ => (∫ t in (2:ℝ)..x, 1 / Real.log t ^ 2) - x / Real.log x ^ 2)
      =O[Filter.atTop]
      (fun x : ℝ => (2 / Real.log 2 ^ 2 + 2 * (1 / Real.log 2 ^ 3)) * √x
        + 16 * (x / Real.log x ^ 3)) := by
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [Filter.eventually_ge_atTop (4:ℝ)] with x hx
    have hx2 : (2:ℝ) ≤ x := by linarith
    have hlx : 0 < Real.log x := Real.log_pos (by linarith)
    have hs1 : 1 ≤ √x := by
      have := Real.sqrt_le_sqrt (show (1:ℝ) ≤ x by linarith)
      rwa [Real.sqrt_one] at this
    rw [OMA.A053182.f_eq hx2]
    have g0 := OMA.A053182.g_nonneg hx2
    have g1 := OMA.A053182.g_le hx
    have a0 : 0 < 2 / Real.log 2 ^ 2 := div_pos two_pos (pow_pos hl2 2)
    have a1 : 0 < 1 / Real.log 2 ^ 3 := div_pos one_pos (pow_pos hl2 3)
    have a2 : 0 ≤ x / Real.log x ^ 3 := div_nonneg (by linarith) (pow_nonneg hlx.le 3)
    have m1 : 0 ≤ (2 / Real.log 2 ^ 2) * (√x - 1) := mul_nonneg a0.le (by linarith)
    have m2 : 0 ≤ √x * (1 / Real.log 2 ^ 3) := mul_nonneg (by linarith) a1.le
    have hpos : 0 ≤ (2 / Real.log 2 ^ 2 + 2 * (1 / Real.log 2 ^ 3)) * √x
        + 16 * (x / Real.log x ^ 3) := by nlinarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg hpos, abs_le]
    constructor <;> nlinarith
  exact hB.trans_isLittleO
    ((OMA.A053182.hsq.const_mul_left _).add (OMA.A053182.hL3.const_mul_left 16))
