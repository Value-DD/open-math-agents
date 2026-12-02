import OMAReductions.R_oeis_a347865_R1

-- Step oeis-a347865.R1.H1: hypothesis H1 of reduction oeis-a347865.R1

/-! RESEARCH ATTEMPT (local). Fermat x^2 + 2y^2 theorem via Thue: for p = 1, 3 mod 8, -2 is a square mod p (ZMod.exists_sq_eq_neg_two_iff), say a^2 = -2. With s = floor(sqrt p), pigeonhole on the (s+1)^2 > p values u + a v mod p (u, v in [0, s]) gives a nonzero (x, y), |x|, |y| <= s, with p | x^2 + 2y^2 < 3p; so x^2 + 2y^2 is p, or 2p with x = 2m and then y^2 + 2m^2 = p. -/

theorem OMA.TwoSq.sqrt_sq_lt (p : ℕ) (hp : p.Prime) : Nat.sqrt p ^ 2 < p := by
  refine lt_of_le_of_ne (Nat.sqrt_le' p) (fun h => ?_)
  rcases hp.eq_one_or_self_of_dvd (Nat.sqrt p) ⟨Nat.sqrt p, by rw [← sq]; exact h.symm⟩ with h1 | h1
  · rw [h1] at h
    have := hp.one_lt
    omega
  · rw [h1] at h
    have := hp.one_lt
    nlinarith

theorem OMA.TwoSq.pigeon (p a : ℕ) (hp : 0 < p) :
    ∃ u ∈ Finset.range (Nat.sqrt p + 1), ∃ v ∈ Finset.range (Nat.sqrt p + 1),
    ∃ u' ∈ Finset.range (Nat.sqrt p + 1), ∃ v' ∈ Finset.range (Nat.sqrt p + 1),
      (u ≠ u' ∨ v ≠ v') ∧ (u + a * v) % p = (u' + a * v') % p := by
  have hc : (Finset.range p).card <
      (Finset.range (Nat.sqrt p + 1) ×ˢ Finset.range (Nat.sqrt p + 1)).card := by
    rw [Finset.card_product, Finset.card_range, Finset.card_range, ← sq]
    exact Nat.lt_succ_sqrt' p
  have hf : Set.MapsTo (fun q : ℕ × ℕ => (q.1 + a * q.2) % p)
      ↑(Finset.range (Nat.sqrt p + 1) ×ˢ Finset.range (Nat.sqrt p + 1)) ↑(Finset.range p) := by
    intro q _
    simp only [Finset.coe_range, Set.mem_Iio]
    exact Nat.mod_lt _ hp
  obtain ⟨⟨u, v⟩, hq, ⟨u', v'⟩, hq', hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc hf
  rw [Finset.mem_product] at hq hq'
  refine ⟨u, hq.1, v, hq.2, u', hq'.1, v', hq'.2, ?_, heq⟩
  by_contra h
  push_neg at h
  exact hne (by rw [h.1, h.2])

theorem OMA.TwoSq.main (p : ℕ) (hp : p.Prime) (a : ℕ) (ha : (p : ℤ) ∣ (a : ℤ) ^ 2 + 2) :
    ∃ w x : ℕ, w ^ 2 + 2 * x ^ 2 = p := by
  have hp0 : 0 < p := hp.pos
  have hsp := OMA.TwoSq.sqrt_sq_lt p hp
  obtain ⟨u, hu, v, hv, u', hu', v', hv', hne, heq⟩ := OMA.TwoSq.pigeon p a hp0
  rw [Finset.mem_range] at hu hv hu' hv'
  set s := Nat.sqrt p with hs
  have hmod : (p : ℤ) ∣ ((u' + a * v' : ℕ) : ℤ) - ((u + a * v : ℕ) : ℤ) :=
    (Nat.modEq_iff_dvd).1 heq
  push_cast at hmod
  set x : ℤ := (u : ℤ) - u' with hx
  set y : ℤ := (v : ℤ) - v' with hy
  have hdvd1 : (p : ℤ) ∣ x + a * y := by
    have : x + a * y = -((u' : ℤ) + a * v' - (u + a * v)) := by rw [hx, hy]; ring
    rw [this]; exact (dvd_neg).2 hmod
  have hN : (p : ℤ) ∣ x ^ 2 + 2 * y ^ 2 := by
    have : x ^ 2 + 2 * y ^ 2 = (x + a * y) * (x - a * y) + ((a : ℤ) ^ 2 + 2) * y ^ 2 := by ring
    rw [this]
    exact dvd_add (Dvd.dvd.mul_right hdvd1 _) (Dvd.dvd.mul_right ha _)
  have hxb : x ^ 2 ≤ (s : ℤ) ^ 2 := by
    apply sq_le_sq' <;> · rw [hx]; omega
  have hyb : y ^ 2 ≤ (s : ℤ) ^ 2 := by
    apply sq_le_sq' <;> · rw [hy]; omega
  have hsp' : (s : ℤ) ^ 2 < p := by exact_mod_cast hsp
  have hpos : 0 < x ^ 2 + 2 * y ^ 2 := by
    rcases hne with h | h
    · have : x ≠ 0 := by rw [hx]; omega
      positivity
    · have : y ≠ 0 := by rw [hy]; omega
      positivity
  obtain ⟨k, hk⟩ := hN
  have hk0 : 0 < k := by
    by_contra h0
    push_neg at h0
    have : (p : ℤ) * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h0
    linarith
  have hk3 : k < 3 := by
    by_contra h3
    push_neg at h3
    have : (p : ℤ) * 3 ≤ p * k := mul_le_mul_of_nonneg_left h3 (by positivity)
    linarith
  interval_cases k
  · refine ⟨x.natAbs, y.natAbs, ?_⟩
    have : ((x.natAbs ^ 2 + 2 * y.natAbs ^ 2 : ℕ) : ℤ) = p := by
      push_cast
      simp only [sq_abs]
      linarith
    exact_mod_cast this
  · have h2 : Even (x ^ 2) := by
      have he : Even (x ^ 2 + 2 * y ^ 2) := ⟨p, by linarith⟩
      exact (Int.even_add.mp he).mpr (even_two_mul _)
    obtain ⟨m, hm⟩ := (Int.even_pow.mp h2).1
    refine ⟨y.natAbs, m.natAbs, ?_⟩
    have : ((y.natAbs ^ 2 + 2 * m.natAbs ^ 2 : ℕ) : ℤ) = p := by
      push_cast
      simp only [sq_abs]
      rw [hm] at hk
      ring_nf at hk
      linarith
    exact_mod_cast this

theorem OMA.solution : OMA.R_oeis_a347865_R1.H1 := by
  intro p hp h8
  have := Fact.mk hp
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at h8
  obtain ⟨r, hr⟩ := (ZMod.exists_sq_eq_neg_two_iff hp2).2 h8
  apply OMA.TwoSq.main p hp r.val
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val, sq, ← hr]
  ring
