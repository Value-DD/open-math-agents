import OMAReductions.R_oeis_a185956_R1

-- Step oeis-a185956.R1.H1: hypothesis H1 of reduction oeis-a185956.R1

/-! see research11 note -/

theorem OMA.solution : OMA.R_oeis_a185956_R1.H1 := by
  intro B Q _ hQ
  set M := Q.prod with hMdef
  have hM : 0 < M := List.prod_pos (fun s hs => (hQ s hs).pos)
  obtain ⟨r, hrge, hr⟩ := Nat.exists_infinite_primes (M + 3)
  have hrM : Nat.Coprime M r := by
    rw [Nat.coprime_comm, hr.coprime_iff_not_dvd]
    intro h
    have := Nat.le_of_dvd hM h
    omega
  obtain ⟨c, hcM, hcr⟩ := Nat.chineseRemainder hrM (M - 1) (r - 2)
  have hcopM : Nat.Coprime c M := by
    rw [Nat.Coprime, hcM.gcd_eq]
    have h1 : Nat.gcd (M - 1) M ∣ M - (M - 1) :=
      Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    rw [show M - (M - 1) = 1 by omega] at h1
    exact Nat.dvd_one.mp h1
  have hcopr : Nat.Coprime c r := by
    rw [Nat.Coprime, hcr.gcd_eq]
    have h1 : Nat.gcd (r - 2) r ∣ r - (r - 2) :=
      Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    rw [show r - (r - 2) = 2 by omega] at h1
    have h2 : Nat.Coprime 2 r := (Nat.coprime_primes Nat.prime_two hr).mpr (by omega)
    have h3 : Nat.gcd (r - 2) r ∣ Nat.gcd 2 r := Nat.dvd_gcd h1 (Nat.gcd_dvd_right _ _)
    rw [h2] at h3
    exact Nat.dvd_one.mp h3
  have hcop : Nat.Coprime c (M * r) := Nat.Coprime.mul_right hcopM hcopr
  have : NeZero (M * r) := ⟨by have := hr.pos; positivity⟩
  have hu : IsUnit (c : ZMod (M * r)) := (ZMod.isUnit_iff_coprime c (M * r)).mpr hcop
  obtain ⟨x, hxB, hx, hxc⟩ := Nat.forall_exists_prime_gt_and_eq_mod hu (B + r)
  have hxc' : x ≡ c [MOD M * r] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hxc
  have hxM : x ≡ M - 1 [MOD M] := (Nat.ModEq.of_mul_right r hxc').trans hcM
  have hxr : x ≡ r - 2 [MOD r] := (Nat.ModEq.of_mul_left M hxc').trans hcr
  refine ⟨x, by omega, hx, ?_, ?_⟩
  · intro hp2
    have h1 : x + 2 ≡ r - 2 + 2 [MOD r] := Nat.ModEq.add_right 2 hxr
    rw [show r - 2 + 2 = r by omega] at h1
    have h2 : r ∣ x + 2 := (Nat.modEq_zero_iff_dvd).mp (h1.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
    rcases hp2.eq_one_or_self_of_dvd r h2 with h | h
    · exact hr.one_lt.ne' h
    · omega
  · intro s hs hsd
    have hsM : s ∣ M := List.dvd_prod hs
    have h1 : x + 2 ≡ M - 1 + 2 [MOD M] := Nat.ModEq.add_right 2 hxM
    rw [show M - 1 + 2 = M + 1 by omega] at h1
    have h2 : s ∣ M + 1 := (h1.dvd_iff hsM).mp hsd
    have h3 : s ∣ 1 := (Nat.dvd_add_right hsM).mp h2
    exact (hQ s hs).one_lt.ne' (Nat.dvd_one.mp h3)
