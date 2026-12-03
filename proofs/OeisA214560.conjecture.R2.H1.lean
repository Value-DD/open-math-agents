import OMAReductions.R_OeisA214560_conjecture_R2

-- Step OeisA214560.conjecture.R2.H1: hypothesis H1 of reduction OeisA214560.conjecture.R2

/-! Ramanujan-Nagell, elementary: model Z[w], w=(1+sqrt-7)/2, by integer pairs; norm-2^m descent gives b_m = +-1 for the Lucas sequence b; mod 4 and mod 7 (period 21) restrict to m = 3,5,13 mod 21; 7-adic lifting of w^21 = 1 + 7(179+41w) rules out the rest. -/

namespace OMA.RN

/-- multiplication by ω on `a + b ω` (ω² = ω - 2). -/
def mulW (p : ℤ × ℤ) : ℤ × ℤ := (-2 * p.2, p.1 + p.2)
/-- multiplication by ω̄ = 1 - ω. -/
def mulWb (p : ℤ × ℤ) : ℤ × ℤ := (p.1 + 2 * p.2, -p.1)

/-- `pw m = ω^m`. -/
def pw : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | m + 1 => mulW (pw m)

/-- `cpw m = ω̄^m`. -/
def cpw : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | m + 1 => mulWb (cpw m)

/-- conjugation: ω̄^m = conj (ω^m), conj (a + bω) = (a+b) - bω. -/
lemma cpw_eq (m : ℕ) : cpw m = ((pw m).1 + (pw m).2, -(pw m).2) := by
  induction m with
  | zero => simp [cpw, pw]
  | succ m ih =>
    simp only [cpw, pw, mulW, mulWb, ih]
    ext <;> simp <;> ring

/-- Lucas recurrence `b_{m+2} = b_{m+1} - 2 b_m`. -/
lemma pw_rec (m : ℕ) : (pw (m + 2)).2 = (pw (m + 1)).2 - 2 * (pw m).2 := by
  simp only [pw, mulW]; ring

/-- Descent: a primitive element of norm `2^m` is `±ω^m` or `±ω̄^m`. -/
theorem descent : ∀ (m : ℕ) (a b : ℤ), a ^ 2 + a * b + 2 * b ^ 2 = 2 ^ m →
    ¬ (2 ∣ a ∧ 2 ∣ b) → ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      ((a = s * (pw m).1 ∧ b = s * (pw m).2) ∨ (a = s * (cpw m).1 ∧ b = s * (cpw m).2)) := by
  intro m
  induction m with
  | zero =>
    intro a b h _
    have h7 : 7 * b ^ 2 ≤ 4 := by nlinarith [sq_nonneg (2 * a + b)]
    have hb : b = 0 := by
      have : -1 < b ∧ b < 1 := by constructor <;> nlinarith
      omega
    subst hb
    have : (a - 1) * (a + 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h1 | h1
    · exact ⟨1, Or.inl rfl, Or.inl (by simp [pw]; linarith)⟩
    · exact ⟨-1, Or.inr rfl, Or.inl (by simp [pw]; linarith)⟩
  | succ m ih =>
    intro a b h hprim
    rcases Int.even_or_odd a with ⟨c, hc⟩ | ⟨c, hc⟩ <;>
      rcases Int.even_or_odd b with ⟨d, hd⟩ | ⟨d, hd⟩
    · exact absurd ⟨⟨c, by omega⟩, ⟨d, by omega⟩⟩ hprim
    · -- a = 2c even, b odd: α = ω β, β = (b + c, -c)
      have hn : (b + c) ^ 2 + (b + c) * (-c) + 2 * (-c) ^ 2 = 2 ^ m := by
        have : a ^ 2 + a * b + 2 * b ^ 2 = 2 * ((b + c) ^ 2 + (b + c) * (-c) + 2 * (-c) ^ 2) := by
          subst hc; ring
        have h2m : (2 : ℤ) ^ (m + 1) = 2 * 2 ^ m := by ring
        linarith
      have hp : ¬ (2 ∣ (b + c) ∧ 2 ∣ -c) := by
        rintro ⟨⟨e, he⟩, ⟨f, hf⟩⟩; omega
      obtain ⟨s, hs, hcase⟩ := ih (b + c) (-c) hn hp
      rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨s, hs, Or.inl ⟨?_, ?_⟩⟩ <;> simp only [pw, mulW] <;> linarith
      · cases m with
        | zero =>
          refine ⟨s, hs, Or.inl ⟨?_, ?_⟩⟩ <;> simp only [pw, cpw, mulW] at * <;> linarith
        | succ m' =>
          exfalso
          simp only [cpw, mulWb] at h1 h2
          have : b = 2 * (s * (cpw m').2) := by linarith
          generalize s * (cpw m').2 = z at this
          omega
    · -- a odd, b even: norm odd
      exfalso
      have : (2 : ℤ) ∣ 2 ^ (m + 1) := dvd_pow_self 2 (Nat.succ_ne_zero m)
      rw [← h] at this
      obtain ⟨e, he⟩ := this
      subst hc hd
      have : (2 * c + 1) ^ 2 + (2 * c + 1) * (d + d) + 2 * (d + d) ^ 2
          = 2 * (2 * c ^ 2 + 2 * c + 2 * c * d + d + 4 * d ^ 2) + 1 := by ring
      omega
    · -- a, b odd: a + b even, α = ω̄ β, β = (-b, (a+b)/2)
      obtain ⟨e, he⟩ : ∃ e, a + b = 2 * e := ⟨c + d + 1, by omega⟩
      have hn : (-b) ^ 2 + (-b) * e + 2 * e ^ 2 = 2 ^ m := by
        have : a ^ 2 + a * b + 2 * b ^ 2 = 2 * ((-b) ^ 2 + (-b) * e + 2 * e ^ 2) := by
          have ha : a = 2 * e - b := by linarith
          subst ha; ring
        have h2m : (2 : ℤ) ^ (m + 1) = 2 * 2 ^ m := by ring
        linarith
      have hp : ¬ (2 ∣ (-b) ∧ 2 ∣ e) := by
        rintro ⟨⟨f, hf⟩, _⟩; omega
      obtain ⟨s, hs, hcase⟩ := ih (-b) e hn hp
      rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · cases m with
        | zero =>
          refine ⟨s, hs, Or.inr ⟨?_, ?_⟩⟩ <;> simp only [pw, cpw, mulWb] at * <;> linarith
        | succ m' =>
          exfalso
          simp only [pw, mulW] at h1 h2
          have : b = 2 * (s * (pw m').2) := by linarith
          generalize s * (pw m').2 = z at this
          omega
      · refine ⟨s, hs, Or.inr ⟨?_, ?_⟩⟩ <;> simp only [cpw, mulWb] <;> linarith

/-- `b_m mod 4` pattern. -/
lemma pw_mod4 : ∀ j : ℕ, (pw (2 * j + 2)).2 % 4 = 1 ∧ (pw (2 * j + 3)).2 % 4 = 3 := by
  intro j
  induction j with
  | zero => simp [pw, mulW]
  | succ j ih =>
    have e1 : 2 * (j + 1) + 2 = 2 * j + 2 + 2 := by ring
    have e2 : 2 * (j + 1) + 3 = 2 * j + 3 + 2 := by ring
    have r1 := pw_rec (2 * j + 2)
    have r2 := pw_rec (2 * j + 3)
    rw [show 2 * j + 2 + 1 = 2 * j + 3 by ring] at r1
    rw [show 2 * j + 3 + 1 = 2 * j + 2 + 2 by ring] at r2
    rw [e1, e2]
    omega

/-- Even case: `t² + 7 = 2^(2j)` forces `j = 2`. -/
lemma even_case (t j : ℕ) (h : t ^ 2 + 7 = 2 ^ (2 * j)) : j = 2 := by
  have hN : t ^ 2 + 7 = (2 ^ j) ^ 2 := by rw [← pow_mul, mul_comm]; exact h
  have hlt : t < 2 ^ j := by
    by_contra hc
    have : (2 ^ j) ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left (not_lt.1 hc) 2
    omega
  obtain ⟨d, hd⟩ : ∃ d, 2 ^ j = t + d := ⟨2 ^ j - t, by omega⟩
  rw [hd] at hN
  have h2 : 2 * t * d + d ^ 2 = 7 := by nlinarith
  have hd2 : d ≤ 2 := by nlinarith
  interval_cases d
  · norm_num at h2
  · have ht : t = 3 := by norm_num at h2; omega
    subst ht
    have : (2 : ℕ) ^ j = 2 ^ 2 := by rw [hd]; norm_num
    exact Nat.pow_right_injective le_rfl this
  · norm_num at h2; omega

/-- The open core (7-adic part of Ramanujan–Nagell). -/
def LucasCore : Prop := ∀ m : ℕ, (pw m).2 = -1 → m ≤ 13

lemma pw_succ (m : ℕ) : pw (m + 1) = mulW (pw m) := rfl

/-- ω^21 ≡ 1 (mod 7). -/
lemma pw21 : (pw 21).1 % 7 = 1 ∧ (pw 21).2 % 7 = 0 := by decide

/-- ω^(m+21) ≡ ω^m (mod 7), componentwise. -/
lemma pw_period (m : ℕ) :
    (pw (m + 21)).1 ≡ (pw m).1 [ZMOD 7] ∧ (pw (m + 21)).2 ≡ (pw m).2 [ZMOD 7] := by
  induction m with
  | zero =>
    simp only [Nat.zero_add, Int.ModEq]
    refine ⟨?_, ?_⟩
    · rw [pw21.1]; decide
    · rw [pw21.2]; decide
  | succ m ih =>
    rw [show m + 1 + 21 = (m + 21) + 1 by ring, pw_succ (m + 21), pw_succ m]
    simp only [mulW]
    exact ⟨ih.2.mul_left (-2), ih.1.add ih.2⟩

lemma pw_mod_period (q r : ℕ) : (pw (r + 21 * q)).2 ≡ (pw r).2 [ZMOD 7] := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show r + 21 * (q + 1) = (r + 21 * q) + 21 by ring]
    exact (pw_period _).2.trans ih

lemma small_mod7 : ∀ r < 21, (pw r).2 % 7 = 6 → r = 3 ∨ r = 5 ∨ r = 13 := by decide

/-- `b_m = -1` forces `m ≡ 3, 5, 13 (mod 21)`. -/
theorem neg_one_mod21 (m : ℕ) (h : (pw m).2 = -1) :
    m % 21 = 3 ∨ m % 21 = 5 ∨ m % 21 = 13 := by
  have hm : m = m % 21 + 21 * (m / 21) := (Nat.mod_add_div m 21).symm
  have key := pw_mod_period (m / 21) (m % 21)
  rw [← hm, h] at key
  apply small_mod7 _ (Nat.mod_lt _ (by norm_num))
  have := key.symm
  unfold Int.ModEq at this
  rw [this]; decide

/-- Narrowed open core: only the residue classes 3, 5, 13 mod 21 remain. -/
def LucasCore21 : Prop :=
  ∀ m : ℕ, (pw m).2 = -1 → (m % 21 = 3 ∨ m % 21 = 5 ∨ m % 21 = 13) → m ≤ 13

theorem core_of_core21 (h : LucasCore21) : LucasCore :=
  fun m hm => h m hm (neg_one_mod21 m hm)

theorem H1_of_core (hcore : LucasCore) : OMA.R_OeisA214560_conjecture_R2.H1 := by
  intro t k h
  rcases Nat.even_or_odd (k + 3) with ⟨j, hj⟩ | hodd
  · have : j = 2 := even_case t j (by rw [h, hj, two_mul])
    omega
  -- t odd
  rcases Nat.even_or_odd t with ⟨u, hu⟩ | ⟨u, hu⟩
  · exfalso
    have : 2 ∣ t ^ 2 + 7 := by rw [h, pow_succ]; exact dvd_mul_left 2 _
    subst hu
    have : 2 ∣ (u + u) ^ 2 + 7 := this
    have e : (u + u) ^ 2 + 7 = 2 * (2 * u ^ 2 + 3) + 1 := by ring
    omega
  subst hu
  have hn : (u : ℤ) ^ 2 + (u : ℤ) * 1 + 2 * 1 ^ 2 = 2 ^ (k + 1) := by
    have h' : ((2 * u + 1) ^ 2 + 7 : ℤ) = 2 ^ (k + 3) := by exact_mod_cast h
    have : (2 : ℤ) ^ (k + 3) = 4 * 2 ^ (k + 1) := by ring
    nlinarith
  have hp : ¬ (2 ∣ (u : ℤ) ∧ 2 ∣ (1 : ℤ)) := by rintro ⟨_, h2⟩; omega
  obtain ⟨s, hs, hcase⟩ := descent (k + 1) u 1 hn hp
  have hb : (pw (k + 1)).2 = 1 ∨ (pw (k + 1)).2 = -1 := by
    rcases hcase with ⟨_, h2⟩ | ⟨_, h2⟩
    · rcases hs with rfl | rfl
      · left; linarith
      · right; linarith
    · rw [cpw_eq] at h2
      simp only at h2
      rcases hs with rfl | rfl
      · right; linarith
      · left; linarith
  obtain ⟨i, hi⟩ := hodd
  -- k + 3 = 2i + 1, so k + 1 = 2(i - 1) + 1 is odd
  rcases hb with hb | hb
  · -- b = 1 with odd index ⇒ index 1
    rcases Nat.lt_or_ge k 1 with hk | hk
    · omega
    · obtain ⟨j, hj⟩ : ∃ j, k + 1 = 2 * j + 3 := ⟨i - 2, by omega⟩
      have := (pw_mod4 j).2
      rw [hj] at hb; rw [hb] at this; norm_num at this
  · exact by have := hcore (k + 1) hb; omega


/-! ## Round 2: the 7-adic part (closes LucasCore21). -/

/-- multiplication in ℤ[ω] on pairs. -/
def mulP (p q : ℤ × ℤ) : ℤ × ℤ :=
  (p.1 * q.1 - 2 * p.2 * q.2, p.1 * q.2 + p.2 * q.1 + p.2 * q.2)

lemma pw_add (m n : ℕ) : pw (m + n) = mulP (pw m) (pw n) := by
  induction n with
  | zero => ext <;> simp [mulP, pw]
  | succ n ih =>
    rw [← Nat.add_assoc, pw_succ, pw_succ, ih]
    simp only [mulW, mulP]
    ext <;> simp <;> ring

/-- If ω^N = 1 + 7^k (x + yω) then ω^(N u) ≡ 1 + u 7^k (x + yω) mod 7^(2k). -/
lemma lift (N k : ℕ) (x y : ℤ) (hN : pw N = (1 + 7 ^ k * x, 7 ^ k * y)) :
    ∀ u : ℕ, ∃ α β : ℤ, pw (N * u) =
      (1 + (u : ℤ) * 7 ^ k * x + (7 ^ k) ^ 2 * α, (u : ℤ) * 7 ^ k * y + (7 ^ k) ^ 2 * β) := by
  intro u
  induction u with
  | zero => exact ⟨0, 0, by simp [pw]⟩
  | succ u ih =>
    obtain ⟨α, β, h⟩ := ih
    refine ⟨α + u * x ^ 2 + 7 ^ k * α * x - 2 * u * y ^ 2 - 2 * 7 ^ k * β * y,
      2 * u * x * y + 7 ^ k * α * y + β + 7 ^ k * β * x + u * y ^ 2 + 7 ^ k * β * y, ?_⟩
    rw [Nat.mul_succ, pw_add, h, hN]
    simp only [mulP]
    push_cast
    ext <;> simp <;> ring

lemma pw21_val : pw 21 = (1254, 287) := by decide

lemma pw147_val : pw 147 = (-8612783764496576597162, 9686403190895523610679) := by
  rw [show (147 : ℕ) = 21 + 21 + 21 + 21 + 21 + 21 + 21 by norm_num,
    pw_add, pw_add, pw_add, pw_add, pw_add, pw_add, pw21_val]
  norm_num [mulP]

/-- ω^(21·7^j) = 1 + 7^(j+1) (x + yω) with x ≡ 4, y ≡ 6 (mod 7). -/
lemma tower_succ : ∀ j : ℕ, ∃ x y : ℤ,
    pw (21 * 7 ^ (j + 1)) = (1 + 7 ^ (j + 2) * x, 7 ^ (j + 2) * y) ∧ x % 7 = 4 ∧ y % 7 = 6 := by
  intro j
  induction j with
  | zero =>
    refine ⟨-175771097234624012187, 197681697773378032871, ?_, by decide, by decide⟩
    rw [show 21 * 7 ^ (0 + 1) = 147 by norm_num, pw147_val]
    ext <;> norm_num
  | succ j ih =>
    obtain ⟨x, y, h, hx, hy⟩ := ih
    obtain ⟨α, β, hl⟩ := lift (21 * 7 ^ (j + 1)) (j + 2) x y h 7
    refine ⟨x + 7 * (7 ^ j * α), y + 7 * (7 ^ j * β), ?_, ?_, ?_⟩
    · rw [show 21 * 7 ^ (j + 1 + 1) = 21 * 7 ^ (j + 1) * 7 by ring, hl]
      ext <;> simp <;> ring
    · rw [Int.add_mul_emod_self_left]; exact hx
    · rw [Int.add_mul_emod_self_left]; exact hy

lemma tower (j : ℕ) : ∃ x y : ℤ,
    pw (21 * 7 ^ j) = (1 + 7 ^ (j + 1) * x, 7 ^ (j + 1) * y) ∧ x % 7 = 4 ∧ y % 7 = 6 := by
  cases j with
  | zero =>
    refine ⟨179, 41, ?_, by decide, by decide⟩
    rw [show 21 * 7 ^ 0 = 21 by norm_num, pw21_val]
    ext <;> norm_num
  | succ j => exact tower_succ j

lemma no_sol (r : ℕ) (hr : (pw r).2 = -1)
    (hc : ∀ x y : ℤ, x % 7 = 4 → y % 7 = 6 → ¬ (7 : ℤ) ∣ ((pw r).1 - 1) * y - x)
    (t : ℕ) (ht : t ≠ 0) : (pw (r + 21 * t)).2 ≠ -1 := by
  obtain ⟨w, u, hu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd ht 7 (by norm_num)
  obtain ⟨x, y, hpw, hx, hy⟩ := tower w
  obtain ⟨α, β, hl⟩ := lift (21 * 7 ^ w) (w + 1) x y hpw u
  intro hb
  rw [show r + 21 * (7 ^ w * u) = r + 21 * 7 ^ w * u by ring, pw_add, hl] at hb
  simp only [mulP, hr] at hb
  have hK : ((7 : ℤ) ^ (w + 1)) ≠ 0 := by positivity
  have key : (7 : ℤ) ^ (w + 1) * ((u : ℤ) * (((pw r).1 - 1) * y - x)) =
      (7 : ℤ) ^ (w + 1) * ((7 : ℤ) ^ (w + 1) * (α - ((pw r).1 - 1) * β)) := by
    linear_combination hb
  have h1 := mul_left_cancel₀ hK key
  have h7 : (7 : ℤ) ∣ (u : ℤ) * (((pw r).1 - 1) * y - x) := by
    rw [h1]; exact Dvd.dvd.mul_right (dvd_pow_self 7 (Nat.succ_ne_zero w)) _
  have hp7 : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.2 (by norm_num)
  rcases hp7.dvd_or_dvd h7 with h | h
  · exact hu (by exact_mod_cast h)
  · exact hc x y hx hy h

theorem core21 : LucasCore21 := by
  intro m hb hr
  have hm : m % 21 + 21 * (m / 21) = m := Nat.mod_add_div m 21
  by_contra hgt
  have ht : m / 21 ≠ 0 := by omega
  rcases hr with h | h | h
  · have := no_sol 3 (by decide)
      (by intro x y hx hy hd; rw [show (pw 3).1 = -2 by decide] at hd; obtain ⟨z, hz⟩ := hd; omega)
      (m / 21) ht
    rw [← h, hm] at this; exact this hb
  · have := no_sol 5 (by decide)
      (by intro x y hx hy hd; rw [show (pw 5).1 = 6 by decide] at hd; obtain ⟨z, hz⟩ := hd; omega)
      (m / 21) ht
    rw [← h, hm] at this; exact this hb
  · have := no_sol 13 (by decide)
      (by intro x y hx hy hd; rw [show (pw 13).1 = -90 by decide] at hd; obtain ⟨z, hz⟩ := hd; omega)
      (m / 21) ht
    rw [← h, hm] at this; exact this hb

end OMA.RN

theorem OMA.solution : OMA.R_OeisA214560_conjecture_R2.H1 :=
  OMA.RN.H1_of_core (OMA.RN.core_of_core21 OMA.RN.core21)
