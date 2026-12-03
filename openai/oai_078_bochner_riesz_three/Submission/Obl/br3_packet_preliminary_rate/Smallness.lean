import Submission.Obl.br3_packet_preliminary_rate.Counting

/-!
# The two smallness conditions at fine precision

With the output floor `θ = ε^(4 H₁ + 2)`:

* **tail**: if the decay order `K` satisfies `2 H₁ + A₀ + 1 ≤ τ (K + 1)`, then
  `C' (ρ₀/ρ_t)^(2K+2) n ≤ θ / 4` as soon as `ℓ ≥ log (4 C' J (10R)^4 + 1)`;
* **low masses**: `(3/2) log m + (3/2) log (θ E) + (ℓ/2) (H - t) ≤ K ℓ` whenever
  `(3/2) log E ≤ K ℓ` and `ℓ ≥ (1/2) log (2 · 180² J R⁴)`.
-/

namespace Submission.Obl.br3_packet_preliminary_rate

namespace PacketSystem

variable {S : PacketSystem} {B : ClassBounds}

theorem eps_rpow_eq (hS : S.InClass B) (x : ℝ) : S.ε ^ x = Real.exp (-(x * S.ℓ)) := by
  rw [Real.rpow_def_of_pos hS.1, log_eps_eq hS]
  ring_nf

theorem t_nonneg (hB : B.Valid) (hS : S.InClass B) : 0 ≤ S.t :=
  (hB.2.1.trans_le hS.2.2.2.2.2.1).le

theorem HP_le (hS : S.InClass B) : S.HP ≤ B.Hhi := hS.2.2.2.2.1

/-- **Tail smallness.** -/
theorem tail_condition (hB : B.Valid) (hS : S.InClass B) {A₀ C' : ℝ} {K : ℕ} (hC' : 0 ≤ C')
    (hK : 2 * B.Hhi + A₀ + 1 ≤ B.tlo * (K + 1))
    (hℓ : Real.log (4 * (C' * (B.J * (10 * B.R) ^ 4)) + 1) ≤ S.ℓ) :
    C' * (S.ρ0 / S.ρt) ^ (2 * (K + 1)) * S.n ≤ S.ε ^ A₀ / 4 := by
  have hρ0 := rho0_pos hS
  have hρt := rhot_pos hS
  have hρ01 := rho0_le_one hS
  have hR1 : 1 ≤ B.R := hB.2.2.2.2.1
  have hJ : (0 : ℝ) ≤ B.J := Nat.cast_nonneg _
  have hℓ0 := ell_pos hS
  have ht0 := t_nonneg hB hS
  set Q := C' * (B.J * (10 * B.R) ^ 4) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  -- the atom count in the form `n ≤ J (10 R)^4 / ρ₀^4`
  have hn : (S.n : ℝ) ≤ B.J * (10 * B.R) ^ 4 / S.ρ0 ^ 4 := by
    have h := card_atoms_le hB hS
    have h8 : 8 * (B.R / S.ρ0) + 2 ≤ 10 * B.R / S.ρ0 := by
      have : 2 ≤ 2 * B.R / S.ρ0 := by
        rw [le_div_iff₀ hρ0]; nlinarith
      have e : 10 * B.R / S.ρ0 = 8 * (B.R / S.ρ0) + 2 * B.R / S.ρ0 := by ring
      linarith
    have h0 : 0 ≤ 8 * (B.R / S.ρ0) + 2 := by positivity
    calc (S.n : ℝ) ≤ B.J * ((8 * (B.R / S.ρ0) + 2) ^ 2 * (8 * (B.R / S.ρ0) + 2) ^ 2) := h
      _ ≤ B.J * ((10 * B.R / S.ρ0) ^ 2 * (10 * B.R / S.ρ0) ^ 2) := by gcongr
      _ = B.J * (10 * B.R) ^ 4 / S.ρ0 ^ 4 := by ring
  -- exponential forms
  have hpow : (S.ρ0 / S.ρt) ^ (2 * (K + 1)) = Real.exp (-(((2 * (K + 1) : ℕ) : ℝ) * (S.t * S.ℓ / 2))) := by
    rw [← rho0_div_rhot_pow hS, Real.exp_log (by positivity)]
  have hinv : 1 / S.ρ0 ^ 4 = Real.exp (2 * (S.HP * S.ℓ)) := by
    have h : Real.log (S.ρ0 ^ 4) = -(2 * (S.HP * S.ℓ)) := by
      rw [Real.log_pow, log_rho0_eq hS]; push_cast; ring
    rw [one_div, ← Real.exp_log (by positivity : 0 < S.ρ0 ^ 4), h, Real.exp_neg, inv_inv]
  have hθ : S.ε ^ A₀ = Real.exp (-(A₀ * S.ℓ)) := eps_rpow_eq hS A₀
  -- the exponent comparison
  have hexp : -(((2 * (K + 1) : ℕ) : ℝ) * (S.t * S.ℓ / 2)) + 2 * (S.HP * S.ℓ) ≤
      -(A₀ * S.ℓ) - S.ℓ := by
    have h1 : B.tlo * (K + 1) ≤ S.t * (K + 1) :=
      mul_le_mul_of_nonneg_right hS.2.2.2.2.2.1 (by positivity)
    have h2 := HP_le hS
    push_cast
    nlinarith
  have hQexp : 4 * Q ≤ Real.exp S.ℓ := by
    have := Real.add_one_le_exp (Real.log (4 * Q + 1))
    rw [Real.exp_log (by positivity)] at this
    have h3 := Real.exp_le_exp.mpr hℓ
    rw [Real.exp_log (by positivity)] at h3
    linarith
  calc C' * (S.ρ0 / S.ρt) ^ (2 * (K + 1)) * S.n
      ≤ C' * (S.ρ0 / S.ρt) ^ (2 * (K + 1)) * (B.J * (10 * B.R) ^ 4 / S.ρ0 ^ 4) := by
        gcongr
    _ = Q * (Real.exp (-(((2 * (K + 1) : ℕ) : ℝ) * (S.t * S.ℓ / 2))) *
          Real.exp (2 * (S.HP * S.ℓ))) := by
        rw [← hinv, ← hpow, hQ]; ring
    _ = Q * Real.exp (-(((2 * (K + 1) : ℕ) : ℝ) * (S.t * S.ℓ / 2)) + 2 * (S.HP * S.ℓ)) := by
        rw [← Real.exp_add]
    _ ≤ Q * Real.exp (-(A₀ * S.ℓ) - S.ℓ) := by
        gcongr
    _ = (4 * Q) * Real.exp (-S.ℓ) * (S.ε ^ A₀ / 4) := by
        rw [hθ, sub_eq_add_neg, Real.exp_add]; ring
    _ ≤ Real.exp S.ℓ * Real.exp (-S.ℓ) * (S.ε ^ A₀ / 4) := by
        apply mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hQexp (Real.exp_pos _).le)
        have := Real.rpow_pos_of_pos hS.1 A₀
        positivity
    _ = S.ε ^ A₀ / 4 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- **Site count, logarithmic form.** -/
theorem log_card_sites_le (hB : B.Valid) (hS : S.InClass B) (hm : 0 < S.m) :
    Real.log S.m ≤ Real.log (2 * 180 ^ 2 * B.J * B.R ^ 4) + S.t * S.ℓ + 2 * (S.HP * S.ℓ) := by
  have hρt := rhot_pos hS
  have hσt := sigmat_pos hS
  have ht0 := t_nonneg hB hS
  have hρt1 := rhot_le_one hS
  have hσt1 := sigmat_le_one hS ht0
  have hR1 : 1 ≤ B.R := hB.2.2.2.2.1
  have hJ1 : (1 : ℝ) ≤ B.J := by exact_mod_cast hB.2.2.2.2.2.1
  have h := card_sites_le hB hS
  have h8 : 8 * (B.R / S.ρt) + 2 ≤ 10 * B.R / S.ρt := by
    have : 2 ≤ 2 * B.R / S.ρt := by rw [le_div_iff₀ hρt]; nlinarith
    have e : 10 * B.R / S.ρt = 8 * (B.R / S.ρt) + 2 * B.R / S.ρt := by ring
    linarith
  have h16 : 8 * (2 * B.R / S.σt) + 2 ≤ 18 * B.R / S.σt := by
    have : 2 ≤ 2 * B.R / S.σt := by rw [le_div_iff₀ hσt]; nlinarith
    have e : 18 * B.R / S.σt = 8 * (2 * B.R / S.σt) + 2 * B.R / S.σt := by ring
    linarith
  have hbound : (S.m : ℝ) ≤ B.J * 2 ^ S.nt * (180 ^ 2 * B.R ^ 4 / (S.ρt * S.σt) ^ 2) := by
    refine h.trans ?_
    have e : (10 * B.R / S.ρt) ^ 2 * (18 * B.R / S.σt) ^ 2 =
        180 ^ 2 * B.R ^ 4 / (S.ρt * S.σt) ^ 2 := by field_simp; ring
    rw [← e]
    gcongr
  have hmpos : (0 : ℝ) < S.m := by exact_mod_cast hm
  have hlogρσ : Real.log ((S.ρt * S.σt) ^ 2) = -(2 * (S.HP * S.ℓ)) := by
    rw [Real.log_pow, Real.log_mul hρt.ne' hσt.ne', log_rhot_eq hS, log_sigmat_eq hS]
    push_cast; ring
  have h2nt := log_two_pow_nt_le hS ht0
  have hprod : B.J * 2 ^ S.nt * (180 ^ 2 * B.R ^ 4 / (S.ρt * S.σt) ^ 2) =
      (180 ^ 2 * B.J * B.R ^ 4) * (2 : ℝ) ^ S.nt / (S.ρt * S.σt) ^ 2 := by ring
  have hsplit : Real.log ((180 ^ 2 * B.J * B.R ^ 4) * (2 : ℝ) ^ S.nt / (S.ρt * S.σt) ^ 2) =
      Real.log (180 ^ 2 * B.J * B.R ^ 4) + Real.log ((2 : ℝ) ^ S.nt) -
        Real.log ((S.ρt * S.σt) ^ 2) := by
    rw [Real.log_div (by positivity) (by positivity)]
    rw [Real.log_mul (by positivity) (by positivity)]
  have hL0 : Real.log (2 * 180 ^ 2 * B.J * B.R ^ 4) =
      Real.log 2 + Real.log (180 ^ 2 * B.J * B.R ^ 4) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    congr 1
    ring
  have hle := Real.log_le_log hmpos hbound
  rw [hprod, hsplit, hlogρσ] at hle
  linarith

/-- **Low masses.** -/
theorem low_condition (hB : B.Valid) (hS : S.InClass B) (hm : 0 < S.m) {E K : ℝ} (hE : 0 < E)
    (hK : (3 / 2 : ℝ) * Real.log E ≤ K * S.ℓ)
    (hℓ : (1 / 2 : ℝ) * Real.log (2 * 180 ^ 2 * B.J * B.R ^ 4) ≤ S.ℓ) :
    (3 / 2 : ℝ) * Real.log S.m + (3 / 2 : ℝ) * Real.log (S.ε ^ (4 * B.Hhi + 2) * E) +
      (S.ℓ / 2) * (S.HP - S.t) ≤ K * S.ℓ := by
  have hℓ0 := ell_pos hS
  have ht0 := t_nonneg hB hS
  have htH := hS.2.2.2.2.2.2.1
  have hH := HP_le hS
  have hsites := log_card_sites_le hB hS hm
  have hθ : Real.log (S.ε ^ (4 * B.Hhi + 2) * E) = -((4 * B.Hhi + 2) * S.ℓ) + Real.log E := by
    rw [Real.log_mul (Real.rpow_pos_of_pos hS.1 _).ne' hE.ne', Real.log_rpow hS.1,
      log_eps_eq hS]
    ring
  rw [hθ]
  have h1 : S.t * S.ℓ ≤ B.Hhi * S.ℓ := mul_le_mul_of_nonneg_right (htH.trans hH) hℓ0.le
  have h2 : S.HP * S.ℓ ≤ B.Hhi * S.ℓ := mul_le_mul_of_nonneg_right hH hℓ0.le
  have h3 : 0 ≤ S.t * S.ℓ := mul_nonneg ht0 hℓ0.le
  have h4 : 0 ≤ B.Hhi * S.ℓ := le_trans h3 h1
  have e1 : (S.ℓ / 2) * (S.HP - S.t) = (S.HP * S.ℓ) / 2 - (S.t * S.ℓ) / 2 := by ring
  have e2 : (4 * B.Hhi + 2) * S.ℓ = 4 * (B.Hhi * S.ℓ) + 2 * S.ℓ := by ring
  rw [e1, e2]
  set lm := Real.log (S.m : ℝ)
  set L₀ := Real.log (2 * 180 ^ 2 * (B.J : ℝ) * B.R ^ 4)
  set lE := Real.log E
  set H := B.Hhi * S.ℓ
  set HPl := S.HP * S.ℓ
  set tl := S.t * S.ℓ
  linarith

end PacketSystem

end Submission.Obl.br3_packet_preliminary_rate
