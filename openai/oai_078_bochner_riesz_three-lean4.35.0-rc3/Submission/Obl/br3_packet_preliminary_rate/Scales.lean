import Submission.Obl.br3_packet_preliminary_rate.Cells

/-!
# Scale identities of a packet system

With `ℓ = log (1/ε)` and `H = log λ / ℓ`:
`log λ = H ℓ`, `ρ₀ = λ^(-1/2)`, `ρ₀/ρ_t = ε^(t/2)`, `ρ_t σ_t = λ⁻¹`, and the number of time
boxes satisfies `log 2^(n_t) ≤ t ℓ + log 2`.
-/

namespace Submission.Obl.br3_packet_preliminary_rate

namespace PacketSystem

variable {S : PacketSystem} {B : ClassBounds}

theorem sigmat_pos (hS : S.InClass B) : 0 < S.σt :=
  mul_pos (Real.rpow_pos_of_pos (by linarith [hS.2.2.1]) _) (Real.rpow_pos_of_pos hS.1 _)

theorem ell_pos (hS : S.InClass B) : 0 < S.ℓ := by
  unfold ℓ
  apply Real.log_pos
  rw [lt_div_iff₀ hS.1]
  linarith [hS.2.1]

theorem lam_pos (hS : S.InClass B) : 0 < S.lam := by linarith [hS.2.2.1]

theorem log_lam_eq (hS : S.InClass B) : Real.log S.lam = S.HP * S.ℓ := by
  unfold HP
  rw [div_mul_cancel₀ _ (ell_pos hS).ne']

theorem log_eps_eq (hS : S.InClass B) : Real.log S.ε = -S.ℓ := by
  unfold ℓ
  rw [one_div, Real.log_inv, neg_neg]

theorem log_rho0_eq (hS : S.InClass B) : Real.log S.ρ0 = -(S.HP * S.ℓ) / 2 := by
  unfold ρ0
  rw [Real.log_rpow (lam_pos hS), log_lam_eq hS]
  ring

theorem log_rhot_eq (hS : S.InClass B) :
    Real.log S.ρt = -(S.HP * S.ℓ) / 2 + S.t * S.ℓ / 2 := by
  unfold ρt
  rw [Real.log_mul (Real.rpow_pos_of_pos (lam_pos hS) _).ne' (Real.rpow_pos_of_pos hS.1 _).ne',
    Real.log_rpow (lam_pos hS), Real.log_rpow hS.1, log_lam_eq hS, log_eps_eq hS]
  ring

theorem log_sigmat_eq (hS : S.InClass B) :
    Real.log S.σt = -(S.HP * S.ℓ) / 2 - S.t * S.ℓ / 2 := by
  unfold σt
  rw [Real.log_mul (Real.rpow_pos_of_pos (lam_pos hS) _).ne' (Real.rpow_pos_of_pos hS.1 _).ne',
    Real.log_rpow (lam_pos hS), Real.log_rpow hS.1, log_lam_eq hS, log_eps_eq hS]
  ring

theorem rho0_le_one (hS : S.InClass B) : S.ρ0 ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos hS.2.2.1.le (by norm_num)

theorem sigmat_le_one (hS : S.InClass B) (ht : 0 ≤ S.t) : S.σt ≤ 1 := by
  have h := log_sigmat_eq hS
  have hℓ := ell_pos hS
  have hHP : 0 ≤ S.HP := ht.trans hS.2.2.2.2.2.2.1
  rw [← Real.log_le_log_iff (sigmat_pos hS) one_pos, Real.log_one, h]
  nlinarith

/-- `log 2^(n_t) ≤ t ℓ + log 2`. -/
theorem log_two_pow_nt_le (hS : S.InClass B) (ht : 0 ≤ S.t) :
    Real.log ((2 : ℝ) ^ S.nt) ≤ S.t * S.ℓ + Real.log 2 := by
  rw [Real.log_pow]
  have hℓ := ell_pos hS
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnt : (S.nt : ℝ) ≤ S.t * Real.logb 2 (1 / S.ε) + 1 := by
    unfold nt
    have h0 : 0 ≤ S.t * Real.logb 2 (1 / S.ε) := by
      apply mul_nonneg ht
      apply Real.logb_nonneg (by norm_num)
      rw [le_div_iff₀ hS.1]; linarith [hS.2.1]
    exact (Nat.ceil_lt_add_one h0).le
  have hlogb : Real.logb 2 (1 / S.ε) * Real.log 2 = S.ℓ := by
    unfold ℓ Real.logb
    field_simp
  calc (S.nt : ℝ) * Real.log 2 ≤ (S.t * Real.logb 2 (1 / S.ε) + 1) * Real.log 2 :=
        mul_le_mul_of_nonneg_right hnt hlog2.le
    _ = S.t * (Real.logb 2 (1 / S.ε) * Real.log 2) + Real.log 2 := by ring
    _ = S.t * S.ℓ + Real.log 2 := by rw [hlogb]

theorem rho0_div_rhot_pow (hS : S.InClass B) (N : ℕ) :
    Real.log ((S.ρ0 / S.ρt) ^ N) = -(N * (S.t * S.ℓ / 2)) := by
  rw [Real.log_pow, Real.log_div (rho0_pos hS).ne' (rhot_pos hS).ne', log_rho0_eq hS,
    log_rhot_eq hS]
  ring

end PacketSystem

end Submission.Obl.br3_packet_preliminary_rate
