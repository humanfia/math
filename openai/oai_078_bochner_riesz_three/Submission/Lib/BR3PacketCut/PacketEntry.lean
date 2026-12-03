/-
Adapted from: here:o044

Finite packet-cut helpers developed by x0156 and x0225.
Source: Submission/Obl/br3_endpoint_packet_moment_of_positive_transport/PacketEntry.lean,
o044 branch x0225 at 46e5a24 (with the inherited x0156 helpers).
-/

import Mathlib

/-!
The packet L1 entry estimate in isotropic coherence. The area normalization
is explicit, so the lemma applies before choosing any positive candidate law.
-/

namespace Submission.Lib.BR3PacketCut

open MeasureTheory

/-- A packet of velocity radius `s`, tested at radius `rho`, has pairing
bounded by a constant times `s/rho`. This uses the smaller support's area,
the two packet normalizations, and the unit-modulus phase bound. -/
theorem packet_entry_le_of_support
    {X : Type*} [MeasurableSpace X] (mu : Measure X) (S : Set X)
    (psi chi phase : X → ℂ)
    {s rho D0 D1 V0 : ℝ}
    (hs : 0 < s) (hrho : 0 < rho) (hD0 : 0 ≤ D0) (hD1 : 0 ≤ D1)
    (hfinite : mu S < ⊤) (harea : mu.real S ≤ V0 * s ^ 2)
    (hsupport : ∀ v, v ∉ S → psi v = 0)
    (hpsi : ∀ v ∈ S, ‖psi v‖ ≤ D0 / s)
    (hchi : ∀ v ∈ S, ‖chi v‖ ≤ D1 / rho)
    (hphase : ∀ v ∈ S, ‖phase v‖ ≤ 1) :
    ‖∫ v, psi v * chi v * phase v ∂mu‖ ≤ V0 * D0 * D1 * (s / rho) := by
  have hC : 0 ≤ (D0 / s) * (D1 / rho) :=
    mul_nonneg (div_nonneg hD0 hs.le) (div_nonneg hD1 hrho.le)
  have hbound (v : X) (hv : v ∈ S) :
      ‖psi v * chi v * phase v‖ ≤ (D0 / s) * (D1 / rho) := by
    rw [norm_mul, norm_mul]
    have hprod := mul_le_mul (hpsi v hv) (hchi v hv)
      (norm_nonneg _) (div_nonneg hD0 hs.le)
    have h := mul_le_mul hprod (hphase v hv) (norm_nonneg _) hC
    simpa only [mul_one] using h
  have heq : (∫ v in S, psi v * chi v * phase v ∂mu) =
      ∫ v, psi v * chi v * phase v ∂mu :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => by simp [hsupport v hv]
  rw [← heq]
  calc
    _ ≤ ((D0 / s) * (D1 / rho)) * mu.real S :=
      norm_setIntegral_le_of_norm_le_const hfinite hbound
    _ ≤ ((D0 / s) * (D1 / rho)) * (V0 * s ^ 2) :=
      mul_le_mul_of_nonneg_left harea hC
    _ = _ := by
      field_simp
      <;> ring

/-- The preceding entry estimate for the actual rescaled planar windows.
The phase may be any complex function of modulus at most one. -/
theorem normalized_planar_packet_entry
    (eta chi : EuclideanSpace ℝ (Fin 2) → ℂ)
    (phase : EuclideanSpace ℝ (Fin 2) → ℂ)
    (V W : EuclideanSpace ℝ (Fin 2))
    {s rho K D0 D1 : ℝ}
    (hs : 0 < s) (hrho : 0 < rho) (hK : 0 ≤ K) (hD0 : 0 ≤ D0) (hD1 : 0 ≤ D1)
    (hsupport : ∀ v, eta v ≠ 0 → ‖v‖ ≤ K)
    (heta : ∀ v, ‖eta v‖ ≤ D0) (hchi : ∀ v, ‖chi v‖ ≤ D1)
    (hphase : ∀ v, ‖phase v‖ ≤ 1) :
    ‖∫ v, ((s⁻¹ : ℝ) : ℂ) * eta (s⁻¹ • (v - V)) *
      (((rho⁻¹ : ℝ) : ℂ) * chi (rho⁻¹ • (v - W))) * phase v‖ ≤
        (Real.pi * K ^ 2) * D0 * D1 * (s / rho) := by
  let S := Metric.closedBall V (K * s)
  have harea : volume.real S ≤ (Real.pi * K ^ 2) * s ^ 2 := by
    change (volume (Metric.closedBall V (K * s))).toReal ≤ _
    rw [EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (mul_nonneg hK hs.le),
      ENNReal.toReal_ofReal Real.pi_pos.le]
    nlinarith
  apply packet_entry_le_of_support volume S
    (fun v => ((s⁻¹ : ℝ) : ℂ) * eta (s⁻¹ • (v - V)))
    (fun v => ((rho⁻¹ : ℝ) : ℂ) * chi (rho⁻¹ • (v - W))) phase
    hs hrho hD0 hD1 (isCompact_closedBall V (K * s)).measure_lt_top harea
  · intro v hv
    have hz : eta (s⁻¹ • (v - V)) = 0 := by
      by_contra hn
      have hb := hsupport _ hn
      have hfrac : ‖v - V‖ / s ≤ K := by
        simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs),
          div_eq_mul_inv, mul_comm] using hb
      have hdist : dist v V ≤ K * s := by
        rw [dist_eq_norm]
        exact (div_le_iff₀ hs).mp hfrac
      exact hv (Metric.mem_closedBall.mpr hdist)
    simp [hz]
  · intro v _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
    simpa only [div_eq_mul_inv, mul_comm] using
      mul_le_mul_of_nonneg_left (heta (s⁻¹ • (v - V))) (inv_nonneg.mpr hs.le)
  · intro v _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrho)]
    simpa only [div_eq_mul_inv, mul_comm] using
      mul_le_mul_of_nonneg_left (hchi (rho⁻¹ • (v - W))) (inv_nonneg.mpr hrho.le)
  · intro v _
    exact hphase v

end Submission.Lib.BR3PacketCut
