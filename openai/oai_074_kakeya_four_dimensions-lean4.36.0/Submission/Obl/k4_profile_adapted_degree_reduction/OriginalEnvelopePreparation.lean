import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalCorePreparation
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.S2GeometryNumerics

/-! Accepted scalar envelopes manufacture all actual preclass parameters,
without an atlas-degree restriction. -/

namespace Submission.Obl.k4_profile_adapted_degree_reduction.OriginalEnvelopePreparation

open MeasureTheory Set Metric
open scoped ENNReal
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
open Submission.Obl.k4_profile_adapted_degree_reduction.OriginalCorePreparation

noncomputable section
set_option autoImplicit false

set_option maxRecDepth 4096 in
theorem exists_envelope_constant :
    ∃ H₀ : ℝ, 1936 ≤ H₀ ∧
    ∀ {d : ProblemData} {S η : ℝ} (hd : d.Valid S η) {k m Mp Dp : ℕ}
      {p : OriginalPath (d.W k)} {κ₁ δ₀ σp : ℝ} {s : ℕ → ℝ}
      (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σp)
      {a : Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.AtlasData p}
      {Ξ : ℝ} {Mf Df q : ℕ} {α e : ℝ} {H : Fin (d.W k) → Set Incidence}
      (ha : a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) m s Ξ Mf Df q α e H)
      {loss τ : ℝ} (hloss : 0 < loss)
      (Good : Fin (d.W k) → Set Incidence) (hGood : ∀ w, MeasurableSet (Good w))
      (hpure : ∀ w z, z ∈ Good w →
        ∀ u ∈ Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid d.L loss,
          d.g k w u (observation (d.B k w) (delta (d.N k) u) z) ≤
            ENNReal.ofReal (d.N k ^ (-d.f u+τ)))
      {D J : ℕ}, 24*(24+q)+2 ≤ D → JetBound D J →
      ∀ Henv : ℝ, H₀ ≤ Henv → p.κ ≤ Henv → d.N k ^ loss ≤ Henv → d.N k ^ τ ≤ Henv →
      ∃ (hr : 0 < (Henv^100)⁻¹) (ht : 0 < preclassRefineMesh Henv J),
        Nonempty (CoreCuts hp a α Good loss τ ((Henv^100)⁻¹) (preclassRefineMesh Henv J) hr ht
          (ENNReal.ofReal (Henv^5)⁻¹) (ENNReal.ofReal (Henv^310)⁻¹)
          (ENNReal.ofReal (Henv^preclassMarkedPower J)⁻¹) (Henv^preclassMarkedPower J) J) := by
  obtain ⟨Ccoef,Ccore,hCcoef,hCcore,hcuts⟩ := exists_core_cuts_constants
  let H₀ := max 1936 (max (3*Ccoef*96^6) (18*Ccore))
  refine ⟨H₀,le_max_left _ _,?_⟩
  intro d S η hd k m Mp Dp p κ₁ δ₀ σp s hp a Ξ Mf Df q α e H ha loss τ hloss Good
    hGood hpure D J hD hjet Henv hH₀ hκH hlossH hτH
  have hH : 1936 ≤ Henv := (le_max_left _ _).trans hH₀
  have hH0 : 0 < Henv := by linarith only [hH]
  have hH1 : 1 ≤ Henv := by linarith only [hH]
  have hCdH : 3*Ccoef*96^6 ≤ Henv :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hH₀)
  have hCcH : 18*Ccore ≤ Henv :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hH₀)
  have hN : 0 < d.N k := by linarith only [hd.1 k]
  have hκ : 0 < p.κ := zero_lt_one.trans_le hp.one_le_slack
  have hv : 0 < (Henv^14)⁻¹ := by positivity
  have hv1 : (Henv^14)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hH1)
  have hbudget : ENNReal.ofReal (Henv^14)⁻¹*unitPacketBaseFactor (d.N k) loss τ p.κ ≤
      ENNReal.ofReal (Henv^5)⁻¹ := by
    calc _ ≤ ENNReal.ofReal (Henv^14)⁻¹*ENNReal.ofReal (Henv^9) :=
      mul_le_mul' le_rfl (unitPacketBaseFactor_envelope hN hp.one_le_slack
        (by linarith only [hH]) hκH hlossH hτH)
         _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
  have hcoeff := nativeEntry_discriminant_height hCcoef.le hH1 hκ.le hκH hCdH
  obtain ⟨hr,hr32,hrad⟩ := nativeEntry_radius_budget hCcore (by linarith only [hH]) hκ hκH hCcH
  have ht := (preclass_mesh_bounds (by linarith only [hH] : 729 ≤ Henv) J).1
  refine ⟨hr,ht,?_⟩
  exact hcuts hd hp ha hloss hr ht Good hGood hpure _ _ _ (Henv^14)⁻¹ hv hv1 hbudget hr32
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoeff
      (by positivity : 0 ≤ 18*Ccore)) hr.le).trans_lt hrad) hD hjet _
    (preclass_mesh_bounds (by linarith only [hH] : 729 ≤ Henv) J).2.2.2

theorem norming_mesh {κ H : ℝ} (hκ : 0 < κ) (hH : 729 ≤ H) (hκH : κ ≤ H) (J : ℕ) :
    (H^312)^J*(2*κ)*(2*preclassRefineMesh H J) ≤ 1/(4*κ) := by
  simpa only [Real.rpow_one] using preclass_norming_mesh hκ hH
    (show κ^(1 : ℝ) ≤ H by simpa only [Real.rpow_one] using hκH) J

theorem window_constant_envelope {κ H Uquery : ℝ} (hκ : 0 ≤ κ)
    (hH : 1936 ≤ H) (hκH : κ ≤ H) (hU0 : 0 ≤ Uquery) (hU : Uquery ≤ 4*H^2) :
    2*classWindowConstant κ 1 (packetCoreNear κ) (16*κ^5+Uquery) ≤ H^12 := by
  have hH0 : 0 < H := by linarith only [hH]
  have hU' : Uquery ≤ narrowClassCeiling H 1 := by
    simpa only [narrowClassCeiling,show (2 : ℝ)*1=2 by norm_num,Real.rpow_two] using hU
  have hpow : κ^5 ≤ H*κ^4 := by
    have hh := mul_le_mul_of_nonneg_right hκH (pow_nonneg hκ 4)
    nlinarith only [hh]
  have hE : 16*κ^5+Uquery ≤ packetCoreError κ H 1 (narrowClassCeiling H 1) := by
    unfold packetCoreError
    rw [Real.rpow_one]
    nlinarith only [hpow,hU']
  have hh := class_window_constant_envelope hH0 hH hκ hκH
    (show H^(1 : ℝ) ≤ H by rw [Real.rpow_one])
  apply le_trans ?_ hh
  unfold classWindowConstant
  rw [Real.rpow_one,Real.rpow_one]
  have hE0 : 0 ≤ 16*κ^5+Uquery+6 := by positivity
  gcongr

end
end Submission.Obl.k4_profile_adapted_degree_reduction.OriginalEnvelopePreparation
