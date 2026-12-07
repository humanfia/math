import Submission.Obl.k4_general_parent_projected_layers.NativeMesh.ParentZoom

namespace Submission.Obl.k4_general_parent_projected_layers

open MeasureTheory Set
open NativeMesh
open Submission.Obl.k4_stable_native_signal_oscillation (NativePoint)
open Submission.Lib.K4AffineMeshCaps (baseMesh measurable_baseMesh)

/-- Original base caps normalize by the full original witness mass. -/
theorem rootMeshCap_cond_map {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (E : Set Ω) (hE0 : μ E ≠ 0)
    (f : Ω → NativePoint) (hf : Measurable f) {C delta : ℝ} (hC : 0 ≤ C) (hd : 0 < delta)
    (hcap : ∀ q : Fin 3 → ℤ,
      μ {p | baseMesh delta (rootBaseCoordinates (f p)) = q} ≤ ENNReal.ofReal (C * delta ^ 3)) :
    RootMeshCap ((ProbabilityTheory.cond μ E).map f) (C / (μ E).toReal) delta := by
  have hm : Measurable (fun p : NativePoint => baseMesh delta (rootBaseCoordinates p)) :=
    (measurable_baseMesh delta).comp measurable_rootBaseCoordinates
  have hmass : 0 < (μ E).toReal := ENNReal.toReal_pos hE0 (measure_ne_top μ E)
  intro q
  have hQ : MeasurableSet {p : NativePoint | baseMesh delta (rootBaseCoordinates p) = q} :=
    measurableSet_eq_fun hm measurable_const
  rw [Measure.map_apply hf hQ, ProbabilityTheory.cond, Measure.smul_apply, smul_eq_mul]
  have hrestrict : (μ.restrict E) (f ⁻¹' {p | baseMesh delta (rootBaseCoordinates p) = q}) ≤
      μ {p | baseMesh delta (rootBaseCoordinates (f p)) = q} := Measure.restrict_le_self _
  apply (mul_le_mul' le_rfl (hrestrict.trans (hcap q))).trans_eq
  have hinv : (μ E)⁻¹ = ENNReal.ofReal ((μ E).toReal⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos hmass, ENNReal.ofReal_toReal (measure_ne_top μ E)]
  rw [hinv, ← ENNReal.ofReal_mul (inv_nonneg.mpr hmass.le)]
  congr 1
  ring

theorem rootMeshCap_mono {μ : Measure NativePoint} {C H delta : ℝ}
    (hcap : RootMeshCap μ C delta) (hCH : C ≤ H) (hd : 0 ≤ delta) : RootMeshCap μ H delta := by
  intro q
  apply (hcap q).trans
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_right hCH (by positivity)

/-- The affine native zoom retains the original denominator before its
triangular Jacobian is canceled against the true-entry mass floor. -/
theorem rootMeshCap_cond_zoom {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (E : Set Ω) (hE0 : μ E ≠ 0)
    (f : Ω → NativePoint) (hf : Measurable f) (Z : Zoom) (hZ : Z.Ok)
    {C delta sigma : ℝ} (hC : 0 ≤ C) (hd : 0 < delta) (hs : 0 < sigma)
    (hresolve : ∀ i, (∑ j, |Z.baseMatrix i j| * delta) ≤ sigma)
    (hcap : ∀ q : Fin 3 → ℤ,
      μ {p | baseMesh delta (rootBaseCoordinates (f p)) = q} ≤ ENNReal.ofReal (C * delta ^ 3)) :
    RootMeshCap ((ProbabilityTheory.cond μ E).map (Z.nativePoint ∘ f))
      (27 * (C / (μ E).toReal) * |Z.baseMatrix.det|⁻¹) sigma := by
  have H := Z.rootMeshCap_nativePoint hZ hd hs
    (div_nonneg hC ENNReal.toReal_nonneg) hresolve (rootMeshCap_cond_map μ E hE0 f hf hC hd hcap)
  rw [Measure.map_map Z.measurable_nativePoint hf] at H
  exact H

/-- The q-cubed g Jacobian cancels against the ORIGINAL true-entry floor.
The native base filling constant costs only a^(-d) and fixed powers of K. -/
theorem normalized_packet_cap_bound {K a q g d mass : ℝ}
    (hK : 1 ≤ K) (ha : 0 < a) (hq : 0 < q) (hg : 0 < g)
    (hmass : a ^ d * q ^ 3 * g / K ^ 2 ≤ mass) :
    27 * (6 * K ^ 2 / mass) * (16384 * K ^ 3 * q ^ 3 * g) ≤ 16777216 * K ^ 7 / a ^ d := by
  have hK0 : 0 < K := by linarith
  have hfloor : 0 < a ^ d * q ^ 3 * g / K ^ 2 := by positivity
  have hap : 0 < a ^ d := Real.rpow_pos_of_pos ha _
  calc
    _ = (2654208 * K ^ 5 * q ^ 3 * g) / mass := by ring
    _ ≤ (2654208 * K ^ 5 * q ^ 3 * g) / (a ^ d * q ^ 3 * g / K ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) hfloor hmass
    _ = 2654208 * K ^ 7 / a ^ d := by field_simp <;> ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hap.le
      exact mul_le_mul_of_nonneg_right (by norm_num : (2654208 : ℝ) ≤ 16777216) (by positivity)

end Submission.Obl.k4_general_parent_projected_layers
