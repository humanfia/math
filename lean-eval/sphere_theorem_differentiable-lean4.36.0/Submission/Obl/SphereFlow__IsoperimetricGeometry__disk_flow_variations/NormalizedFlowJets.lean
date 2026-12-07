import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.FlowNormalJets
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.ScalarRescaling

open Set Filter Bundle MeasureTheory CovariantDerivative LeanEval.Geometry.SphereTheorem
open scoped Topology Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [ModelWithCorners.Boundaryless I] [CompactSpace M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

set_option maxHeartbeats 20000000 in
/-- The full variation package in the normalization used by the Rosenau comparison. -/
theorem exists_normalized_flow_disk_variations
    (hg : ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x
        ((RiemannianBundle.g : RiemannianMetric (TangentSpace I : M → Type _)).inner x)))
    (hdim : Module.finrank ℝ E = 2) (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    {U : Set (ℝ × M)} (hU : IsOpen U) {w : ℝ → M → ℝ}
    (hw : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun p : ℝ × M => w p.1 p.2) U)
    {a b t k : ℝ} (hAB : Icc a b ×ˢ (univ : Set M) ⊆ U) (ht : t ∈ Ioo a b)
    (hk : 0 < k) (hflow : IsFrameNormalizedFlowAt cov k w t) (F : EmbeddedDisk I M) :
    let A := fun s (P : EmbeddedDisk I M) => k * diskArea (I := I) RiemannianBundle.g (w s) P.val / (4 * Real.pi)
    let L := fun s (P : EmbeddedDisk I M) => Real.sqrt k * diskLength (I := I) RiemannianBundle.g (w s) P.val / (4 * Real.pi)
    ∃ (Γ : ℝ → EmbeddedDisk I M) (J B : ℝ), Γ 0 = F ∧
      ContDiffAt ℝ ∞ (fun r => A t (Γ r)) 0 ∧
      ContDiffAt ℝ ∞ (fun r => L t (Γ r)) 0 ∧
      HasDerivAt (fun r => A t (Γ r)) (L t F) 0 ∧
      HasDerivAt (fun r => L t (Γ r)) J 0 ∧
      HasDerivAt (deriv (fun r => A t (Γ r))) J 0 ∧
      HasDerivAt (deriv (fun r => L t (Γ r))) (-B) 0 ∧
      HasDerivAt (fun s => A s F) (k * (2 * A t F - 1 + 2 * J)) t ∧
      HasDerivAt (fun s => L s F) (k * (L t F - B)) t := by
  dsimp only
  obtain ⟨Γ, J, B, hΓ, hA, hL, hA₁, hL₁, hA₂, hL₂, hAt, hLt⟩ :=
    exists_flow_disk_variations cov hg hdim htor hmet hU hw hAB ht hflow F
  refine ⟨fun r => Γ ((Real.sqrt k)⁻¹ * r), J / (4 * Real.pi),
    B / (4 * Real.pi * Real.sqrt k), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [mul_zero] using hΓ
  · have hA' : ContDiffAt ℝ ∞
        (fun r => diskArea (I := I) RiemannianBundle.g (w t) (Γ r).val)
        ((Real.sqrt k)⁻¹ * 0) := by simpa only [mul_zero] using hA
    exact ((contDiffAt_const.mul (hA'.comp 0
      (contDiffAt_const.mul contDiffAt_id))).div_const _)
  · have hL' : ContDiffAt ℝ ∞
        (fun r => diskLength (I := I) RiemannianBundle.g (w t) (Γ r).val)
        ((Real.sqrt k)⁻¹ * 0) := by simpa only [mul_zero] using hL
    exact ((contDiffAt_const.mul (hL'.comp 0
      (contDiffAt_const.mul contDiffAt_id))).div_const _)
  · exact hasDerivAt_area_normalized hk hA₁
  · exact hasDerivAt_length_normalized hk hL₁
  · exact hasDerivAt_deriv_area_normalized hk hA₂
  · exact hasDerivAt_deriv_length_normalized hk hL₂
  · exact hasDerivAt_area_time_normalized hAt
  · exact hasDerivAt_length_time_normalized hk hLt

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
