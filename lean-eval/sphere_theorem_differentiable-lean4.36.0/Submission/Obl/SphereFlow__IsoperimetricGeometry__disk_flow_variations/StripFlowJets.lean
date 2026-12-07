import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.NormalizedFlowJets
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.FlowWindow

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

/-- The full variation package in the normalization used by the Rosenau comparison. -/
theorem exists_normalized_flow_disk_variations_of_strip
    (hg : ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x
        ((RiemannianBundle.g : RiemannianMetric (TangentSpace I : M → Type _)).inner x)))
    (hdim : Module.finrank ℝ E = 2) (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    {T : WithTop ℝ} {w : ℝ → M → ℝ}
    (hw : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun p : ℝ × M => w p.1 p.2)
      {p : ℝ × M | 0 ≤ p.1 ∧ (p.1 : WithTop ℝ) < T})
    {t k : ℝ} (ht : 0 < t) (htT : (t : WithTop ℝ) < T)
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
  obtain ⟨U, a, b, hU, hUS, hAB, htab⟩ := exists_flow_time_window (M := M) ht htT
  exact exists_normalized_flow_disk_variations cov hg hdim htor hmet hU
    (hw.mono hUS) hAB htab hk hflow F

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
