import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.ConformalNormalJets
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.FlowHessian
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.DiskTimeCurvature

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

/-- The normalized conformal flow equation at one positive time, expressed in
arbitrary global smooth orthonormal fields as in the frozen statement. -/
def IsFrameNormalizedFlowAt
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (k : ℝ) (w : ℝ → M → ℝ) (t : ℝ) : Prop :=
  ∀ X Y : (x : M) → TangentSpace I x,
    ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
    ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
    ∀ x : M, inner ℝ (X x) (X x) = 1 → inner ℝ (Y x) (Y x) = 1 →
      inner ℝ (X x) (Y x) = 0 → HasDerivAt (fun r => w r x)
        (k + Real.exp (-2 * w t x) *
          (((mvfderiv I (fun y => mvfderiv I (w t) y (X y)) x (X x) -
            mvfderiv I (w t) x (cov X x (X x))) +
            (mvfderiv I (fun y => mvfderiv I (w t) y (Y y)) x (Y x) -
            mvfderiv I (w t) x (cov Y x (Y x)))) - inner ℝ (curv cov X Y Y x) (X x))) t


variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- Complete normal variations and time evolution for the exact conformal disk integrals. -/
theorem exists_flow_disk_variations
    (hg : ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x
        ((RiemannianBundle.g : RiemannianMetric (TangentSpace I : M → Type _)).inner x)))
    (hdim : Module.finrank ℝ E = 2) (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    {U : Set (ℝ × M)} (hU : IsOpen U) {w : ℝ → M → ℝ}
    (hw : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun p : ℝ × M => w p.1 p.2) U)
    {a b t k : ℝ} (hAB : Icc a b ×ˢ (univ : Set M) ⊆ U) (ht : t ∈ Ioo a b)
    (hflow : IsFrameNormalizedFlowAt cov k w t) (F : EmbeddedDisk I M) :
    ∃ (Γ : ℝ → EmbeddedDisk I M) (J B : ℝ), Γ 0 = F ∧
      ContDiffAt ℝ ∞ (fun r => diskArea (I := I) RiemannianBundle.g (w t) (Γ r).val) 0 ∧
      ContDiffAt ℝ ∞ (fun r => diskLength (I := I) RiemannianBundle.g (w t) (Γ r).val) 0 ∧
      HasDerivAt (fun r => diskArea (I := I) RiemannianBundle.g (w t) (Γ r).val)
        (diskLength (I := I) RiemannianBundle.g (w t) F.val) 0 ∧
      HasDerivAt (fun r => diskLength (I := I) RiemannianBundle.g (w t) (Γ r).val) J 0 ∧
      HasDerivAt (deriv (fun r => diskArea (I := I) RiemannianBundle.g (w t) (Γ r).val)) J 0 ∧
      HasDerivAt (deriv (fun r => diskLength (I := I) RiemannianBundle.g (w t) (Γ r).val)) (-B) 0 ∧
      HasDerivAt (fun s => diskArea (I := I) RiemannianBundle.g (w s) F.val)
        (2 * k * diskArea (I := I) RiemannianBundle.g (w t) F.val - 4 * Real.pi + 2 * J) t ∧
      HasDerivAt (fun s => diskLength (I := I) RiemannianBundle.g (w s) F.val)
        (k * diskLength (I := I) RiemannianBundle.g (w t) F.val - B) t := by
  have hu : ContMDiff I 𝓘(ℝ) ∞ (w t) :=
    contMDiff_time_slice hw (fun x => hAB ⟨⟨ht.1.le, ht.2.le⟩, mem_univ x⟩)
  obtain ⟨Γ, hΓ, hA, hL, hdA, hdL, hdA₂, hdL₂⟩ := exists_conformal_embeddedDisk_normal_variation cov
    hdim htor hmet hu
    (fun X Y hX hY x hXX hYY hXY => flow_frame_hessian cov hflow hX hY x hXX hYY hXY) F
  refine ⟨Γ, _, _, hΓ, hA, hL, hdA, hdL, hdA₂, hdL₂, ?_, ?_⟩
  · have hd := hasDerivAt_diskArea_time_curvature (I := I) RiemannianBundle.g hg
      hU hw hAB ht F.property k
    convert hd using 1 <;> ring
  · exact hasDerivAt_diskLength_time_curvature (I := I) RiemannianBundle.g hg
      hU hw hAB ht F.property k

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
