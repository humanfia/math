import Submission.Obl.SphereFlow__connected_rounding_assembly.Connection
import Submission.Obl.SphereFlow__metric_regularity

set_option linter.unusedSectionVars false

open Bundle Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__connected_rounding_assembly

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless]

lemma metric_pair_smooth (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    (X Y : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent ∞ (T% X)) (hY : ContMDiff I I.tangent ∞ (T% Y)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ g.inner x (X x) (Y x)) := by
  intro x
  have h : ContMDiffAt I (I.prod 𝓘(ℝ)) ∞
      (fun y ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) y (g.inner y (X y) (Y y))) x :=
    (hg x).clm_bundle_apply₂ (hX x) (hY x)
  exact (contMDiffAt_section x).mp h

variable (U : Opens M)

def restrictMetric (g : RiemannianMetric (TangentSpace I : M → Type _)) :
    RiemannianMetric (TangentSpace I : U → Type _) where
  inner x := g.inner x.val
  symm x := g.symm x.val
  pos x := g.pos x.val
  continuousAt x := g.continuousAt x.val
  isVonNBounded x := g.isVonNBounded x.val

lemma restrictMetric_smooth [T2Space M] [CompactSpace U]
    (hU : IsClosed (U : Set M)) (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x))) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x ((restrictMetric U g).inner x)) := by
  apply Submission.SphereFlow.metric_regularity
  intro X Y hX hY
  have h := (metric_pair_smooth g hg (extendField U X) (extendField U Y)
    (contMDiff_extendField U hU X hX) (contMDiff_extendField U hU Y hY)).comp
      (contMDiff_subtype_val (I := I) (U := U))
  simp only [Function.comp_def, extendField_val] at h
  exact h

lemma restrictCov_compatible (hU : IsClosed (U : Set M))
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hm : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ ⟨g⟩ cov) :
    @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I U _ _ _
      ⟨restrictMetric U g⟩ (restrictCov U cov) := by
  intro X Y hX hY x v
  have hX' := contMDiff_extendField U hU X hX
  have hY' := contMDiff_extendField U hU Y hY
  have h := hm (extendField U X) (extendField U Y) hX' hY' x.val v
  change mvfderiv I (fun y ↦ g.inner y (extendField U X y) (extendField U Y y)) x.val v = _ at h
  have hd := mvfderiv_restrict U
    (fun y ↦ g.inner y (extendField U X y) (extendField U Y y)) x
    ((metric_pair_smooth g hg _ _ hX' hY' x.val).mdifferentiableAt (by simp))
  simp only [extendField_val] at hd h
  have hdv := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) hd
  exact hdv.trans h

end
end Submission.Obl.SphereFlow__connected_rounding_assembly
