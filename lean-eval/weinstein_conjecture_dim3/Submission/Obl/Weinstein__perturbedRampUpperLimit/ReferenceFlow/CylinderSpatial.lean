-- Adapted from this LOT tree, o058/x0145 at 1ea4bba, CylinderSpatial.lean.
import Submission.Lib.FramedRampEstimate.CylinderJet

/-! # Spatial derivatives of a smooth field on a cylinder -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow

open Submission.Lib.FramedMonopole
open scoped Manifold ContDiff

variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Spatial differentiation along a fixed smooth frame preserves joint
smoothness in time and position. -/
theorem smooth_spatial_derivative (f : Frame I M) (j : Fin 3) {u : ℝ × M → V}
    (hu : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ,V) ∞ u) :
    ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ,V) ∞ (fun p : ℝ × M => f.deriv j (fun x => u (p.1,x)) p.2) := by
  let F (p : ℝ × M) (x : M) := u (p.1,x)
  let v (p : ℝ × M) := f.vec j p.2
  have hF : ContMDiff ((𝓘(ℝ).prod I).prod I) 𝓘(ℝ,V) ∞ (Function.uncurry F) :=
    hu.comp ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd)
  have hv : ContMDiff (𝓘(ℝ).prod I) I.tangent ∞ (fun p => (⟨p.2,v p⟩ : TangentBundle I M)) :=
    (f.vec j).contMDiff.comp contMDiff_snd
  intro p
  have hd := ContMDiffAt.mfderiv F Prod.snd (hF (p,p.2)) (contMDiffAt_snd (n := ∞)) (m := ∞) (by simp)
  let L (w : ℝ × M) : TangentSpace I w.2 →L[ℝ] TangentSpace 𝓘(ℝ,V) (u w) :=
    mfderiv I 𝓘(ℝ,V) (F w) w.2
  have ht : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ,V).tangent ∞
      (fun w : ℝ × M => (⟨u w,L w (v w)⟩ : TangentBundle 𝓘(ℝ,V) V)) p :=
    ContMDiffAt.clm_apply_of_inCoordinates (ϕ := L) (v := v) hd (hv p) (hu p)
  exact (contMDiff_snd_tangentBundle_modelSpace V 𝓘(ℝ,V)).contMDiffAt.comp p ht

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow
