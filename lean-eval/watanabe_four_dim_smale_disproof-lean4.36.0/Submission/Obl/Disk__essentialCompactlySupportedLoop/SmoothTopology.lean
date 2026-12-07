import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.Distribution.ContDiffMapSupportedIn
import Mathlib.Topology.UniformSpace.HeineCantor

namespace Submission.Obl.Disk__essentialCompactlySupportedLoop

open scoped Manifold ContDiff Topology

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

section Derivatives

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ B H}
    {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold J 1 P]

private theorem smooth_spatial_fderiv (u : P → E → F)
    (hu : ContMDiff (J.prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞ (Function.uncurry u)) :
    ContMDiff (J.prod 𝓘(ℝ, E)) 𝓘(ℝ, E →L[ℝ] F) ∞
      (fun z : P × E ↦ fderiv ℝ (u z.1) z.2) := by
  have h : ContMDiff ((J.prod 𝓘(ℝ, E)).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞
      (fun z : (P × E) × E ↦ u z.1.1 z.2) :=
    hu.comp ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd)
  intro z
  have hd := (h (z, z.2)).mfderiv (fun (a : P × E) (y : E) ↦ u a.1 y)
    Prod.snd (m := ∞) contMDiffAt_snd (by simp)
  erw [inTangentCoordinates_model_space] at hd
  simp_rw [mfderiv_eq_fderiv] at hd
  convert! hd using 1

/-- All spatial derivatives of a jointly smooth family vary smoothly with both variables. -/
theorem smooth_spatial_iteratedFDeriv (u : P → E → F)
    (hu : ContMDiff (J.prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞ (Function.uncurry u)) (i : ℕ) :
    ContMDiff (J.prod 𝓘(ℝ, E)) 𝓘(ℝ, E [×i]→L[ℝ] F) ∞
      (fun z : P × E ↦ iteratedFDeriv ℝ i (u z.1) z.2) := by
  induction i with
  | zero =>
    let c := (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.toContinuousLinearMap
    exact c.contDiff.contMDiff.comp hu
  | succ i ih =>
    have hd := smooth_spatial_fderiv (fun p ↦ iteratedFDeriv ℝ i (u p)) ih
    let c := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) ↦ E) F).symm
    exact c.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contMDiff.comp hd

end Derivatives

/-- On a fixed compact support, joint continuity of the spatial derivatives gives
continuity in the smooth displacement topology. -/
theorem continuous_supported_of_spatial_derivatives
    {P : Type*} [PseudoMetricSpace P] [CompactSpace P] {K : TopologicalSpace.Compacts E}
    (u : P → ContDiffMapSupportedIn E F ⊤ K)
    (h : ∀ i : ℕ, Continuous fun z : P × E ↦ iteratedFDeriv ℝ i (u z.1) z.2) :
    Continuous u := by
  apply (ContDiffMapSupportedIn.continuous_iff_comp u).mpr
  intro i
  apply UniformContinuous.continuous
  apply Metric.uniformContinuous_iff_le.mpr
  intro ε hε
  let v (z : P × K) := iteratedFDeriv ℝ i (u z.1) z.2.val
  have hv : Continuous v :=
    (h i).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  obtain ⟨δ, hδ, hbound⟩ := Metric.uniformContinuous_iff_le.mp
    (CompactSpace.uniformContinuous_of_continuous hv) ε hε
  refine ⟨δ, hδ, fun {a b} hab ↦ (BoundedContinuousFunction.dist_le hε.le).mpr ?_⟩
  intro x
  simp only [Function.comp_apply, ContDiffMapSupportedIn.structureMapCLM_top_apply]
  by_cases hx : x ∈ K
  · apply hbound (a := (a, ⟨x, hx⟩)) (b := (b, ⟨x, hx⟩))
    simpa [Prod.dist_eq] using hab
  · rw [(u a).iteratedFDeriv_zero_on_compl (i := i) hx, (u b).iteratedFDeriv_zero_on_compl (i := i) hx]
    exact (dist_self _).le.trans hε.le

end

end Submission.Obl.Disk__essentialCompactlySupportedLoop
