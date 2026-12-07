import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.PullbackRegularity

/-! Smooth pullback of time-dependent vector fields, including boundary times. -/

open Bundle Set Filter ContinuousLinearMap
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow

open Submission.Obl.SphereFlow__quarter_pinched_pic2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

lemma jointlySmooth_spatial_mfderiv_coordinates (F : ℝ → M → M) {D : Set ℝ}
    (hD : UniqueDiffOn ℝ D)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (Function.uncurry F) (D ×ˢ univ))
    {p : ℝ × M} (hp : p ∈ D ×ˢ univ) :
    ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun q : ℝ × M => inCoordinates E (TangentSpace I) E (TangentSpace I)
        p.2 q.2 (F p.1 p.2) (F q.1 q.2) (mfderiv I I (F q.1) q.2)) (D ×ˢ univ) p := by
  apply contMDiffWithinAt_clm_iff.mpr
  intro v
  obtain ⟨X, hX, hXe⟩ :=
    Submission.Obl.SphereFlow__metric_regularity.exists_smooth_symm (I := I) p.2 v
  have hs := jointlySmooth_spatial_derivative F hD hF ⟨X, hX⟩ p hp
  have hc := ((trivializationAt E (TangentSpace I) (F p.1 p.2)).contMDiffWithinAt_iff
    (by exact mem_baseSet_trivializationAt E (TangentSpace I) (F p.1 p.2))).mp hs
  apply hc.2.congr_of_eventuallyEq_of_mem _ hp
  filter_upwards [continuousWithinAt_snd hXe,
    continuousWithinAt_snd ((trivializationAt E (TangentSpace I) p.2).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E (TangentSpace I) p.2)),
    (hF p hp).continuousWithinAt
      ((trivializationAt E (TangentSpace I) (F p.1 p.2)).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt E (TangentSpace I) (F p.1 p.2)))] with q hXq hq hFq
  dsimp only [inCoordinates, ContinuousLinearMap.comp_apply]
  rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ (show F q.1 q.2 ∈ _ from hFq)]
  have hv : (trivializationAt E (TangentSpace I) p.2).symmL ℝ q.2 v = X q.2 := by
    rw [Trivialization.symmL_apply _ hq]
    exact hXq.symm
  rw [hv]
  rfl

/-- Spatial pullback is jointly smooth whenever the family has invertible spatial differential. -/
lemma JointlySmoothField.mpullback {W : ℝ → (x : M) → TangentSpace I x} {D : Set ℝ}
    (hW : JointlySmoothField W D) (hD : UniqueDiffOn ℝ D) (F : ℝ → M → M)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (Function.uncurry F) (D ×ˢ univ))
    (hi : ∀ t ∈ D, ∀ x, (mfderiv I I (F t) x).IsInvertible) :
    JointlySmoothField (fun t x => (mfderiv I I (F t) x).inverse (W t (F t x))) D := by
  intro p hp
  let A := fun q : ℝ × M => inCoordinates E (TangentSpace I) E (TangentSpace I)
    p.2 q.2 (F p.1 p.2) (F q.1 q.2) (mfderiv I I (F q.1) q.2)
  have hA : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E →L[ℝ] E) ∞ A (D ×ˢ univ) p :=
    jointlySmooth_spatial_mfderiv_coordinates F hD hF hp
  have hAi : (A p).IsInvertible := by
    dsimp only [A]
    rw [inCoordinates_eq (mem_baseSet_trivializationAt E (TangentSpace I) p.2)
      (mem_baseSet_trivializationAt E (TangentSpace I) (F p.1 p.2))]
    exact isInvertible_equiv.comp ((hi p.1 hp.1 p.2).comp isInvertible_equiv)
  have hInv : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun q : ℝ × M => (A q).inverse) (D ×ˢ univ) p :=
    hAi.contDiffAt_map_inverse.contMDiffAt.comp_contMDiffWithinAt p hA
  have hInvCoord : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun q : ℝ × M => inCoordinates E (TangentSpace I) E (TangentSpace I)
        (F p.1 p.2) (F q.1 q.2) p.2 q.2 (mfderiv I I (F q.1) q.2).inverse)
      (D ×ˢ univ) p := by
    apply hInv.congr_of_eventuallyEq_of_mem _ hp
    filter_upwards [continuousWithinAt_snd
      ((trivializationAt E (TangentSpace I) p.2).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt E (TangentSpace I) p.2)),
      (hF p hp).continuousWithinAt
        ((trivializationAt E (TangentSpace I) (F p.1 p.2)).open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt E (TangentSpace I) (F p.1 p.2)))] with q hq hFq
    dsimp only [A]
    rw [inCoordinates_eq (show F q.1 q.2 ∈ _ from hFq) hq, inCoordinates_eq hq (show F q.1 q.2 ∈ _ from hFq)]
    simp only [inverse_equiv_comp, inverse_comp_equiv, ContinuousLinearEquiv.symm_symm]
    rfl
  have hWF : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun q : ℝ × M => TotalSpace.mk' E (F q.1 q.2) (W q.1 (F q.1 q.2))) (D ×ˢ univ) p :=
    hW.comp (contMDiffOn_fst.prodMk hF) (fun q hq => ⟨hq.1, mem_univ _⟩) p hp
  exact hInvCoord.clm_apply_of_inCoordinates hWF contMDiffWithinAt_snd

end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
