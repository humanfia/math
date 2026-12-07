import Submission.P2M.Context_6e8821fd17984286aa82e6dfd9174800
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_horizontal_endpoint_derived_lift
import Submission.Definitions.Def_Geometry_Equichordal_HorizontalConstantProductSpectrum
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.DiscreteSubset
                                                                                               
                                                                             
                                            
                                      

open Geometry.Equichordal Set Filter Topology Metric Function

private theorem isolated_countable {Y : Type*} [TopologicalSpace Y]
    [SecondCountableTopology Y] (A : Set Y) : (A \ derivedSet A).Countable := by
  have hd : DiscreteTopology ↥(A \ derivedSet A : Set Y) := discreteTopology_of_noAccPts
    fun y hy hacc => hy.2 (derivedSet_mono _ _ sdiff_subset hacc)
  exact (HereditarilyLindelofSpace.isLindelof _).countable hd

theorem _root_.P2M_Sol_70ba326422a64b76b20d91de6bccbf8d.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    (J : CP2 → CP2) (hJa : ∀ v : ℂ × ℂ, J (affineToCP2 v) = affineToCP2 (-v)) :
    boundaryHorizontalConstantProductSpectrum D ⊆
      (fun y : DirectLimit (BoundaryAnchoredHistory D) T.transition ×
        DirectLimit (BoundaryAnchoredHistory D) T.transition =>
          T.parameter y.1 * T.parameter y.2) ''
      derivedSet {y | y.1 ∈ closure T.regularAffineLocus ∧
        y.2 ∈ closure T.regularAffineLocus ∧ T.phase y.1 = J (T.phase y.2)} := by
  classical
  intro c hc
  obtain ⟨n, hn⟩ := mem_iUnion.mp hc
  let F := {w ∈ boundaryHorizontalEndpointMatches D n |
    w.1.val * w.2.val / (D.B.μ : ℂ)^n = c}
  have hFn : ¬ F.Countable := hn
  have hex : ∃ w ∈ F, w ∈ derivedSet (boundaryHorizontalEndpointMatches D n) := by
    by_contra! h
    have hsub : F ⊆ boundaryHorizontalEndpointMatches D n \
        derivedSet (boundaryHorizontalEndpointMatches D n) := by
      intro w hw
      exact ⟨hw.1, h w hw⟩
    exact hFn ((isolated_countable (boundaryHorizontalEndpointMatches D n)).mono hsub)
  obtain ⟨w, hw, hwd⟩ := hex
  obtain ⟨y, hy, hys, hyt⟩ := rawBoundaryTrajectory_horizontal_endpoint_derived_lift
    cfg D T n J hJa w hwd
  refine ⟨y, hy, ?_⟩
  change T.parameter y.1 * T.parameter y.2 = c
  rw [hys, hyt]
  calc
    w.1.val * (((D.B.μ : ℂ)^n)⁻¹ * w.2.val) =
        w.1.val * w.2.val / (D.B.μ : ℂ)^n := by rw [div_eq_mul_inv]; ring
    _ = c := hw.2

