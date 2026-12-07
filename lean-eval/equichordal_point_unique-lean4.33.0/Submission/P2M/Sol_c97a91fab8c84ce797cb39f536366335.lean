import Submission.P2M.Context_e4d325898e424043aa91563c3f067657
import Submission.Definitions.Def_Geometry_Equichordal_CenteredEndpointMap
import Submission.Theorems.Thm_Geometry_Equichordal_complexEndpointFlip_isOpen_analytic
import Submission.Theorems.Thm_Geometry_Equichordal_complex_endpoint_flip_signed_parameters
import Submission.Theorems.Thm_Geometry_Equichordal_affine_parameter_inverse
import Submission.Theorems.Thm_Geometry_Equichordal_affine_parameter_analytic_homeomorph
                                                               
                                                                            
                                                                                
                                                                 
                                                                             

open LeanEval.Geometry.Equichordal Geometry.Equichordal
open Topology Filter Metric Set

theorem _root_.P2M_Sol_c97a91fab8c84ce797cb39f536366335.solution (O : Plane) (hO : O 1 = 0) :
    AnalyticOnNhd ℂ
      (fun z : AffinePoint => affineParameterInverse (O 0 : ℂ)
        (z, complexCenteredEndpointMap O z)) (complexEndpointFlipDomain O) ∧
    ∀ z ∈ complexEndpointFlipDomain O,
      let w := affineParameterInverse (O 0 : ℂ) (z, complexCenteredEndpointMap O z)
      w ∈ affineParameterDomain ∧
      w.1 = Complex.sqrt (complexSquaredRadius O z) ∧
      w.1 ≠ 0 ∧ w.1 ≠ 1 ∧
      affineParameterMap (O 0 : ℂ) w = (z, complexCenteredEndpointMap O z) := by
  constructor
  · intro z hz
    apply ((affine_parameter_analytic_homeomorph (O 0 : ℂ)).2.2.1 _ (mem_univ _)).comp
    exact analyticAt_id.prod ((complexEndpointFlip_isOpen_analytic O).2 z hz).neg
  · intro z hz
    have hsz : complexSquaredRadius O z ≠ 0 := Complex.slitPlane_ne_zero hz.1
    obtain ⟨w, hw, _⟩ := complex_endpoint_flip_signed_parameters O hO z hsz
    have hwdom : (w.1, (w.2 : ℂ)) ∈ affineParameterDomain := w.2.ne_zero
    have hwmap : affineParameterMap (O 0 : ℂ) (w.1, (w.2 : ℂ)) =
        (z, complexCenteredEndpointMap O z) := hw.2
    have hinv : affineParameterInverse (O 0 : ℂ) (z, complexCenteredEndpointMap O z) =
        (w.1, (w.2 : ℂ)) := by
      rw [← hwmap]
      exact ((affine_parameter_inverse (O 0 : ℂ)).1 _ hwdom).2
    dsimp only
    rw [hinv]
    refine ⟨hwdom, hw.1, ?_, ?_, hwmap⟩
    · intro h
      have hre := hz.2.1
      rw [← hw.1, h, Complex.zero_re] at hre
      exact lt_irrefl 0 hre
    · intro h
      have hre := hz.2.2
      rw [← hw.1, h, Complex.one_re] at hre
      exact lt_irrefl 1 hre

