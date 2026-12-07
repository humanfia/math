import Submission.P2M.Context_286d40996aee4e09b76f956bda71148e
import Submission.Definitions.Def_Geometry_Equichordal_CenteredEndpointMap
import Submission.Theorems.Thm_Geometry_Equichordal_complexEndpointFlip_neg_equivariance
import Submission.Theorems.Thm_Geometry_Equichordal_complexEndpointFlip_mapsTo_involutive
                                                               
                                                                             
                                                                              

open LeanEval.Geometry.Equichordal Geometry.Equichordal Set Metric

theorem _root_.P2M_Sol_30f855a2aa304abeafab6bc237a067db.solution {O : Plane} {Φ : ℂ → AffinePoint} {μ : ℂ} {r : ℝ}
    (hanalytic : AnalyticOnNhd ℂ Φ (ball 0 r))
    (hinjective : InjOn Φ (ball 0 r))
    (hsource : MapsTo Φ (ball 0 r) (complexEndpointFlipDomain O))
    (hstable : ∀ z ∈ ball (0 : ℂ) r,
      complexCenteredEndpointMap O (Φ z) = Φ (μ * z)) :
    let Ψ : ℂ → AffinePoint := fun z => -Φ (-z)
    AnalyticOnNhd ℂ Ψ (ball 0 r) ∧ InjOn Ψ (ball 0 r) ∧
      MapsTo Ψ (ball 0 r) (complexEndpointFlipDomain (-O)) ∧
      (∀ z ∈ ball (0 : ℂ) r, Ψ (μ * z) = complexEndpointFlip O (Φ (-z))) ∧
      MapsTo (fun z => Ψ (μ * z)) (ball 0 r) (complexEndpointFlipDomain O) ∧
      (∀ z ∈ ball (0 : ℂ) r, complexCenteredEndpointMap O (Ψ (μ * z)) = Ψ z) := by
  dsimp only
  have hneg {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) : -z ∈ ball (0 : ℂ) r := by
    simpa only [mem_ball, dist_zero_right, norm_neg] using hz
  have hscaled (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) :
      -Φ (-(μ * z)) = complexEndpointFlip O (Φ (-z)) := by
    have h := hstable (-z) (hneg hz)
    change -complexEndpointFlip O (Φ (-z)) = Φ (μ * -z) at h
    rw [mul_neg] at h
    simpa only [neg_neg] using (congrArg (fun w : AffinePoint => -w) h).symm
  obtain ⟨hmaps, hinv⟩ := complexEndpointFlip_mapsTo_involutive O
  refine ⟨?_, ?_, ?_, hscaled, ?_, ?_⟩
  · intro z hz
    exact ((hanalytic (-z) (hneg hz)).comp
      (by fun_prop : AnalyticAt ℂ (fun z : ℂ => -z) z)).neg
  · intro x hx y hy heq
    exact neg_injective (hinjective (hneg hx) (hneg hy) (neg_injective heq))
  · intro z hz
    exact (complexEndpointFlip_neg_equivariance O (Φ (-z))).2.2.mpr
      (hsource (hneg hz))
  · intro z hz
    change -Φ (-(μ * z)) ∈ complexEndpointFlipDomain O
    rw [hscaled z hz]
    exact hmaps (hsource (hneg hz))
  · intro z hz
    rw [hscaled z hz]
    change -complexEndpointFlip O (complexEndpointFlip O (Φ (-z))) = -Φ (-z)
    rw [hinv _ (hsource (hneg hz))]

