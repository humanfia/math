import Submission.P2M.Context_000691d1cb9647baba37669623c7a964
import Submission.Theorems.Thm_Geometry_Equichordal_complex_endpoint_flip_signed_parameters
import Submission.Theorems.Thm_Geometry_Equichordal_complexEndpointFlip_real_compatibility
                                                                                
                                                                               

open LeanEval.Geometry.Equichordal Geometry.Equichordal

private theorem squared_radius_real (O p : Plane) :
    complexSquaredRadius O (complexifyPoint p) = (‖p-O‖ : ℂ)^2 := by
  calc
    complexSquaredRadius O (complexifyPoint p) =
        Complex.ofReal (((p-O) 0)^2 + ((p-O) 1)^2) := by
      dsimp only [complexSquaredRadius, complexifyPoint, Prod.fst, Prod.snd]
      simp only [PiLp.sub_apply]
      push_cast
      ring
    _ = Complex.ofReal (∑ i, ((p-O) i)^2) := by rw [Fin.sum_univ_two]
    _ = Complex.ofReal (‖p-O‖^2) := by rw [EuclideanSpace.real_norm_sq_eq]
    _ = (‖p-O‖ : ℂ)^2 := by push_cast; rfl

theorem _root_.P2M_Sol_a573157166b84b61847cf0d9568a2287.solution (O X : Plane) (hO : O 1 = 0) (hX : X ∈ flipDomain O) :
    ∃! w : ℂ × ℂˣ,
      w.1 = (‖X-O‖ : ℂ) ∧
      affineRelationParam (O 0 : ℂ) w =
        (complexifyPoint X, complexifyPoint (-endpointFlip O X)) := by
  have hcompat := complexEndpointFlip_real_compatibility hX
  have hq : complexSquaredRadius O (complexifyPoint X) ≠ 0 :=
    Complex.slitPlane_ne_zero hcompat.1.1
  have hs : Complex.sqrt (complexSquaredRadius O (complexifyPoint X)) =
      (‖X-O‖ : ℂ) := by
    rw [squared_radius_real, Complex.sqrt]
    exact Complex.sq_cpow_two_inv (by exact_mod_cast hX.1)
  have hneg (p : Plane) : -complexifyPoint p = complexifyPoint (-p) := by
    apply Prod.ext <;> simp [complexifyPoint]
  have h := complex_endpoint_flip_signed_parameters O hO (complexifyPoint X) hq
  simpa only [hs, hcompat.2, hneg] using h

