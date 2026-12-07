import Submission.P2M.Context_96adf5f3d885495fabe1f64d8b1f959c
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic
                                       
                                          
                     

open Metric Set Filter Topology

theorem _root_.P2M_Sol_451a086c6757409bb3274a0e8a7a6f8b.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f g : ℂ → E) (R M : ℝ) (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball 0 R))
    (hg : DifferentiableOn ℂ g (ball 0 R))
    (hzero : f 0 = g 0) (v : E)
    (hdf : HasDerivAt f v 0) (hdg : HasDerivAt g v 0)
    (hbound : ∀ z ∈ ball (0 : ℂ) R, ‖f z - g z‖ ≤ M) :
    ∀ z ∈ ball (0 : ℂ) R, ‖f z - g z‖ ≤ (M / R ^ 2) * ‖z‖ ^ 2 := by
  let h : ℂ → E := fun z => f z - g z
  have h0 : h 0 = 0 := by simp [h, hzero]
  have hd : HasDerivAt h 0 0 := by
    convert hdf.sub hdg using 1 <;> simp [h, Pi.sub_def]
  have hsmall : (fun z => h z - h 0) =o[𝓝 0] (fun z : ℂ => ‖z - 0‖ ^ 1) := by
    simpa using hd.isLittleO.norm_right
  have hmaps : MapsTo h (ball 0 R) (closedBall (h 0) M) := by
    intro z hz
    simpa [h0, h, mem_closedBall, dist_zero_right] using hbound z hz
  intro z hz
  have he := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO
    (hf.sub hg) hmaps hsmall hz
  simpa [h0, h, div_pow, mul_pow, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
    using he

