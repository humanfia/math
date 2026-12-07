import Submission.P2M.Sol_d0ba33b124c34d209040a4e8bed701f4
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryFanData
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCartesian
import Submission.Definitions.Def_Geometry_Equichordal_FanWordCore

open Geometry.Equichordal Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundaryFanData_projective_history_product_lower_bound (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (R : ℝ) (hR : 0 < R) :
    let Ψ := fanWordCurve (cfg.b : ℂ) D.B.μ (boundaryFanSeed D.B)
    let Φ := fun (w : List Bool) (z : ℂ) =>
      semiProjectivePoint (cfg.b : ℂ) (Ψ w z).1 (Ψ w z).2
    ∃ r : ℝ, 0 < r ∧ r < R ∧ r < D.r ∧
      ∀ (N : ℕ) (u v : List Bool) (z t : ℂ)
        (H : CartesianProjectiveHistory (cfg.b : ℂ) N),
        ‖z‖ < r → ‖t‖ < r →
        H.val 0 = affineToCP2 (-Φ u z) →
        H.val (Fin.last N) = affineToCP2 (Φ v t) →
        D.B.μ * r ^ 2 ≤ ‖z * t / (D.B.μ : ℂ) ^ N‖ := by
  first
    | (revert cfg D R hR; exact @_root_.P2M_Sol_d0ba33b124c34d209040a4e8bed701f4.solution)
    | (revert cfg D R hR; exact no_implicit_lambda% _root_.P2M_Sol_d0ba33b124c34d209040a4e8bed701f4.solution)
    | (revert cfg D R hR; exact _root_.P2M_Sol_d0ba33b124c34d209040a4e8bed701f4.solution)
    | (apply _root_.P2M_Sol_d0ba33b124c34d209040a4e8bed701f4.solution <;> assumption)
    | exact _root_.P2M_Sol_d0ba33b124c34d209040a4e8bed701f4.solution
    | (intros; apply _root_.P2M_Sol_d0ba33b124c34d209040a4e8bed701f4.solution <;> assumption)
