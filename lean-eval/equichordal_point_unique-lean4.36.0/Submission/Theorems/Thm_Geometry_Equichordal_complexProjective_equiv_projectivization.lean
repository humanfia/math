import Submission.P2M.Sol_9ce99be8b6aa4723b3e00b2bd1944ed6
import Submission.Definitions.Def_Geometry_Equichordal_ComplexProjective
import Mathlib.LinearAlgebra.Projectivization.Basic

open Geometry.Equichordal
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.complexProjective_equiv_projectivization (n : ℕ) :
    ∃! e : CP n ≃ Projectivization ℂ (Fin (n+1) → ℂ),
      ∀ v : Fin (n+1) → ℂ, ∀ hv : v ≠ 0,
        e (projectivizeVector n v hv) = Projectivization.mk ℂ v hv := by
  first
    | (revert n; exact @_root_.P2M_Sol_9ce99be8b6aa4723b3e00b2bd1944ed6.solution)
    | (revert n; exact no_implicit_lambda% _root_.P2M_Sol_9ce99be8b6aa4723b3e00b2bd1944ed6.solution)
    | (revert n; exact _root_.P2M_Sol_9ce99be8b6aa4723b3e00b2bd1944ed6.solution)
    | (apply _root_.P2M_Sol_9ce99be8b6aa4723b3e00b2bd1944ed6.solution <;> assumption)
    | exact _root_.P2M_Sol_9ce99be8b6aa4723b3e00b2bd1944ed6.solution
    | (intros; apply _root_.P2M_Sol_9ce99be8b6aa4723b3e00b2bd1944ed6.solution <;> assumption)
