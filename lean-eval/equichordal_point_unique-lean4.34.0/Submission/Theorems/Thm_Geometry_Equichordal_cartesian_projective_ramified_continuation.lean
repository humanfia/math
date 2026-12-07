import Submission.P2M.Sol_87495c9b961a4e7886df1ee44f03fc87
import Submission.Definitions.Def_Geometry_Equichordal_AffineCovering
import Submission.Definitions.Def_Geometry_Equichordal_SignedCone
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Complex.Basic

open Geometry.Equichordal Filter Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.cartesian_projective_ramified_continuation (b a : ℂ) (P : ℂ → Fin 3 → ℂ)
    (hP : AnalyticAt ℂ P a) (hP0 : P a ≠ 0)
    (hZ : analyticOrderAt (fun z => P z 2) a ≠ ⊤)
    (hD : analyticOrderAt (fun z => (P z 0 - b * P z 2) ^ 2 + (P z 1) ^ 2) a ≠ ⊤) :
    ∃ V : ℂ → Fin 3 → ℂ, AnalyticAt ℂ V 0 ∧ V 0 ≠ 0 ∧
      (∀ᶠ z in 𝓝 0, P (a + z ^ 2) ≠ 0 ∧ V z ≠ 0 ∧
        CartesianHomogeneousEquationsOn b (P (a + z ^ 2)) (V z)) ∧
      ∀ᶠ z in 𝓝[≠] (0 : ℂ), P (a + z ^ 2) 2 ≠ 0 ∧ V z 2 ≠ 0 ∧
        CartesianAffineRelation b
          (P (a + z ^ 2) 0 / P (a + z ^ 2) 2,
            P (a + z ^ 2) 1 / P (a + z ^ 2) 2)
          (V z 0 / V z 2, V z 1 / V z 2) := by
  first
    | (revert b a P hP hP0 hZ hD; exact @_root_.P2M_Sol_87495c9b961a4e7886df1ee44f03fc87.solution)
    | (revert b a P hP hP0 hZ hD; exact no_implicit_lambda% _root_.P2M_Sol_87495c9b961a4e7886df1ee44f03fc87.solution)
    | (revert b a P hP hP0 hZ hD; exact _root_.P2M_Sol_87495c9b961a4e7886df1ee44f03fc87.solution)
    | (apply _root_.P2M_Sol_87495c9b961a4e7886df1ee44f03fc87.solution <;> assumption)
    | exact _root_.P2M_Sol_87495c9b961a4e7886df1ee44f03fc87.solution
    | (intros; apply _root_.P2M_Sol_87495c9b961a4e7886df1ee44f03fc87.solution <;> assumption)
