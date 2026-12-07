import Submission.P2M.Sol_173327e8a6664266ad0a7546b3a0871a
import Submission.Definitions.Def_Geometry_Equichordal_AffineCovering
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Covering.Basic

open Geometry.Equichordal Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.affine_target_covering_and_isotropic_fiber (b : ℂ) :
    IsCoveringMapOn (fun w : affineCartesianSet b => w.val.2)
      {q | affineDiscriminant (-b) q ≠ 0} ∧
    (∀ p q : ℂ × ℂ, affineDiscriminant (-b) q = 0 →
      (CartesianAffineRelation b p q ↔
        q = (-b, 0) ∧ (p.1 - b) ^ 2 + p.2 ^ 2 = 1)) := by
  first
    | (revert b; exact @_root_.P2M_Sol_173327e8a6664266ad0a7546b3a0871a.solution)
    | (revert b; exact no_implicit_lambda% _root_.P2M_Sol_173327e8a6664266ad0a7546b3a0871a.solution)
    | (revert b; exact _root_.P2M_Sol_173327e8a6664266ad0a7546b3a0871a.solution)
    | (apply _root_.P2M_Sol_173327e8a6664266ad0a7546b3a0871a.solution <;> assumption)
    | exact _root_.P2M_Sol_173327e8a6664266ad0a7546b3a0871a.solution
    | (intros; apply _root_.P2M_Sol_173327e8a6664266ad0a7546b3a0871a.solution <;> assumption)
