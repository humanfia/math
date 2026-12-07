import Submission.P2M.Context_f71e8df4a80d4ae5af5a08da74fa0cc1
import Submission.Definitions.Def_Geometry_Equichordal_RawBoundaryTrajectories
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_affine_chart
import Mathlib.Logic.Function.Iterate
                                                                   
                                                                          
                                     

open Geometry.Equichordal Metric Set Topology

theorem _root_.P2M_Sol_7b867293abf64e368aa2d7cccb2d97ab.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D) :
    (∀ n (x : BoundaryAnchoredHistory D n) (i : Fin (n + 1)),
      T.phase (T.shift^[i.val] (⟦⟨n, x⟩⟧ :
        DirectLimit (BoundaryAnchoredHistory D) T.transition)) = anchoredHistoryPhase x i) ∧
    Function.Injective (fun x : DirectLimit (BoundaryAnchoredHistory D) T.transition =>
      fun n : ℕ => T.phase (T.shift^[n] x)) := by
  have hphase : ∀ n (x : BoundaryAnchoredHistory D n) (i : Fin (n + 1)),
      T.phase (T.shift^[i.val] (⟦⟨n, x⟩⟧ :
        DirectLimit (BoundaryAnchoredHistory D) T.transition)) = anchoredHistoryPhase x i := by
    intro n
    induction n with
    | zero =>
        intro x i
        have hi : i = 0 := Fin.ext (by omega)
        subst i
        exact T.phase_formula 0 x
    | succ n ih =>
        intro x i
        induction i using Fin.cases with
        | zero => exact T.phase_formula (n + 1) x
        | succ i =>
            rw [Fin.val_succ, Function.iterate_succ_apply, T.shift_formula]
            exact ih (anchoredHistoryDrop n x) i
  have hanchor : Function.Injective (boundaryHistoryAnchor D) := by
    intro z w h
    apply Subtype.ext
    apply D.B.Φs_injective
    · exact ball_subset_ball D.r_lt_pair.le z.property
    · exact ball_subset_ball D.r_lt_pair.le w.property
    exact (cartesian_projective_affine_chart (cfg.b : ℂ)).1.injective h
  refine ⟨hphase, ?_⟩
  intro x y h
  obtain ⟨n, a, b, rfl, rfl⟩ := DirectLimit.exists_eq_mk₂ T.transition x y
  have hab (i : Fin (n + 1)) : anchoredHistoryPhase a i = anchoredHistoryPhase b i := by
    rw [← hphase, ← hphase]
    exact congrFun h i.val
  have hparam : anchoredHistoryParameter a = anchoredHistoryParameter b := by
    apply hanchor
    exact a.property.symm.trans ((hab (Fin.last n)).trans b.property)
  have heq : a = b := by
    apply Subtype.ext
    apply Prod.ext hparam
    apply Subtype.ext
    exact funext hab
  rw [heq]

