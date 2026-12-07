import Submission.P2M.Context_e9a3f13a411642e8ae953be3a98517d5
import Submission.Definitions.Def_Geometry_Equichordal_RawBoundaryTrajectories
import Submission.Theorems.Thm_Geometry_Equichordal_anchored_projective_history_zero_homeomorph
import Submission.Theorems.Thm_Geometry_Equichordal_anchored_projective_history_append_laws
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_affine_chart
import Mathlib.Logic.Function.Iterate
                                                                   
                                                                                    
                                                                                
                                                                          
                                     

open Geometry.Equichordal Metric Set Topology

theorem _root_.P2M_Sol_7bc0bc096e1146d3a2e6fdf04253fd2e.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D) :
    let j := fun z : ball (0 : ℂ) D.r =>
      (⟦⟨0, anchoredHistoryZero (boundaryHistoryAnchor D) z⟩⟧ :
        DirectLimit (BoundaryAnchoredHistory D) T.transition)
    IsOpenEmbedding j ∧
      (∀ z, T.shift (j z) = j (boundaryHistoryScale D z)) ∧
      (∀ n k (x : BoundaryAnchoredHistory D n),
        T.shift^[n + k] ⟦⟨n, x⟩⟧ =
          j ((boundaryHistoryScale D)^[k] (anchoredHistoryParameter x))) ∧
      ∀ k (z : ball (0 : ℂ) D.r),
        ((boundaryHistoryScale D)^[k] z).val = (D.B.μ : ℂ)^k * z.val := by
  classical
  dsimp only
  let X := DirectLimit (BoundaryAnchoredHistory D) T.transition
  let q : ∀ n, BoundaryAnchoredHistory D n → X := fun n x => ⟦⟨n, x⟩⟧
  let j : ball (0 : ℂ) D.r → X :=
    fun z => q 0 (anchoredHistoryZero (boundaryHistoryAnchor D) z)
  have hΦ : Continuous (fun z : ball (0 : ℂ) D.r => D.B.Φs z.val) :=
    continuousOn_iff_continuous_domRestrict.mp
      (D.B.Φs_analytic.continuousOn.mono (ball_subset_ball D.r_lt_pair.le))
  have hφ : Continuous (boundaryHistoryAnchor D) :=
    (cartesian_projective_affine_chart (cfg.b : ℂ)).1.continuous.comp hΦ
  obtain ⟨e, he, hei⟩ := anchored_projective_history_zero_homeomorph
    (cfg.b : ℂ) (boundaryHistoryAnchor D) hφ
  have hzero (x : BoundaryAnchoredHistory D 0) :
      anchoredHistoryZero (boundaryHistoryAnchor D) (anchoredHistoryParameter x) = x := by
    rw [← hei x, ← he]
    exact e.apply_symm_apply x
  have hj : IsOpenEmbedding j := by
    have heq : j = q 0 ∘ e := by
      funext z
      exact congrArg (q 0) (he z).symm
    rw [heq]
    exact (T.stage_open 0).comp e.isOpenEmbedding
  have happ (n : ℕ) (x : BoundaryAnchoredHistory D n) :
      T.transition n (n + 1) (Nat.le_succ n) x =
        anchoredHistoryAppend (boundaryHistoryScale D) T.anchor_arrow n x := by
    erw [T.transition_eq, Nat.leRecOn_succ']
  have hbase (z : ball (0 : ℂ) D.r) :
      T.shift (j z) = j (boundaryHistoryScale D z) := by
    change T.shift (⟦⟨0, anchoredHistoryZero (boundaryHistoryAnchor D) z⟩⟧ : X) = _
    erw [← DirectLimit.mk_apply (F := BoundaryAnchoredHistory D) (f := T.transition) 0 1
      (anchoredHistoryZero (boundaryHistoryAnchor D) z) (Nat.le_succ 0)]
    erw [T.shift_formula, happ]
    erw [(anchored_projective_history_append_laws (cfg.b : ℂ)
      (boundaryHistoryAnchor D) (boundaryHistoryScale D) T.anchor_arrow).2.1]
  have hremove : ∀ n (x : BoundaryAnchoredHistory D n),
      T.shift^[n] (q n x) = j (anchoredHistoryParameter x) := by
    intro n
    induction n with
    | zero =>
        intro x
        change q 0 x = q 0 (anchoredHistoryZero _ (anchoredHistoryParameter x))
        rw [hzero]
    | succ n ih =>
        intro x
        erw [Function.iterate_succ_apply, T.shift_formula]
        exact ih (anchoredHistoryDrop n x)
  have hbaseIter (k : ℕ) (z : ball (0 : ℂ) D.r) :
      T.shift^[k] (j z) = j ((boundaryHistoryScale D)^[k] z) := by
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [Function.iterate_succ_apply', ih, hbase, Function.iterate_succ_apply']
  refine ⟨hj, hbase, ?_, ?_⟩
  · intro n k x
    rw [Nat.add_comm n k, Function.iterate_add_apply]
    erw [hremove]
    exact hbaseIter k _
  · intro k z
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        change (D.B.μ : ℂ) * ((boundaryHistoryScale D)^[k] z).val = _
        rw [ih, pow_succ']
        exact (mul_assoc _ _ _).symm

