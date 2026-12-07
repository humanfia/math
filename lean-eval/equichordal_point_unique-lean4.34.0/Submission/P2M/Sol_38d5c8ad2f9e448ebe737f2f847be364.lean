import Submission.P2M.Context_2cd25e11eb224aecb33a429ecc4c4e25
import Submission.Definitions.Def_Geometry_Equichordal_RawBoundaryTrajectories
import Mathlib.Tactic
                                                                   
                     

open Geometry.Equichordal Set Metric Function

private theorem delete_last (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D) (n : ℕ)
    (H : BoundaryAnchoredHistory D (n + 1)) (z : ball (0 : ℂ) D.r)
    (hp : anchoredHistoryParameter H = boundaryHistoryScale D z)
    (ht : anchoredHistoryPhase H (Fin.last n).castSucc = boundaryHistoryAnchor D z) :
    ∃ G : BoundaryAnchoredHistory D n,
      anchoredHistoryParameter G = z ∧
      (∀ i, anchoredHistoryPhase G i = anchoredHistoryPhase H i.castSucc) ∧
      (⟦⟨n + 1, H⟩⟧ : DirectLimit (BoundaryAnchoredHistory D) T.transition) = ⟦⟨n, G⟩⟧ := by
  let G : BoundaryAnchoredHistory D n :=
    ⟨(z, ⟨fun i => anchoredHistoryPhase H i.castSucc,
      fun i => by simpa only [anchoredHistoryPhase, Fin.castSucc_succ] using H.val.2.property i.castSucc⟩), ht⟩
  have he : anchoredHistoryAppend (boundaryHistoryScale D) T.anchor_arrow n G = H := by
    apply Subtype.ext
    apply Prod.ext
    · exact hp.symm
    · apply Subtype.ext
      funext i
      induction i using Fin.lastCases with
      | last =>
        dsimp only [anchoredHistoryAppend]
        rw [Fin.snoc_last, H.property]
        exact congrArg (boundaryHistoryAnchor D) hp.symm
      | cast i => simp [anchoredHistoryAppend, G, anchoredHistoryPhase]
  refine ⟨G, rfl, fun _ => rfl, ?_⟩
  have ht' : T.transition n (n + 1) (Nat.le_succ n) G = H := by
    rw [T.transition_eq]
    exact (Nat.leRecOn_succ'
      (C := fun j => AnchoredProjectiveHistory (cfg.b : ℂ) (boundaryHistoryAnchor D) j)
      (h := Nat.le_succ n)
      (next := fun {j} => anchoredHistoryAppend (boundaryHistoryScale D) T.anchor_arrow j) G).trans he
  rw [← ht']
  exact DirectLimit.mk_apply n (n + 1) G (Nat.le_succ n)

theorem _root_.P2M_Sol_38d5c8ad2f9e448ebe737f2f847be364.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D) (n k : ℕ)
    (H : BoundaryAnchoredHistory D (n + k)) (z : ball (0 : ℂ) D.r)
    (hp : anchoredHistoryParameter H = (boundaryHistoryScale D)^[k] z)
    (ht : ∀ i : Fin (k + 1), anchoredHistoryPhase H ⟨n + i.val, by omega⟩ =
      boundaryHistoryAnchor D ((boundaryHistoryScale D)^[i.val] z)) :
    ∃ G : BoundaryAnchoredHistory D n,
      anchoredHistoryParameter G = z ∧
      (∀ i : Fin (n + 1), anchoredHistoryPhase G i =
        anchoredHistoryPhase H ⟨i.val, by omega⟩) ∧
      (⟦⟨n + k, H⟩⟧ : DirectLimit (BoundaryAnchoredHistory D) T.transition) = ⟦⟨n, G⟩⟧ := by
  induction k with
  | zero => exact ⟨H, hp, fun _ => rfl, rfl⟩
  | succ k ih =>
    obtain ⟨H', hp', hi', he'⟩ := delete_last cfg D T (n + k) H
      ((boundaryHistoryScale D)^[k] z)
      (by simpa only [Function.iterate_succ_apply'] using hp)
      (by convert ht (Fin.last k).castSucc using 1 <;> rfl)
    obtain ⟨G, hG, hiG, heG⟩ := ih H' hp' (by
      intro i
      rw [hi']
      exact ht i.castSucc)
    refine ⟨G, hG, ?_, he'.trans heG⟩
    intro i
    rw [hiG, hi']
    rfl

