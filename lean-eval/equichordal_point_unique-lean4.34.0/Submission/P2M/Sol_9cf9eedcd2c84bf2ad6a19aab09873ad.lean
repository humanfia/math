import Submission.P2M.Context_eec03ba802894093a542dc46987206f9
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_affine_continuous_lift_analyticAt
import Mathlib.Tactic.LinearCombination
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_affine_chart
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Basic
                                                                                    
                                       
                                                                          
                                   
                                                   

open Geometry.Equichordal Set Topology Filter

theorem _root_.P2M_Sol_9cf9eedcd2c84bf2ad6a19aab09873ad.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (b : ℂ) (n : ℕ) (H : Fin (n + 1) → E → CP2) (x : E)
    (p : Fin (n + 1) → ℂ × ℂ) (q : E → ℂ × ℂ)
    (hH : ∀ i, ContinuousAt (H i) x)
    (hp : ∀ i, H i x = affineToCP2 (p i))
    (hD : ∀ i : Fin n, affineDiscriminant (-b) (p i.succ) ≠ 0)
    (hq : AnalyticAt ℂ q x)
    (hterminal : ∀ᶠ y in 𝓝 x, H (Fin.last n) y = affineToCP2 (q y))
    (hrel : ∀ᶠ y in 𝓝 x, ∀ i : Fin n,
      CartesianProjectiveRelation b (H i.castSucc y) (H i.succ y)) :
    ∃ P : Fin (n + 1) → E → ℂ × ℂ,
      (∀ i, AnalyticAt ℂ (P i) x) ∧ (∀ i, P i x = p i) ∧
      ∀ᶠ y in 𝓝 x, ∀ i, affineToCP2 (P i y) = H i y := by
  obtain ⟨he, -, hchar⟩ := cartesian_projective_affine_chart b
  let e := he.toOpenPartialHomeomorph affineToCP2
  let P : Fin (n + 1) → E → ℂ × ℂ := fun i y => e.symm (H i y)
  have hm (i) : H i x ∈ e.target := by
    simpa only [e, IsOpenEmbedding.toOpenPartialHomeomorph_target] using
      (show H i x ∈ range affineToCP2 from ⟨p i, (hp i).symm⟩)
  have hPc (i) : ContinuousAt (P i) x :=
    (e.continuousOn_invFun.continuousAt (e.open_target.mem_nhds (hm i))).comp (hH i)
  have hP0 (i) : P i x = p i := by
    dsimp [P]
    rw [hp]
    exact he.toOpenPartialHomeomorph_left_inv
  have hPe (i) : ∀ᶠ y in 𝓝 x, affineToCP2 (P i y) = H i y := by
    filter_upwards [(hH i).eventually (e.open_target.mem_nhds (hm i))] with y hy
    exact e.right_inv hy
  have hPa (i) : AnalyticAt ℂ (P i) x := by
    induction i using Fin.reverseInduction with
    | last =>
        apply hq.congr
        filter_upwards [hPe (Fin.last n), hterminal] with y hy hty
        exact he.injective (hty.symm.trans hy.symm)
    | cast i ih =>
        apply cartesian_affine_continuous_lift_analyticAt (-b) (P i.succ)
          (P i.castSucc) x ih (hPc _) _ (by simpa only [hP0] using hD i)
        filter_upwards [hPe i.castSucc, hPe i.succ, hrel] with y hleft hright hy
        have hr : CartesianAffineRelation b (P i.castSucc y) (P i.succ y) :=
          (hchar _ _).mp (by rw [hleft, hright]; exact hy i)
        constructor
        · simpa only [add_comm] using hr.1
        · linear_combination -hr.2
  exact ⟨P, hPa, hP0, eventually_all.mpr hPe⟩

