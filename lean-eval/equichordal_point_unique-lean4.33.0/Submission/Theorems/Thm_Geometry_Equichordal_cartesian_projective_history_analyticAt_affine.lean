import Submission.P2M.Sol_9cf9eedcd2c84bf2ad6a19aab09873ad
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCartesian
import Submission.Definitions.Def_Geometry_Equichordal_AffineCovering
import Mathlib.Analysis.Analytic.Basic

open Geometry.Equichordal Set Topology Filter
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.cartesian_projective_history_analyticAt_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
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
  first
    | (revert E b n H x p q hH hp hD hq hterminal hrel; exact @_root_.P2M_Sol_9cf9eedcd2c84bf2ad6a19aab09873ad.solution)
    | (revert E b n H x p q hH hp hD hq hterminal hrel; exact no_implicit_lambda% _root_.P2M_Sol_9cf9eedcd2c84bf2ad6a19aab09873ad.solution)
    | (revert E b n H x p q hH hp hD hq hterminal hrel; exact _root_.P2M_Sol_9cf9eedcd2c84bf2ad6a19aab09873ad.solution)
    | (apply _root_.P2M_Sol_9cf9eedcd2c84bf2ad6a19aab09873ad.solution <;> assumption)
    | exact _root_.P2M_Sol_9cf9eedcd2c84bf2ad6a19aab09873ad.solution
    | (intros; apply _root_.P2M_Sol_9cf9eedcd2c84bf2ad6a19aab09873ad.solution <;> assumption)
