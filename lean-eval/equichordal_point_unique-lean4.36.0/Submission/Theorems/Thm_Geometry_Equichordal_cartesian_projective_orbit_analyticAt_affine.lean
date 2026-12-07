import Submission.P2M.Sol_6ef6c49096214ee3ae7ac243196c57e8
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCartesian
import Submission.Definitions.Def_Geometry_Equichordal_AffineCovering
import Mathlib.Analysis.Analytic.Basic

open Geometry.Equichordal Set Topology Filter
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.cartesian_projective_orbit_analyticAt_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (b : ℂ) (H : ℕ → E → CP2) (x : E) (p : ℕ → ℂ × ℂ)
    (hH : ∀ k, ContinuousAt (H k) x)
    (hp : ∀ k, H k x = affineToCP2 (p k))
    (hsource : ∀ k, affineDiscriminant b (p k) ≠ 0)
    (hrel : ∀ k, ∀ᶠ y in 𝓝 x, CartesianProjectiveRelation b (H k y) (H (k + 1) y))
    (n : ℕ) (q : E → ℂ × ℂ) (hq : AnalyticAt ℂ q x)
    (hterminal : ∀ᶠ y in 𝓝 x, H n y = affineToCP2 (q y))
    (htarget : ∀ i : Fin n, affineDiscriminant (-b) (p i.succ.val) ≠ 0) :
    ∃ P : ℕ → E → ℂ × ℂ,
      (∀ k, AnalyticAt ℂ (P k) x) ∧ (∀ k, P k x = p k) ∧
      ∀ k, ∀ᶠ y in 𝓝 x, affineToCP2 (P k y) = H k y := by
  first
    | (revert E b H x p hH hp hsource hrel n q hq hterminal htarget; exact @_root_.P2M_Sol_6ef6c49096214ee3ae7ac243196c57e8.solution)
    | (revert E b H x p hH hp hsource hrel n q hq hterminal htarget; exact no_implicit_lambda% _root_.P2M_Sol_6ef6c49096214ee3ae7ac243196c57e8.solution)
    | (revert E b H x p hH hp hsource hrel n q hq hterminal htarget; exact _root_.P2M_Sol_6ef6c49096214ee3ae7ac243196c57e8.solution)
    | (apply _root_.P2M_Sol_6ef6c49096214ee3ae7ac243196c57e8.solution <;> assumption)
    | exact _root_.P2M_Sol_6ef6c49096214ee3ae7ac243196c57e8.solution
    | (intros; apply _root_.P2M_Sol_6ef6c49096214ee3ae7ac243196c57e8.solution <;> assumption)
