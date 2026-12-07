import Submission.P2M.Sol_bac0fd0952e540d1b50451ca806eb47a
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCartesian
import Mathlib.Geometry.Manifold.Complex
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

open Geometry.Equichordal Filter Set Topology
open scoped Manifold
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.homogeneous_no_zero_germ_of_affine_fiber_avoidance {M B : Type*}
    [TopologicalSpace M] [TopologicalSpace B] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ, ℂ) 1 M] [PreconnectedSpace B]
    (q : M → B) (hclosed : IsClosedMap q) (hopen : IsOpenMap q)
    (P : M → Fin 3 → ℂ) (s : M → CP2) (hs : Continuous s)
    (hsource : ∀ x (h : P x ≠ 0), s x = projectivizeVector 2 (P x) h)
    (hheight : ∀ x, ¬ ∀ᶠ y in 𝓝 x, P y 2 = 0)
    (F : ℂ × ℂ → ℂ) (hF : Continuous F) (G : (Fin 3 → ℂ) → ℂ)
    (d : ℕ)
    (hhom : ∀ v, v 2 ≠ 0 → G v = v 2 ^ d * F (v 0 / v 2, v 1 / v 2))
    (hG : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun x => G (P x)))
    (b : B) (havoid : ∀ x, q x = b → ∃ p : ℂ × ℂ,
      s x = affineToCP2 p ∧ F p ≠ 0) :
    ∀ x, ¬ ∀ᶠ y in 𝓝 x, G (P y) = 0 := by
  first
    | (revert M B q hclosed hopen P s hs hsource hheight F hF G d hhom hG b havoid; exact @_root_.P2M_Sol_bac0fd0952e540d1b50451ca806eb47a.solution)
    | (revert M B q hclosed hopen P s hs hsource hheight F hF G d hhom hG b havoid; exact no_implicit_lambda% _root_.P2M_Sol_bac0fd0952e540d1b50451ca806eb47a.solution)
    | (revert M B q hclosed hopen P s hs hsource hheight F hF G d hhom hG b havoid; exact _root_.P2M_Sol_bac0fd0952e540d1b50451ca806eb47a.solution)
    | (apply _root_.P2M_Sol_bac0fd0952e540d1b50451ca806eb47a.solution <;> assumption)
    | exact _root_.P2M_Sol_bac0fd0952e540d1b50451ca806eb47a.solution
    | (intros; apply _root_.P2M_Sol_bac0fd0952e540d1b50451ca806eb47a.solution <;> assumption)
