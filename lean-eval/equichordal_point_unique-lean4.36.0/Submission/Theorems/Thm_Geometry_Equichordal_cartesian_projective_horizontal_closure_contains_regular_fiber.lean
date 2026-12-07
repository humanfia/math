import Submission.P2M.Sol_cb9b82d6aaf1429f99a88a21587cbcc4
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCartesian
import Submission.Definitions.Def_Geometry_Equichordal_AffineCovering

open Geometry.Equichordal Set Filter Topology Function
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.cartesian_projective_horizontal_closure_contains_regular_fiber {M : Type*} [TopologicalSpace M]
    (b : ℂ) (P : M → Fin 3 → ℂ) (s : M → CP2) (hs : Continuous s)
    (hsource : ∀ x (h : P x ≠ 0), s x = projectivizeVector 2 (P x) h)
    (x : M) (hheight : ¬ ∀ᶠ y in 𝓝 x, P y 2 = 0)
    (q : CP2)
    (hregular : ∃ v : ℂ × ℂ, s x = affineToCP2 v ∧ affineDiscriminant b v ≠ 0)
    (hrel : CartesianProjectiveRelation b (s x) q) :
    (x, q) ∈ closure {v : M × CP2 |
      P v.1 2 ≠ 0 ∧ (P v.1 0 - b * P v.1 2) ^ 2 + P v.1 1 ^ 2 ≠ 0 ∧
        CartesianProjectiveRelation b (s v.1) v.2} := by
  first
    | (revert M b P s hs hsource x hheight q hregular hrel; exact @_root_.P2M_Sol_cb9b82d6aaf1429f99a88a21587cbcc4.solution)
    | (revert M b P s hs hsource x hheight q hregular hrel; exact no_implicit_lambda% _root_.P2M_Sol_cb9b82d6aaf1429f99a88a21587cbcc4.solution)
    | (revert M b P s hs hsource x hheight q hregular hrel; exact _root_.P2M_Sol_cb9b82d6aaf1429f99a88a21587cbcc4.solution)
    | (apply _root_.P2M_Sol_cb9b82d6aaf1429f99a88a21587cbcc4.solution <;> assumption)
    | exact _root_.P2M_Sol_cb9b82d6aaf1429f99a88a21587cbcc4.solution
    | (intros; apply _root_.P2M_Sol_cb9b82d6aaf1429f99a88a21587cbcc4.solution <;> assumption)
