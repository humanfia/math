import Submission.P2M.Sol_7287db3ddcfb4b779e06266a0ce5f251
import Mathlib.Geometry.Manifold.Complex
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Connected.CardComponents
import Mathlib.Analysis.Complex.Convex

open Filter Set
open scoped Topology Manifold
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.proper_holomorphic_punctured_plane_finite_components {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ, ℂ) 1 M] [Nonempty M]
    (s : M → ℂ) (hs : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) s)
    (hs0 : ∀ x, s x ≠ 0)
    (hnonconst : ∀ x, ¬ ∀ᶠ y in 𝓝 x, s y = s x)
    (hproper : IsProperMap (fun x => (⟨s x, hs0 x⟩ : {z : ℂ // z ≠ 0}))) :
    range s = {0}ᶜ ∧ IsOpenMap s ∧
      (∀ z : ℂ, (s ⁻¹' {z}).Finite) ∧ Finite (ConnectedComponents M) := by
  first
    | (revert M s hs hs0 hnonconst hproper; exact @_root_.P2M_Sol_7287db3ddcfb4b779e06266a0ce5f251.solution)
    | (revert M s hs hs0 hnonconst hproper; exact no_implicit_lambda% _root_.P2M_Sol_7287db3ddcfb4b779e06266a0ce5f251.solution)
    | (revert M s hs hs0 hnonconst hproper; exact _root_.P2M_Sol_7287db3ddcfb4b779e06266a0ce5f251.solution)
    | (apply _root_.P2M_Sol_7287db3ddcfb4b779e06266a0ce5f251.solution <;> assumption)
    | exact _root_.P2M_Sol_7287db3ddcfb4b779e06266a0ce5f251.solution
    | (intros; apply _root_.P2M_Sol_7287db3ddcfb4b779e06266a0ce5f251.solution <;> assumption)
