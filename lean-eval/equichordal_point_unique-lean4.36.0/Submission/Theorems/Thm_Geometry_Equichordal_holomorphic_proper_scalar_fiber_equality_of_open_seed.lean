import Submission.P2M.Sol_2be42b4c57524f5eb350e0526b6a8602
import Mathlib.Geometry.Manifold.Complex
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Maps.Proper.Basic

open Set Topology Filter Function
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.holomorphic_proper_scalar_fiber_equality_of_open_seed
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y]
    (s : M → ℂ) (hs : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω s)
    (hs0 : ∀ x, s x ≠ 0)
    (hproper : IsProperMap (fun x => (⟨s x, hs0 x⟩ : {z : ℂ // z ≠ 0})))
    (hfinite : ∀ z, (s ⁻¹' {z}).Finite)
    (F : M → Y) (hF : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω F)
    (V : Set ℂ) (hV : IsOpen V) (hv : ∃ z ∈ V, z ≠ 0)
    (hseed : ∀ x y, s x ∈ V → s x = s y → F x = F y) :
    ∀ x y, s x = s y → F x = F y := by
  first
    | (revert M E Y s hs hs0 hproper hfinite F hF V hV hv hseed; exact @_root_.P2M_Sol_2be42b4c57524f5eb350e0526b6a8602.solution)
    | (revert M E Y s hs hs0 hproper hfinite F hF V hV hv hseed; exact no_implicit_lambda% _root_.P2M_Sol_2be42b4c57524f5eb350e0526b6a8602.solution)
    | (revert M E Y s hs hs0 hproper hfinite F hF V hV hv hseed; exact _root_.P2M_Sol_2be42b4c57524f5eb350e0526b6a8602.solution)
    | (apply _root_.P2M_Sol_2be42b4c57524f5eb350e0526b6a8602.solution <;> assumption)
    | exact _root_.P2M_Sol_2be42b4c57524f5eb350e0526b6a8602.solution
    | (intros; apply _root_.P2M_Sol_2be42b4c57524f5eb350e0526b6a8602.solution <;> assumption)
