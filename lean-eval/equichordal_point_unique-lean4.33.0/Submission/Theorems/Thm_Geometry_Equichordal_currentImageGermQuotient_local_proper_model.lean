import Submission.P2M.Sol_c07d6092f00e4629a0616d3845b05d19
import Submission.Definitions.Def_Geometry_Equichordal_CurrentImageGermQuotient
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Bases

open Geometry.Equichordal Topology Filter Set TopologicalSpace
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.currentImageGermQuotient_local_proper_model {X Y E : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y]
    (f : X → Y) (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω f)
    (hn : ∀ x, ¬ ∀ᶠ z in 𝓝 x, f z = f x)
    (U : Opens X) (V : Opens Y) (hUV : MapsTo f U V)
    (hproper : IsProperMap (fun x : U => (⟨f x.val, hUV x.property⟩ : V)))
    (himage : f '' (U : Set X) = range f ∩ (V : Set Y)) :
    currentImageGermQuotientMap f '' (U : Set X) =
        currentImageGermProjection f ⁻¹' (V : Set Y) ∧
      IsProperMap ((V : Set Y).restrictPreimage (currentImageGermProjection f)) := by
  first
    | (revert X Y E f hf hn U V hUV hproper himage; exact @_root_.P2M_Sol_c07d6092f00e4629a0616d3845b05d19.solution)
    | (revert X Y E f hf hn U V hUV hproper himage; exact no_implicit_lambda% _root_.P2M_Sol_c07d6092f00e4629a0616d3845b05d19.solution)
    | (revert X Y E f hf hn U V hUV hproper himage; exact _root_.P2M_Sol_c07d6092f00e4629a0616d3845b05d19.solution)
    | (apply _root_.P2M_Sol_c07d6092f00e4629a0616d3845b05d19.solution <;> assumption)
    | exact _root_.P2M_Sol_c07d6092f00e4629a0616d3845b05d19.solution
    | (intros; apply _root_.P2M_Sol_c07d6092f00e4629a0616d3845b05d19.solution <;> assumption)
