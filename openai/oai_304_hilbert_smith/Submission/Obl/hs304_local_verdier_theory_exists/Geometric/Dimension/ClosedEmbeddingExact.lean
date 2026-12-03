-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/Dimension/ClosedEmbeddingExact.lean.
-- Original source attributions are retained below.
import Mathlib
import Submission.Obl.hs304_open_core_image_duality.AmbientSupport.PullbackStalks
import Submission.Obl.hs304_open_core_image_duality.AmbientSupport.PushforwardSupport

/-!
# Exact direct image for a closed embedding

On the image, stalks are the original stalks. Away from the image, they
vanish. This identifies cohomology of a closed subspace with the cohomology
of its sheaf direct image in any ambient space.
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite
open Submission.Lib.HS304SheafCharacters
open Submission.Obl.hs304_open_core_image_duality.AmbientSupport

noncomputable section

variable {K : Type} [Field K] {X Y : TopCat.{0}}

/-- Along an inducing map, the actual direct-image stalk comparison is
natural in the sheaf. -/
def inducingPushStalkIso (f : X ⟶ Y) (hf : IsInducing f) (x : X) :
    TopCat.Sheaf.pushforward (ModuleCat.{0} K) f ⋙ sheafStalk (K := K) (f x) ≅
      sheafStalk (K := K) x :=
  NatIso.ofComponents (fun F => by
    letI := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
      (ModuleCat.{0} K) hf F.obj x
    exact asIso (TopCat.Presheaf.stalkPushforward (ModuleCat.{0} K) f F.obj x)) (by
    intro F G a
    exact stalkPushforward_naturality f a.hom x)

/-- Actual direct image along a closed embedding is exact. -/
theorem closedEmbeddingPushforward_exact (f : X ⟶ Y) (hf : IsClosedEmbedding f) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).PreservesHomology := by
  letI : (TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).Additive := ⟨rfl⟩
  apply Functor.preservesHomology_of_map_exact
  intro S hS
  rw [TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
  intro y
  by_cases hy : y ∈ Set.range f
  · obtain ⟨x, rfl⟩ := hy
    let e := inducingPushStalkIso (K := K) f hf.isInducing x
    let ei : (S.map (TopCat.Sheaf.pushforward (ModuleCat.{0} K) f)).map
        (sheafStalk (K := K) (f x)) ≅ S.map (sheafStalk (K := K) x) :=
      ShortComplex.isoMk (e.app S.X₁) (e.app S.X₂) (e.app S.X₃)
        (e.hom.naturality S.f).symm (e.hom.naturality S.g).symm
    exact ShortComplex.exact_of_iso ei.symm (hS.map (sheafStalk (K := K) x))
  · exact ShortComplex.exact_of_isZero_X₂ _
      (pushforward_stalk_isZero_of_not_mem_range f hf.isClosed_range S.X₂ y hy)

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension
