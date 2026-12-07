import Mathlib
import ChallengeDeps
import Submission.Obl.dsol_gen_free_resolution
import Submission.Obl.dsol_gen_bounded_above
import Submission.Obl.dsol_gen_from_bounded_above

open CategoryTheory Limits

namespace Submission.Obl.dsol_d1_ambient_derived_generation

/-- Assemble the three generation steps once the single functor preserves coproducts. -/
lemma assembly
    (hSingle : ∀ J : Type, PreservesColimitsOfShape (Discrete J)
      (DerivedCategory.singleFunctor LightCondAb 0))
    (P : ObjectProperty LightCondensed.Solid.DLightCondAb)
    (hIso : P.IsClosedUnderIsomorphisms) (hTri : P.IsTriangulated)
    (hSums : ∀ J : Type, P.IsClosedUnderColimitsOfShape (Discrete J))
    (hFree : ∀ S : LightProfinite.{0},
      P ((DerivedCategory.singleFunctor LightCondAb 0).obj ((LightCondensed.free ℤ).obj S.toCondensed))) :
    P = ⊤ := by
  have : P.IsClosedUnderIsomorphisms := hIso
  have hHeart (M : LightCondAb) : P ((DerivedCategory.singleFunctor LightCondAb 0).obj M) := by
    obtain ⟨K, hK, ⟨e⟩, hTerms⟩ := Submission.dsol_gen_free_resolution M
    apply P.prop_of_iso e
    apply Submission.dsol_gen_bounded_above P hIso hTri hSums K 0 hK
    intro n
    obtain ⟨J, S, ι, ⟨hc⟩⟩ := hTerms n
    have : P.IsClosedUnderColimitsOfShape (Discrete J) := hSums J
    have : PreservesColimitsOfShape (Discrete J)
        (DerivedCategory.singleFunctor LightCondAb 0) := hSingle J
    exact P.prop_of_isColimit (isColimitOfPreserves
      (DerivedCategory.singleFunctor LightCondAb 0) hc) (fun j ↦ hFree (S j.as))
  apply Submission.dsol_gen_from_bounded_above P hIso hTri hSums
  intro K b hK
  exact Submission.dsol_gen_bounded_above P hIso hTri hSums K b hK (fun n ↦ hHeart (K.X n))

end Submission.Obl.dsol_d1_ambient_derived_generation
