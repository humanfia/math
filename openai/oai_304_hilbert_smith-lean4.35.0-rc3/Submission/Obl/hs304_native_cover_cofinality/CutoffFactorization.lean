-- Adapted from LOT tree oai_304_hilbert_smith, obligation o194, session x0692,
-- commit 82d9ccc9b6cdf264ed30d48474226111fc67ce75, file Submission/Obl/hs304_geometric_pole_rows/CutoffFactorization.lean.
-- Earlier source attribution is preserved below.
import Submission.Obl.hs304_compact_source_germ_calculus.Germ

set_option autoImplicit false

namespace Submission.Obl.hs304_native_cover_cofinality

open CategoryTheory CategoryTheory.Limits Topology
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_compact_source_germ_calculus

noncomputable section

local instance factorDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X

/-- A cutoff that becomes invertible near a supported source gives an
actual factorization, before passing to a quotient. The Hom theorem used
here comes from the accepted actual extension-by-zero adjunction. -/
theorem factor_through_cutoff
    {X U : TopCat.{0}} (i : U ⟶ X) (hi : IsOpenEmbedding i)
    (A B Z : Ambient X) (S : Set X) (hSi : S ⊆ Set.range i)
    (hA : SupportedIn X A S) (s : Z ⟶ B)
    (hs : IsIso ((derivedRestriction i hi).map s))
    (f : A ⟶ B) : ∃ a : A ⟶ Z, a ≫ s = f := by
  let R := derivedRestriction i hi
  let : IsIso (R.map s) := hs
  obtain ⟨a, ha⟩ := (derivedRestriction_map_bijective i hi A Z S hSi hA).surjective
    (R.map f ≫ inv (R.map s))
  change R.map a = R.map f ≫ inv (R.map s) at ha
  refine ⟨a, (derivedRestriction_map_bijective i hi A B S hSi hA).injective ?_⟩
  change R.map (a ≫ s) = R.map f
  rw [R.map_comp, ha]
  simp

/-- The actual inclusion of a cutoff is universal for arrows from an
object supported in the closed set where that cutoff is invertible. -/
theorem Cutoff.factor {X : TopCat.{0}} {B : Ambient X} {S O : Set X}
    (c : Cutoff B S O) (A : Ambient X) (hA : SupportedIn X A S)
    (f : A ⟶ B) : ∃ a : A ⟶ c.obj, a ≫ c.hom = f := by
  apply factor_through_cutoff
    (Submission.Lib.HS304TestTopology.openInclusion c.nbhd)
    (Submission.Lib.HS304TestTopology.openInclusion_isOpenEmbedding c.nbhd)
    A B c.obj S ?_ hA c.hom c.isIso_nbhd f
  intro x hx
  exact ⟨⟨x, c.subset_nbhd hx⟩, rfl⟩

end
end Submission.Obl.hs304_native_cover_cofinality
