import Submission.Obl.hs304_compact_source_germ_calculus.CutoffClosure
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.GeneratorCutoffSupport

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

/-!
# The germ calculus: `GermLocalization T` for every geometry

The generator cutoffs are those of session x0610 (o165), adapted in `Poly/`. Together
with the closure of cutoffs under shifts, cones and retracts (`CutoffClosure.lean`) they
give `CutoffEnvelope` for every test space, and `Germ.lean` turns this into both clauses
of `GermLocalization` for an arbitrary `Geometry`.
-/

namespace Submission.Obl.hs304_compact_source_germ_calculus

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace Topology
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs

noncomputable section

local instance germFinalDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X

theorem hasCutoffs_of_hasCompactCutoff {X : TopCat.{0}} {A : Ambient X}
    (h : Poly.HasCompactCutoff X A) : HasCutoffs A := by
  intro Z O hZ hO hZO
  obtain ⟨B, s, hB, ⟨S, hS, hSO, hSupp⟩, N, hZN, hiso⟩ := h Z hZ ⟨O, hO⟩ hZO
  exact ⟨{
    obj := B
    mem := hB
    hom := s
    supp := S
    isCompact_supp := hS
    supp_subset := hSO
    supportedIn := hSupp
    nbhd := N
    subset_nbhd := hZN
    isIso_nbhd := hiso }⟩

/-- Test spaces are Hausdorff: they are homeomorphic to subsets of Euclidean space. -/
theorem testSpace_t2 (X : TestSpace) : T2Space X.top := by
  obtain ⟨n, s, _, ⟨e⟩⟩ := X.euclidean
  exact e.isEmbedding.t2Space

theorem generators_le_cutoffObjects (X : TopCat.{0}) [T2Space X] :
    generators X ≤ cutoffObjects X :=
  fun A hA => ⟨(generators X).le_triangEnvelope A hA,
    hasCutoffs_of_hasCompactCutoff (Poly.generators_haveCompactCutoff X A hA)⟩

/-- Every test object is a retract of a test object having all cutoffs. -/
theorem cutoffEnvelope (X : TestSpace) : CutoffEnvelope X := by
  haveI := testSpace_t2 X
  exact cutoffEnvelope_of_generators X (generators_le_cutoffObjects X.top)

/-- **The germ calculus.** Germ roofs and the zero-germ criterion hold for the actual
compact-source categories of every geometry. -/
theorem germLocalization (j : ℕ) (T : Geometry j) : GermLocalization T :=
  germLocalization_of_cutoffEnvelope T cutoffEnvelope

end

end Submission.Obl.hs304_compact_source_germ_calculus
