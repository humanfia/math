-- Adapted from LOT tree oai_304_hilbert_smith, obligation o194, session x0692,
-- commit 82d9ccc9b6cdf264ed30d48474226111fc67ce75, file Submission/Obl/hs304_geometric_pole_rows/SemialgebraicSource/SemialgebraicKernel.lean.
-- Earlier source attribution is preserved below.
-- Adapted from this LOT tree oai_304_hilbert_smith, obligation o173, session x0756,
-- commit db2b3e7, file Submission/Obl/hs304_semialgebraic_sphere_comparison/SemialgebraicKernel.lean.
-- Existing source credits, including x0610 source-model provenance, are retained below.
import Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SemialgebraicCutoff
import Submission.Obl.hs304_semialgebraic_sphere_duality.FiniteClosedCover
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.CutoffKernel
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.SubsetUnionTriangle
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.CutoffDerived
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.CutoffPushRestriction
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.CutoffImageSupport

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open scoped ZeroObject

namespace PolyCutoff

noncomputable section

local instance derived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance genNonempty (d : ℕ) : (semialgebraicGenerators d).Nonempty := ⟨0, Or.inl rfl⟩
local instance semiTriangulated (d : ℕ) : (semialgebraicObjects d).IsTriangulated := by
  dsimp [semialgebraicObjects]
  infer_instance
local instance semiRetracts (d : ℕ) : (semialgebraicObjects d).IsStableUnderRetracts := by
  dsimp [semialgebraicObjects]
  infer_instance
local instance restrictionAdditive {X : TopCat.{0}} (U : Opens X) :
    (Submission.Lib.HS304TestTopology.topologicalRestriction ℝ U).Additive := ⟨by intros; rfl⟩

/-- The general source-model lemma uses exactly the supported coefficient
complex of the accepted cutoff development. -/
theorem subset_of_model {N d : ℕ} {X : TopCat.{0}} [T2Space X]
    (A : Set X) (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ))
    (hK : K.faces.Finite) (e : ↥K.space ≃ₜ A)
    (f : C(X, (TestSpace.sphere d).top))
    (hf : PolynomialSet (Fin N ⊕ Fin (d + 1))
      (sphereGraph K (f.comp (polyhedronSubsetInclusion (K := K) A e)))) :
    semialgebraicObjects d ((derivedPush (TopCat.ofHom f)).obj
      (Submission.Obl.hs304_compact_source_germ_calculus.Poly.subsetCoefficientComplex X A)) := by
  exact semialgebraic_push_subset_of_model A K hK e f hf

/-- Actual closed-cover triangles give finite descent for pushed
semialgebraic coefficient complexes. -/
theorem subset_of_finite_closed_cover {X : TopCat.{0}} [T2Space X] {d : ℕ}
    (f : C(X, (TestSpace.sphere d).top)) (cells : Set (Set X))
    (hclosed : ∀ A ∈ cells, IsClosed A)
    (hinter : ∀ A ∈ cells, ∀ B ∈ cells, A ∩ B ∈ cells)
    (hbase : ∀ A ∈ cells, semialgebraicObjects d
      ((derivedPush (TopCat.ofHom f)).obj
        (Submission.Obl.hs304_compact_source_germ_calculus.Poly.subsetCoefficientComplex X A)))
    {ι : Type*} (s : Finset ι) (A : ι → Set X) (hA : ∀ i ∈ s, A i ∈ cells) :
    semialgebraicObjects d ((derivedPush (TopCat.ofHom f)).obj
      (Submission.Obl.hs304_compact_source_germ_calculus.Poly.subsetCoefficientComplex X
        (⋃ i ∈ s, A i))) := by
  let F := derivedPush (TopCat.ofHom f)
  let P := (semialgebraicObjects d).inverseImage F
  letI : F.CommShift ℤ := by dsimp [F, derivedPush]; infer_instance
  letI : F.IsTriangulated := by dsimp [F, derivedPush]; infer_instance
  letI : P.IsTriangulated := by dsimp [P]; infer_instance
  letI : P.IsStableUnderRetracts :=
    ⟨fun r hr => (semialgebraicObjects d).prop_of_retract (r.map F) hr⟩
  let Q : Set X → Prop := fun B =>
    P (Submission.Obl.hs304_compact_source_germ_calculus.Poly.subsetCoefficientComplex X B)
  have hzero : Q ∅ :=
    P.prop_of_isZero
      (Submission.Obl.hs304_compact_source_germ_calculus.Poly.subsetCoefficientComplex_empty_isZero X)
  exact Submission.Obl.hs304_semialgebraic_sphere_duality.finite_union_of_intersection_closed
    Q cells hclosed hinter hbase hzero
    (fun B C hB hC hPB hPC hPBC =>
      Submission.Obl.hs304_compact_source_germ_calculus.Poly.subsetCoefficientComplex_union
        X P B C hB hC hPB hPC hPBC) s A hA

/-- Once the two closed pieces have semialgebraic pushed constants, the
accepted actual cutoff kernel has semialgebraic direct image as well. -/
theorem kernel_of_closed_pieces {X : TopCat.{0}} {d : ℕ}
    (f : C(X, (TestSpace.sphere d).top)) (C U : Set X) (hB : IsClosed (C \ U))
    (hC : semialgebraicObjects d ((derivedPush (TopCat.ofHom f)).obj
      (Submission.Obl.hs304_compact_source_germ_calculus.Poly.subsetCoefficientComplex X C)))
    (hboundary : semialgebraicObjects d ((derivedPush (TopCat.ofHom f)).obj
      (Submission.Obl.hs304_compact_source_germ_calculus.Poly.subsetCoefficientComplex X (C \ U)))) :
    semialgebraicObjects d ((derivedPush (TopCat.ofHom f)).obj
      (Submission.Obl.hs304_compact_source_germ_calculus.Poly.cutoffCoefficientComplex X C U)) := by
  let r := Submission.Obl.hs304_compact_source_germ_calculus.Poly.subsetCoefficientRestriction
    ℝ X C (C \ U) Set.sdiff_subset
  haveI : Epi r :=
    Submission.Obl.hs304_compact_source_germ_calculus.Poly.subsetCoefficientRestriction_epi
      ℝ X C (C \ U) Set.sdiff_subset hB
  have hS : (ShortComplex.kernelSequence r).ShortExact :=
    { exact := ShortComplex.kernelSequence_exact r
      mono_f := by change Mono (kernel.ι r); infer_instance
      epi_g := by change Epi r; infer_instance }
  exact semialgebraic_push_kernel_of_shortExact f (ShortComplex.kernelSequence r) hS hC hboundary

/-- The semialgebraic kernel is the actual compactly supported cutoff, and
the same prescribed map is inverted on each target open whose preimage
lies in the source interior. -/
theorem cutoff_properties {X : TopCat.{0}} [T2Space X] {d : ℕ}
    (f : C(X, (TestSpace.sphere d).top)) (C U : Set X)
    (hC : IsCompact C) (hU : IsOpen U) (hUC : U ⊆ C)
    (hCsemi : semialgebraicObjects d ((derivedPush (TopCat.ofHom f)).obj
      (Submission.Obl.hs304_compact_source_germ_calculus.Poly.subsetCoefficientComplex X C)))
    (hboundary : semialgebraicObjects d ((derivedPush (TopCat.ofHom f)).obj
      (Submission.Obl.hs304_compact_source_germ_calculus.Poly.subsetCoefficientComplex X (C \ U)))) :
    let B := (derivedPush (TopCat.ofHom f)).obj
      (Submission.Obl.hs304_compact_source_germ_calculus.Poly.cutoffCoefficientComplex X C U)
    let s := (derivedPush (TopCat.ofHom f)).map
      (Submission.Obl.hs304_compact_source_germ_calculus.Poly.cutoffToConstantComplex X C U
        hC.isClosed hU hUC)
    semialgebraicObjects d B ∧ IsCompact (f '' C) ∧
      (∀ y, y ∉ f '' C → ∀ r : ℤ,
        IsZero (sheafStalk (TestSpace.sphere d).top
          (cohomologySheaf (TestSpace.sphere d).top B r) y)) ∧
      ∀ W : Opens (TestSpace.sphere d).top, f ⁻¹' (W : Set (TestSpace.sphere d).top) ⊆ U →
        IsIso ((Submission.Lib.HS304TestTopology.topologicalRestriction ℝ W).rightDerivedFunctorPlus.map s) := by
  letI : T2Space (TestSpace.sphere d).top :=
    Submission.Lib.HS304CompactSourceFunctors.testSpace_t2 _
  refine ⟨kernel_of_closed_pieces f C U (hC.isClosed.sdiff hU) hCsemi hboundary,
    hC.image f.continuous, ?_, ?_⟩
  · intro y hy r
    exact Submission.Obl.hs304_compact_source_germ_calculus.Poly.derivedPush_cutoff_stalk_isZero
      (TopCat.ofHom f) C U hC y hy r
  · intro W hWU
    haveI := Submission.Obl.hs304_compact_source_germ_calculus.Poly.cutoffToConstantComplex_restriction_isIso_of_le
      X C U hC.isClosed hU hUC ((Opens.map (TopCat.ofHom f)).obj W) hWU
    exact Submission.Obl.hs304_compact_source_germ_calculus.Poly.derivedPush_isIso_on_open_of_source
      (TopCat.ofHom f) W _

end
end PolyCutoff
end Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource
