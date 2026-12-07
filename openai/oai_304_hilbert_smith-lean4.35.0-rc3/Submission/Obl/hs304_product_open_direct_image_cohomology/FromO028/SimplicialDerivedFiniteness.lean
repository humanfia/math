-- Adapted from this LOT tree, obligation o028, session x0078,
-- commit 348055ded2c6bb7dd9cdf11a725c021de8f7047a.
-- Original file: Submission/Obl/hs304_fixed_lattice_characters/SimplicialDerivedFiniteness.lean.
-- Original provenance comments are retained below.
import Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.FiniteDerivedGlobalSections
import Submission.Lib.HS304SimplicialFibreGeometry

/-! Bounded finite chosen derived cohomology of the actual finite simplicial fibres. -/

namespace Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304TestTopology

noncomputable section

theorem hasContractibleOpenBasis_of_homeomorph {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (hX : HasContractibleOpenBasis X) : HasContractibleOpenBasis Y := by
  intro y U hU hyU
  obtain ⟨V, hV, hxV, hVU, hVc⟩ :=
    hX (e.symm y) (e ⁻¹' U) (hU.preimage e.continuous) (by simpa using hyU)
  refine ⟨e '' V, e.isOpenMap V hV, ⟨e.symm y, hxV, by simp⟩, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hVU hx
  · exact (e.isEmbedding.homeomorphImage V).contractibleSpace_iff.mp hVc

namespace SimplicialDerived

open Convexity
open Submission.Lib.HS304SimplicialLocalProducts
open Submission.Lib.HS304SimplicialLocalProducts.FibreNerve
open Submission.Lib.HS304SimplicialFibreGeometry.FibreNerve
open SingularCochainSheaf

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

omit [Fintype J] [DecidableEq I] [DecidableEq J] in
local instance coefficientSimplex_metrizable : TopologicalSpace.MetrizableSpace (StdSimplex ℝ I) :=
  (StdSimplex.isEmbedding_toFun_comp_weights ℝ I).metrizableSpace

local instance faceFibre_metrizable {s : Finset J} (f : I → J)
    (K : PreAbstractSimplicialComplex I) (b : FaceInterior s) :
    TopologicalSpace.MetrizableSpace (FaceFibre f (realization K) b) :=
  Topology.IsEmbedding.metrizableSpace
    (Submission.Lib.HS304SimplicialFibreGeometry.FibreNerve.isEmbedding_coefficients f K b)

local instance mapFibre_metrizable (f : I → J)
    (K : PreAbstractSimplicialComplex I) (L : PreAbstractSimplicialComplex J)
    (hf : ∀ s ∈ K.faces, s.image f ∈ L.faces) (y : realization L) :
    TopologicalSpace.MetrizableSpace {x : realization K // simplicialMap f K L hf x = y} :=
  (mapFibreHomeomorph f K L hf y.property ⟨y, rfl⟩).isEmbedding.metrizableSpace

local instance faceFibre_compact {s : Finset J} (f : I → J)
    (K : PreAbstractSimplicialComplex I) (b : FaceInterior s) :
    CompactSpace (FaceFibre f (realization K) b) :=
  isCompact_iff_compactSpace.mp (isCompact_faceFibre f K b)

variable [HasDerivedCategory (ModuleCat.{0} ℝ)]

/-- Every integer cohomology group of the actual derived global sections
of the constant sheaf on an actual finite simplicial fibre is finite. -/
theorem finite_faceFibre {s : Finset J} (f : I → J)
    (K : PreAbstractSimplicialComplex I) (b : FaceInterior s)
    [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} ℝ)
      (TopCat.of (FaceFibre f (realization K) b)))] (i : ℤ) :
    Module.Finite ℝ ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} ℝ) i).obj
      (constantDerivedGlobalSections ℝ (TopCat.of (FaceFibre f (realization K) b)))) :=
  constantDerivedGlobalSections_finite ℝ _ (fibre_hasContractibleOpenBasis f K b)
    (finite_real_cochain_homology f K b) i

/-- The same object has a finite upper bound and vanishes in negative degrees. -/
theorem bounded_faceFibre {s : Finset J} (f : I → J)
    (K : PreAbstractSimplicialComplex I) (b : FaceInterior s)
    [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} ℝ)
      (TopCat.of (FaceFibre f (realization K) b)))] :
    ∃ d : ℕ, ∀ i : ℤ, i < 0 ∨ (d : ℤ) ≤ i →
      IsZero ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} ℝ) i).obj
        (constantDerivedGlobalSections ℝ (TopCat.of (FaceFibre f (realization K) b)))) := by
  obtain ⟨d, hd⟩ := bounded_real_cochain_homology f K b
  exact ⟨d, constantDerivedGlobalSections_vanishing ℝ _
    (fibre_hasContractibleOpenBasis f K b) d hd⟩

omit [HasDerivedCategory (ModuleCat.{0} ℝ)] in
theorem mapFibre_hasContractibleOpenBasis (f : I → J)
    (K : PreAbstractSimplicialComplex I) (L : PreAbstractSimplicialComplex J)
    (hf : ∀ s ∈ K.faces, s.image f ∈ L.faces) (y : realization L) :
    HasContractibleOpenBasis {x : realization K // simplicialMap f K L hf x = y} :=
  hasContractibleOpenBasis_of_homeomorph
    (mapFibreHomeomorph f K L hf y.property ⟨y, rfl⟩).symm
    (fibre_hasContractibleOpenBasis f K _)

theorem finite_mapFibre (f : I → J)
    (K : PreAbstractSimplicialComplex I) (L : PreAbstractSimplicialComplex J)
    (hf : ∀ s ∈ K.faces, s.image f ∈ L.faces) (y : realization L)
    [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} ℝ)
      (TopCat.of {x : realization K // simplicialMap f K L hf x = y}))] (i : ℤ) :
    Module.Finite ℝ ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} ℝ) i).obj
      (constantDerivedGlobalSections ℝ
        (TopCat.of {x : realization K // simplicialMap f K L hf x = y}))) := by
  letI := compactSpace_mapFibre f K L hf y
  exact constantDerivedGlobalSections_finite ℝ _
    (mapFibre_hasContractibleOpenBasis f K L hf y)
    (finite_mapFibre_real_cochain_homology f K L hf y) i

theorem bounded_mapFibre (f : I → J)
    (K : PreAbstractSimplicialComplex I) (L : PreAbstractSimplicialComplex J)
    (hf : ∀ s ∈ K.faces, s.image f ∈ L.faces) (y : realization L)
    [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} ℝ)
      (TopCat.of {x : realization K // simplicialMap f K L hf x = y}))] :
    ∃ d : ℕ, ∀ i : ℤ, i < 0 ∨ (d : ℤ) ≤ i →
      IsZero ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} ℝ) i).obj
        (constantDerivedGlobalSections ℝ
          (TopCat.of {x : realization K // simplicialMap f K L hf x = y}))) := by
  letI := compactSpace_mapFibre f K L hf y
  obtain ⟨d, hd⟩ := bounded_mapFibre_real_cochain_homology f K L hf y
  exact ⟨d, constantDerivedGlobalSections_vanishing ℝ _
    (mapFibre_hasContractibleOpenBasis f K L hf y) d hd⟩

omit [HasDerivedCategory (ModuleCat.{0} ℝ)] in
theorem realization_hasContractibleOpenBasis (K : PreAbstractSimplicialComplex I) :
    HasContractibleOpenBasis (realization K) :=
  hasContractibleOpenBasis_of_homeomorph (realizationConstantFibreHomeomorph K).symm
    (fibre_hasContractibleOpenBasis (fun _ : I => ()) K pointFaceInterior)

theorem finite_realization (K : PreAbstractSimplicialComplex I)
    [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} ℝ) (TopCat.of (realization K)))] (i : ℤ) :
    Module.Finite ℝ ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} ℝ) i).obj
      (constantDerivedGlobalSections ℝ (TopCat.of (realization K)))) := by
  letI : CompactSpace (realization K) :=
    isCompact_iff_compactSpace.mp (isClosed_realization K).isCompact
  exact constantDerivedGlobalSections_finite ℝ _ (realization_hasContractibleOpenBasis K)
    (finite_realization_real_cochain_homology K) i

theorem bounded_realization (K : PreAbstractSimplicialComplex I)
    [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} ℝ) (TopCat.of (realization K)))] :
    ∃ d : ℕ, ∀ i : ℤ, i < 0 ∨ (d : ℤ) ≤ i →
      IsZero ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} ℝ) i).obj
        (constantDerivedGlobalSections ℝ (TopCat.of (realization K)))) := by
  letI : CompactSpace (realization K) :=
    isCompact_iff_compactSpace.mp (isClosed_realization K).isCompact
  obtain ⟨d, hd⟩ := bounded_realization_real_cochain_homology K
  exact ⟨d, constantDerivedGlobalSections_vanishing ℝ _
    (realization_hasContractibleOpenBasis K) d hd⟩

end SimplicialDerived

end

end Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028
