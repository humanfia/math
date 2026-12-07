-- Adapted from: here:o164
import Submission.Lib.HS304SheafWitt

set_option autoImplicit false

namespace Submission.Lib.HS304CompactSourceFunctors

open Submission.Lib.HS304SheafWitt

/-- The specified Euclidean model makes every test space Hausdorff. -/
theorem testSpace_t2 (X : TestSpace) : T2Space X.top := by
  obtain ⟨n, s, hs, ⟨e⟩⟩ := X.euclidean
  exact e.isEmbedding.t2Space

theorem testSpace_secondCountable (X : TestSpace) : SecondCountableTopology X.top := by
  obtain ⟨n, s, hs, ⟨e⟩⟩ := X.euclidean
  exact e.secondCountableTopology

theorem testSpace_metrizable (X : TestSpace) : TopologicalSpace.MetrizableSpace X.top := by
  obtain ⟨n, s, hs, ⟨e⟩⟩ := X.euclidean
  exact e.isEmbedding.metrizableSpace

/-- Local closedness supplies the local compactness needed by sheaf duality. -/
theorem testSpace_locallyCompact (X : TestSpace) : LocallyCompactSpace X.top := by
  obtain ⟨n, s, hs, ⟨e⟩⟩ := X.euclidean
  haveI : LocallyCompactSpace s := hs.locallyCompactSpace
  exact e.locallyCompactSpace_iff.mpr inferInstance

theorem polyhedron_isCompact (N : ℕ)
    (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ)) (hK : K.faces.Finite) :
    IsCompact K.space := by
  exact hK.isCompact_biUnion (fun s _ => s.finite_toSet.isCompact_convexHull ℝ)

/-- Every map appearing in a compact-source generator is actually proper. -/
theorem generatorMap_isProper (X : TestSpace) (N : ℕ)
    (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ)) (hK : K.faces.Finite)
    (f : C(↥K.space, X.top)) : IsProperMap f := by
  haveI : T2Space X.top := testSpace_t2 X
  haveI : CompactSpace ↥K.space := isCompact_iff_compactSpace.mp (polyhedron_isCompact N K hK)
  exact f.continuous.isProperMap

end Submission.Lib.HS304CompactSourceFunctors
