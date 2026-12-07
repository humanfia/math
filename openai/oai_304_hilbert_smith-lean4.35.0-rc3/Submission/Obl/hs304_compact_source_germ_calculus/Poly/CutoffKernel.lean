-- Adapted from LOT tree oai_304_hilbert_smith, obligation o165 (hs304_concrete_sphere_lattice),
-- session x0610, commit 231100d, file Submission/Obl/hs304_concrete_sphere_lattice/CutoffKernel.lean;
-- only the namespace was moved to Submission.Obl.hs304_compact_source_germ_calculus.Poly.
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.SubsetFiniteModels
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.ClosedSubsetSurjection
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.SingleTrianglePlus

set_option autoImplicit false

namespace Submission.Obl.hs304_compact_source_germ_calculus.Poly

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance cutoffKernelDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance cutoffKernelTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance cutoffKernelIsoClosed (X : TopCat.{0}) : (testObjects X).IsClosedUnderIsomorphisms := by
  dsimp [testObjects]
  infer_instance

/-- The actual kernel of restriction from a compact cutoff piece to its
closed boundary. For a relative open subset this is extension by zero. -/
def cutoffCoefficientSheaf (X : TopCat.{0}) (C U : Set X) : RealSheaf X :=
  kernel (subsetCoefficientRestriction ℝ X C (C \ U) Set.sdiff_subset)

def cutoffCoefficientComplex (X : TopCat.{0}) (C U : Set X) : Ambient X :=
  (DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj (cutoffCoefficientSheaf X C U)

/-- If the two closed pieces of a cutoff are test objects, its actual open
kernel is also a test object. -/
theorem cutoffCoefficientComplex_mem_test (X : TopCat.{0}) (C U : Set X)
    (hB : IsClosed (C \ U))
    (hCtest : testObjects X (subsetCoefficientComplex X C))
    (hBtest : testObjects X (subsetCoefficientComplex X (C \ U))) :
    testObjects X (cutoffCoefficientComplex X C U) := by
  let r := subsetCoefficientRestriction ℝ X C (C \ U) Set.sdiff_subset
  have : Epi r := subsetCoefficientRestriction_epi ℝ X C (C \ U) Set.sdiff_subset hB
  have hS : (ShortComplex.kernelSequence r).ShortExact := {
    exact := ShortComplex.kernelSequence_exact r
    mono_f := by change Mono (kernel.ι r); infer_instance
    epi_g := by change Epi r; infer_instance }
  exact triangulated_property_of_shortExact (testObjects X) hS hCtest hBtest

end

end Submission.Obl.hs304_compact_source_germ_calculus.Poly
