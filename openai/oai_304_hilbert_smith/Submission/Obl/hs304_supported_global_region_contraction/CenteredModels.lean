-- Adapted from this LOT tree, o250 session x1221, commit dc79c2a434.
-- Source: Submission/Obl/hs304_translated_region_contraction/CenteredModels.lean. Existing attributions below are retained.
import Submission.Obl.hs304_supported_global_region_contraction.CenteredGraphs
import Submission.Obl.hs304_supported_global_region_contraction.PrismSourceModels

set_option autoImplicit false

namespace Submission.Obl.hs304_supported_global_region_contraction

open Set MvPolynomial
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Obl.hs304_simplex_dual_semialgebraic_image
open Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels
open scoped InnerProductSpace

noncomputable section

-- Adapted from this LOT tree, o194/x0978, PoleContractionCells.lean (1a770f83).
theorem polynomialSet_of_finiteHalfspaces {m : ℕ} (s : Set (Fin m → ℝ))
    (hs : HasFiniteHalfspaces s) : PolynomialSet (Fin m) s := by
  obtain ⟨ι, hι, a, c, rfl⟩ := hs
  letI : Fintype ι := hι
  apply PolynomialSets.all (fun i => {x | a i x ≤ c i})
  intro i
  obtain ⟨p, hp⟩ := PolynomialSets.affine_polynomial (a i).toAffineMap
  convert PolynomialSets.nonnegative (C (c i) - p) using 1
  ext x
  simp only [mem_ofPred_eq, eval_sub, eval_C, hp, LinearMap.coe_toAffineMap, sub_nonneg]

/-- The full centered-contraction cylinder has a literal polynomial graph. -/
theorem polynomialSet_centerContractionAlong {m n : ℕ}
    (c : (TestSpace.sphere n).top) (s : Set (Fin m → ℝ))
    (hs : PolynomialSet (Fin m) s) (g : C(s, centerChart n c))
    (hg : PolynomialSet (Fin m ⊕ Fin (n + 1))
      (coordinateGraph s (fun x i => (g x).val.val i))) :
    PolynomialSet (Fin (m + 1) ⊕ Fin (n + 1))
      (coordinateGraph (intervalPrismSet s)
        (fun x i => (centerContractionAlong c g (intervalPrismHomeomorph s x)).val i)) := by
  exact polynomialSet_prismCoordinateGraph s
    (fun t x i => (CenteredPole.scale (1 - t) c.val (g x).val.val) i)
    (polynomialSet_centerHomotopyGraph s hs (fun x => (g x).val.val) hg c.val
      (sphere_norm c) (fun x => (g x).property)
      (fun x => real_inner_le_one_of_norm_eq_one (sphere_norm (g x).val) (sphere_norm c)))

/-- Every compact finite-halfspace source has a finite polyhedral model for
its entire centered-contraction cylinder, preserving the literal graph. -/
theorem finite_centerContraction_model {m n : ℕ} (c : (TestSpace.sphere n).top)
    (s : Set (Fin m → ℝ)) (hs : HasFiniteHalfspaces s)
    (hsp : PolynomialSet (Fin m) s) (hk : IsCompact s) (hne : s.Nonempty)
    (g : C(s, centerChart n c))
    (hg : PolynomialSet (Fin m ⊕ Fin (n + 1))
      (coordinateGraph s (fun x i => (g x).val.val i))) :
    ∃ (N : ℕ) (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ)),
      K.faces.Finite ∧ ∃ e : ↥K.space ≃ₜ unitInterval × s,
        PolynomialSet (Fin N ⊕ Fin (n + 1))
          (sphereGraph K ((centerContractionAlong c g).comp
            (e : C(↥K.space, unitInterval × s)))) :=
  finite_intervalPrism_model_graph s hs hk hne (centerContractionAlong c g)
    (polynomialSet_centerContractionAlong c s hsp g hg)

end
end Submission.Obl.hs304_supported_global_region_contraction
