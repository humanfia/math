-- Adapted from: here:o028
import Submission.Lib.HS304SimplicialFibreGeometry.FibreFiniteHomology
import Submission.Lib.HS304SimplicialFibreGeometry.ScalarHomology
import Submission.Lib.HS304Transgression.CochainComparison

/-!
# Finite real singular cohomology of actual simplicial fibres

Flat scalar extension carries the integral finiteness theorem to reals.
Field universal coefficients identify the actual function cochains with
the full dual of real singular homology.
-/

noncomputable section

namespace Submission.Lib.HS304SimplicialFibreGeometry

open CategoryTheory AlgebraicTopology
open GoodCover ScalarHomology
open Submission.Lib.HS304Transgression
open Submission.Lib.HS304SimplicialLocalProducts

set_option backward.isDefEq.respectTransparency false

/-- Finite integral homology gives finite-dimensional real homology. -/
theorem GoodCover.FiniteHomology.real_homology_finite {X : Type}
    [TopologicalSpace X] (hX : FiniteHomology X) (n : ℕ) :
    Module.Finite ℝ (((singularHomologyFunctor (ModuleCat.{0} ℝ) n).obj
      (ModuleCat.of ℝ ℝ)).obj (TopCat.of X)) := by
  have := hX n
  let e : Mathoverflow1973.SingularMayerVietoris.SingularHomology X n ≃ₗ[ℤ]
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)) :=
    (AddEquiv.refl _).toIntLinearEquiv
  have := Module.Finite.equiv e
  exact finite_homology_of_flat (Int.castRingHom ℝ) intRealFlat (TopCat.of X) n

/-- An integral degree bound gives the same bound on actual real cochains. -/
theorem GoodCover.VanishingAbove.real_cochain_homology_isZero {X : Type}
    [TopologicalSpace X] {d : ℕ} (hX : VanishingAbove X d) (n : ℕ) (hn : d ≤ n) :
    CategoryTheory.Limits.IsZero
      ((CupProduct.cochainComplex ℝ (TopCat.toSSet.obj (TopCat.of X))).homology n) := by
  have := hX n hn
  have hz : CategoryTheory.Limits.IsZero
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)) :=
    ModuleCat.isZero_iff_subsingleton.mpr (hX n hn)
  exact (CupProduct.singular_cochainHomology_isZero_iff ℝ (TopCat.of X) n).mpr
    (isZero_homology_of_flat (Int.castRingHom ℝ) intRealFlat (TopCat.of X) n hz)

/-- Finite-dimensionality for the literal real singular cochain complex. -/
theorem GoodCover.FiniteHomology.real_cochain_homology_finite {X : Type}
    [TopologicalSpace X] (hX : FiniteHomology X) (n : ℕ) :
    Module.Finite ℝ
      ((CupProduct.cochainComplex ℝ (TopCat.toSSet.obj (TopCat.of X))).homology n) := by
  have : Module.Finite ℝ
      (((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℝ ℝ)).homology n) :=
    hX.real_homology_finite n
  have : Module.Finite ℝ (Module.Dual ℝ
      (((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℝ ℝ)).homology n)) :=
    inferInstance
  exact Module.Finite.equiv
    (CupProduct.cochainHomologyIso ℝ (TopCat.toSSet.obj (TopCat.of X)) n).symm.toLinearEquiv

namespace FibreNerve

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Every real singular cohomology group of an actual finite simplicial
fibre is finite dimensional. -/
theorem finite_real_cochain_homology {s : Finset J} (f : I → J)
    (K : PreAbstractSimplicialComplex I) (b : FaceInterior s) (n : ℕ) :
    Module.Finite ℝ ((CupProduct.cochainComplex ℝ
      (TopCat.toSSet.obj (TopCat.of (FaceFibre f (realization K) b)))).homology n) :=
  (finite_integral_homology f K b).real_cochain_homology_finite n

/-- The actual real singular cohomology of a finite simplicial fibre vanishes
in all sufficiently high degrees. -/
theorem bounded_real_cochain_homology {s : Finset J} (f : I → J)
    (K : PreAbstractSimplicialComplex I) (b : FaceInterior s) :
    ∃ d : ℕ, ∀ n : ℕ, d ≤ n → CategoryTheory.Limits.IsZero
      ((CupProduct.cochainComplex ℝ
        (TopCat.toSSet.obj (TopCat.of (FaceFibre f (realization K) b)))).homology n) :=
  ⟨_, fun n hn => (integral_homology_vanishingAbove f K b).real_cochain_homology_isZero n hn⟩

/-- The same finite-dimensionality for the literal fibre of the continuous
simplicial map between coefficient realizations. -/
theorem finite_mapFibre_real_cochain_homology (f : I → J)
    (K : PreAbstractSimplicialComplex I) (L : PreAbstractSimplicialComplex J)
    (hf : ∀ s ∈ K.faces, s.image f ∈ L.faces) (y : realization L) (n : ℕ) :
    Module.Finite ℝ ((CupProduct.cochainComplex ℝ
      (TopCat.toSSet.obj (TopCat.of
        {x : realization K // simplicialMap f K L hf x = y}))).homology n) :=
  (finite_mapFibre_integral_homology f K L hf y).real_cochain_homology_finite n

/-- The same upper bound exists for the actual continuous map fibre. -/
theorem bounded_mapFibre_real_cochain_homology (f : I → J)
    (K : PreAbstractSimplicialComplex I) (L : PreAbstractSimplicialComplex J)
    (hf : ∀ s ∈ K.faces, s.image f ∈ L.faces) (y : realization L) :
    ∃ d : ℕ, ∀ n : ℕ, d ≤ n → CategoryTheory.Limits.IsZero
      ((CupProduct.cochainComplex ℝ
        (TopCat.toSSet.obj (TopCat.of
          {x : realization K // simplicialMap f K L hf x = y}))).homology n) :=
  ⟨_, fun n hn =>
    (mapFibre_integral_homology_vanishingAbove f K L hf y).real_cochain_homology_isZero n hn⟩

/-- Finite coefficient complexes have finite-dimensional real singular
cohomology in every degree. -/
theorem finite_realization_real_cochain_homology
    (K : PreAbstractSimplicialComplex I) (n : ℕ) :
    Module.Finite ℝ ((CupProduct.cochainComplex ℝ
      (TopCat.toSSet.obj (TopCat.of (realization K)))).homology n) :=
  (finite_realization_integral_homology K).real_cochain_homology_finite n

/-- Finite coefficient realizations have a uniform upper bound on nonzero
real singular cohomology. -/
theorem bounded_realization_real_cochain_homology
    (K : PreAbstractSimplicialComplex I) :
    ∃ d : ℕ, ∀ n : ℕ, d ≤ n → CategoryTheory.Limits.IsZero
      ((CupProduct.cochainComplex ℝ
        (TopCat.toSSet.obj (TopCat.of (realization K)))).homology n) :=
  ⟨_, fun n hn => (realization_integral_homology_vanishingAbove K).real_cochain_homology_isZero n hn⟩

end FibreNerve

end Submission.Lib.HS304SimplicialFibreGeometry
