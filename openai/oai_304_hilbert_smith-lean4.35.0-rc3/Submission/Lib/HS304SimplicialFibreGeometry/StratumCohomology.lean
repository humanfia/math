-- Adapted from: here:o028
import Submission.Lib.HS304SimplicialFibreGeometry.StratumHomotopy
import Submission.Lib.HS304SimplicialFibreGeometry.FiniteRealCohomology

/-! Finite bounded singular cohomology over an entire target-face interior. -/

noncomputable section

namespace Submission.Lib.HS304SimplicialFibreGeometry

open GoodCover SimplicialTrivialization
open Submission.Lib.HS304SimplicialLocalProducts
open Submission.Lib.HS304Transgression

/-- Finite generation is preserved by actual homotopy equivalences. -/
theorem GoodCover.FiniteHomology.of_homotopyEquiv {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y]
    (hX : FiniteHomology X) (e : ContinuousMap.HomotopyEquiv X Y) : FiniteHomology Y := by
  intro n
  have := hX n
  exact Module.Finite.equiv (homologyHomotopyEquiv e n)

/-- A degree bound is preserved by actual homotopy equivalences. -/
theorem GoodCover.VanishingAbove.of_homotopyEquiv {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] {d : ℕ}
    (hX : VanishingAbove X d) (e : ContinuousMap.HomotopyEquiv X Y) :
    VanishingAbove Y d := by
  intro n hn
  have := hX n hn
  exact (homologyHomotopyEquiv e n).symm.injective.subsingleton

namespace FibreNerve

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The entire inverse image of a target-face interior has finite native
integral homology, since it retracts onto an actual simplicial fibre. -/
theorem finite_facePreimage_integral_homology {s : Finset J} (f : I → J)
    (K : PreAbstractSimplicialComplex I) (b : FaceInterior s) :
    FiniteHomology (FacePreimage f (realization K) s) :=
  (finite_integral_homology f K b).of_homotopyEquiv
    (stratumFibreHomotopyEquiv f K b).symm

/-- Its integral homology vanishes above a finite bound. -/
theorem facePreimage_integral_homology_bounded {s : Finset J} (f : I → J)
    (K : PreAbstractSimplicialComplex I) (b : FaceInterior s) :
    ∃ d : ℕ, VanishingAbove (FacePreimage f (realization K) s) d :=
  ⟨_, (integral_homology_vanishingAbove f K b).of_homotopyEquiv
    (stratumFibreHomotopyEquiv f K b).symm⟩

/-- Finite-dimensional real singular cohomology over the whole face interior. -/
theorem finite_facePreimage_real_cochain_homology {s : Finset J} (f : I → J)
    (K : PreAbstractSimplicialComplex I) (b : FaceInterior s) (n : ℕ) :
    Module.Finite ℝ ((CupProduct.cochainComplex ℝ
      (TopCat.toSSet.obj (TopCat.of (FacePreimage f (realization K) s)))).homology n) :=
  (finite_facePreimage_integral_homology f K b).real_cochain_homology_finite n

/-- A uniform upper bound on the actual real singular cochain cohomology. -/
theorem bounded_facePreimage_real_cochain_homology {s : Finset J} (f : I → J)
    (K : PreAbstractSimplicialComplex I) (b : FaceInterior s) :
    ∃ d : ℕ, ∀ n : ℕ, d ≤ n → CategoryTheory.Limits.IsZero
      ((CupProduct.cochainComplex ℝ
        (TopCat.toSSet.obj (TopCat.of (FacePreimage f (realization K) s)))).homology n) := by
  obtain ⟨d, hd⟩ := facePreimage_integral_homology_bounded f K b
  exact ⟨d, fun n hn => hd.real_cochain_homology_isZero n hn⟩

end FibreNerve

end Submission.Lib.HS304SimplicialFibreGeometry
