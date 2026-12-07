-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/SimplicialComplex/OrderedRealizationEuler.lean, DifferentialGeometry/Topology/SimplicialComplex/GeometricEulerCharacteristic.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.SimplicialComplex.OrderedSimplicialSet
import Submission.DG.Topology.SimplicialComplex.EulerCharacteristic
import Submission.DG.Topology.SimplicialSet.RealizationEulerCharacteristic
import Mathlib.SetTheory.Cardinal.Order
import Submission.DG.Topology.SimplicialComplex.GeometricRealizationHomeomorphism

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/SimplicialComplex/OrderedRealizationEuler.lean ======
section


set_option autoImplicit false
noncomputable section
open CategoryTheory
namespace DifferentialGeometry.Topology.SimplicialComplex
universe u
variable {ι : Type u} [LinearOrder ι] (K : PreAbstractSimplicialComplex ι) [Finite K.faces]


theorem card_orderedSimplicialSet_nonDegenerate (n : ℕ) :
    Nat.card ((orderedSimplicialSet K).nonDegenerate n) = (facesOfCard K (n + 1)).card := by
  let e : {s : Finset ι // s ∈ K ∧ s.card = n + 1} ≃ (facesOfCard K (n + 1)) :=
    Equiv.subtypeEquivRight (fun _ => (mem_facesOfCard K).symm)
  rw [Nat.card_congr ((orderedNondegenerateFaceEquiv K n).trans e), Nat.card_eq_fintype_card]
  exact Fintype.card_coe _

theorem eulerChar_orderedRealization_eq_faceEulerChar (k : Type u) [Field k] :
    DifferentialGeometry.Homology.eulerChar k (SSet.toTop.obj (orderedSimplicialSet K)) = faceEulerChar K := by
  classical
  let d := (Set.toFinite K.faces).toFinset.sup Finset.card
  have hd : ∀ s ∈ K, s.card ≤ d := by
    intro s hs
    exact Finset.le_sup (f := Finset.card) ((Set.toFinite K.faces).mem_toFinset.mpr hs)
  have : (orderedSimplicialSet K).HasDimensionLT d := orderedSimplicialSet_hasDimensionLT K d hd
  rw [DifferentialGeometry.SSet.eulerChar_realization_eq_sum_card_nonDegenerate k _ d,
    faceEulerChar_eq_sum K d hd, Finset.sum_range_succ']
  simp only [pow_zero, facesOfCard_zero, Finset.card_empty, Nat.cast_zero, mul_zero, add_zero]
  apply Finset.sum_congr rfl
  intro n _
  rw [card_orderedSimplicialSet_nonDegenerate, pow_succ]
  ring

theorem finiteHomologyType_orderedRealization (k : Type u) [Field k] :
    DifferentialGeometry.Homology.finiteHomologyType k (SSet.toTop.obj (orderedSimplicialSet K)) :=
  DifferentialGeometry.SSet.finiteHomologyType_realization k (orderedSimplicialSet K)

end DifferentialGeometry.Topology.SimplicialComplex
end
end
-- ====== end DifferentialGeometry/Topology/SimplicialComplex/OrderedRealizationEuler.lean ======

-- ====== begin DifferentialGeometry/Topology/SimplicialComplex/GeometricEulerCharacteristic.lean ======
section


set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.Topology.SimplicialComplex
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
  (k : Type u) [Field k]

theorem finiteHomologyType_geometricSpace :
    DifferentialGeometry.Homology.finiteHomologyType k (TopCat.of K.space) := by
  classical
  let := linearOrderOfSTO (WellOrderingRel : E → E → Prop)
  exact (DifferentialGeometry.Homology.finiteHomologyType_iff_of_homeomorph k
    (Y := TopCat.of K.space) (geometricRealizationHomeomorphism K)).mp
    (finiteHomologyType_orderedRealization K.toPreAbstractSimplicialComplex k)

theorem eulerChar_geometricSpace_eq_faceEulerChar :
    DifferentialGeometry.Homology.eulerChar k (TopCat.of K.space) =
      faceEulerChar K.toPreAbstractSimplicialComplex := by
  classical
  let := linearOrderOfSTO (WellOrderingRel : E → E → Prop)
  exact (DifferentialGeometry.Homology.eulerChar_eq_of_homeomorph k
    (Y := TopCat.of K.space) (geometricRealizationHomeomorphism K)).symm.trans
    (eulerChar_orderedRealization_eq_faceEulerChar K.toPreAbstractSimplicialComplex k)

theorem eulerChar_geometricSpace_eq_of_coefficients (l : Type u) [Field l] :
    DifferentialGeometry.Homology.eulerChar k (TopCat.of K.space) =
      DifferentialGeometry.Homology.eulerChar l (TopCat.of K.space) := by
  rw [eulerChar_geometricSpace_eq_faceEulerChar, eulerChar_geometricSpace_eq_faceEulerChar]

end DifferentialGeometry.Topology.SimplicialComplex
end
end
-- ====== end DifferentialGeometry/Topology/SimplicialComplex/GeometricEulerCharacteristic.lean ======
