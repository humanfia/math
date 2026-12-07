import Submission.Obl.hs304_acyclic_base_mapping_fiber_homology.Comparison
import Submission.Obl.hs304_acyclic_base_mapping_fiber_homology.RowCollapse
import Submission.Obl.hs304_acyclic_base_mapping_fiber_homology.LoopTopology
import Submission.Obl.hs304_postnikov_mapping_fiber_homotopy.FiberFibration

/-!
The exact o099 model is needed only through its two rational second pages.
Its identity-map instance proves loop acyclicity; its original-map instance
then collapses along the bottom row.
-/

namespace Submission.Obl.hs304_acyclic_base_mapping_fiber_homology

open CategoryTheory Limits AlgebraicTopology
open scoped TensorProduct
open Submission.Lib.HS304BicomplexChains

noncomputable section

structure RationalDressData (X B : TopCat.{0}) (b : B) (f : ContinuousMap X B) where
  complex : RationalBicomplex
  column : ∀ p q : ℕ, secondPage complex p q ≅
    rationalHomology X (rationalHomology (TopCat.of (Path b b)) (ModuleCat.of ℚ ℚ) q) p
  rowVanishing : ∀ p q : ℕ, 0 < p → Subsingleton (secondPage complex.flip p q)
  rowZero : ∀ n : ℕ, secondPage complex.flip 0 n ≅
    rationalHomology (TopCat.of {z : X × ContinuousMap ↥unitInterval B //
      z.2 0 = f z.1 ∧ z.2 1 = b}) (ModuleCat.of ℚ ℚ) n

lemma loopAcyclicFromDressData (B : TopCat.{0}) [SimplyConnectedSpace B] (b : B)
    (hB : ∀ q : ℕ, Subsingleton (rationalHomology B (ModuleCat.of ℚ ℚ) (q + 1)))
    (M : RationalDressData B B b (ContinuousMap.id B)) (q : ℕ) :
    Subsingleton (rationalHomology (TopCat.of (Path b b)) (ModuleCat.of ℚ ℚ) (q + 1)) := by
  let P := {z : B × ContinuousMap ↥unitInterval B // z.2 0 = z.1 ∧ z.2 1 = b}
  have : ContractibleSpace P :=
    Submission.Obl.hs304_postnikov_mapping_fiber_homotopy.HomotopyFiber.contractibleSpace_pathFiber b
  have := contractibleRationalHomology P (q + 1) (by omega)
  let i := comparisonOfBicomplex B (TopCat.of (Path b b)) (TopCat.of P) hB
    M.complex M.column M.rowVanishing M.rowZero (q + 1)
  exact ModuleCat.subsingleton_of_isZero ((ModuleCat.isZero_of_subsingleton _).of_iso i)

/-- The final argument only needs the rational models of id_B and f. -/
def comparisonFromRationalDressData
    (X B : TopCat.{0}) [SimplyConnectedSpace B] (b : B) (f : ContinuousMap X B)
    (hB : ∀ q : ℕ, Subsingleton (rationalHomology B (ModuleCat.of ℚ ℚ) (q + 1)))
    (baseModel : RationalDressData B B b (ContinuousMap.id B))
    (fiberModel : RationalDressData X B b f) (n : ℕ) :
    rationalHomology (TopCat.of {z : X × ContinuousMap ↥unitInterval B //
      z.2 0 = f z.1 ∧ z.2 1 = b}) (ModuleCat.of ℚ ℚ) n ≅
      rationalHomology X (ModuleCat.of ℚ ℚ) n := by
  let L := TopCat.of (Path b b)
  have hL := loopAcyclicFromDressData B b hB baseModel
  have hRows (p q : ℕ) (hq : 0 < q) :
      Subsingleton (secondPage fiberModel.complex p q) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq)
    have := hL k
    have : Subsingleton ((MonoidalCategory.tensorLeft
        (rationalHomology L (ModuleCat.of ℚ ℚ) (k + 1))).obj
        (rationalHomology X (ModuleCat.of ℚ ℚ) p)) := by
      change Subsingleton (_ ⊗[ℚ] _)
      infer_instance
    have hzero := (ModuleCat.isZero_of_subsingleton _).of_iso
      (coefficientTensorIso X (rationalHomology L (ModuleCat.of ℚ ℚ) (k + 1)) p).symm
    exact ModuleCat.subsingleton_of_isZero (hzero.of_iso (fiberModel.column p (k + 1)))
  letI : PathConnectedSpace (Path b b) := loopSpacePathConnected B b
  let coeff := connected_coefficient_zero_iso L (ModuleCat.of ℚ ℚ)
  let eCoefficient : rationalHomology X
      (rationalHomology L (ModuleCat.of ℚ ℚ) 0) n ≅
      rationalHomology X (ModuleCat.of ℚ ℚ) n :=
    ((singularHomologyFunctor (ModuleCat.{0} ℚ) n).mapIso coeff).app X
  letI := downNatTotalSymmetry
  let eTotal : (total fiberModel.complex).homology n ≅
      secondPage fiberModel.complex.flip 0 n :=
    (HomologicalComplex.homologyFunctor _ _ n).mapIso
      (fiberModel.complex.totalFlipIso (ComplexShape.down ℕ)).symm ≪≫
      zeroColumnCollapse fiberModel.complex.flip fiberModel.rowVanishing n
  exact (fiberModel.rowZero n).symm ≪≫ eTotal.symm ≪≫
    bottomRowCollapse fiberModel.complex hRows n ≪≫ fiberModel.column n 0 ≪≫ eCoefficient

end

end Submission.Obl.hs304_acyclic_base_mapping_fiber_homology
