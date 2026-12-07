import Submission.Lib.CuspDiskDescent.FiveAdicCusp
import Submission.Lib.PrimeChartNormalization
import Mathlib.RingTheory.WittVector.Compare
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.WittVector.Complete
namespace Submission.Obl.Mazur__raynaud_faithfully_flat_at_five
open AlgebraicGeometry CategoryTheory IsLocalRing
open Submission.Lib.ModularCuspChart
local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
abbrev WittBase := WittVector 5 (AlgebraicClosure (ZMod 5))
noncomputable def toWitt : BaseRing →+* WittBase :=
  (WittVector.map (algebraMap (ZMod 5) (AlgebraicClosure (ZMod 5)))).comp
    ((WittVector.equiv 5).symm.toRingHom.comp Lib.CuspDiskDescent.toFiveAdic)
theorem toWitt_injective : Function.Injective toWitt :=
  (WittVector.map_injective _ (algebraMap (ZMod 5) _).injective).comp
    ((WittVector.equiv 5).symm.injective.comp Lib.CuspDiskDescent.toFiveAdic_injective)
theorem witt_charZero : CharZero WittBase := charZero_of_injective_ringHom toWitt_injective
theorem witt_uniformizer : Irreducible (5 : WittBase) := WittVector.irreducible 5
theorem witt_unit (m : ℕ) (hm : ¬5 ∣ m) : IsUnit (m : WittBase) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  change (WittVector.constantCoeff : WittBase →+* _) (m : WittBase) ≠ 0
  rw [map_natCast]
  exact fun h ↦ hm ((CharP.cast_eq_zero_iff _ 5 m).mp h)
theorem witt_residue_algClosed : IsAlgClosed (ResidueField WittBase) := by
  let e : ResidueField WittBase ≃+* AlgebraicClosure (ZMod 5) :=
    (Ideal.quotEquivOfEq witt_uniformizer.maximalIdeal_eq).trans WittVector.quotientPEquiv
  exact IsAlgClosed.of_ringEquiv _ _ e.symm
theorem toWitt_faithfullyFlat : toWitt.FaithfullyFlat := by
  let := Lib.PrimeChartNormalization.baseRing_isDiscreteValuationRing
  let := toWitt.toAlgebra
  have hi : Module.IsTorsionFree BaseRing WittBase :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr toWitt_injective
  have : Module.Flat BaseRing WittBase := by
    rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, ← Submodule.isTorsionFree_iff_torsion_eq_bot]
    exact hi
  have hm : maximalIdeal BaseRing = Ideal.span {(5 : BaseRing)} := by
    have : (Rat.padicValuation 5).IsNontrivial := by
      obtain ⟨x, hx⟩ := Rat.surjective_padicValuation 5 (WithZero.exp (1 : ℤ))
      exact ⟨x, hx ▸ WithZero.exp_ne_zero, by rw [hx, ← WithZero.exp_zero, ne_eq, WithZero.exp_injective.eq_iff]; decide⟩
    apply Valuation.IsUniformizer.is_generator
    rw [Valuation.IsUniformizer.iff, Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective
      (Rat.surjective_padicValuation 5)]
    exact Rat.padicValuation_self 5
  have : IsLocalHom toWitt := ((local_hom_tfae toWitt).out 1 4).mpr (by
    rw [hm, Ideal.span_le]
    exact Set.singleton_subset_iff.mpr (show toWitt 5 ∈ maximalIdeal WittBase by
      rw [map_ofNat]; exact witt_uniformizer.not_isUnit))
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom
end Submission.Obl.Mazur__raynaud_faithfully_flat_at_five
