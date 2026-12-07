-- From o098/x0227 at 2d2e165.
-- Adapted from o035/x0177, LevelExpansions.lean at 1ce2afd.
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.ModularReduction
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.FractionSpecialization
import Submission.Lib.PrimeLevelModularUnit
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
open Submission.Lib.ModularCuspChart Submission.Lib.ModularPolynomialChart
open Submission.Lib.CuspidalRootObstruction Submission.Lib.PrimeLevelModularUnit
open Submission.Lib.PrimeModularPolynomial
open scoped PowerSeries
noncomputable section
abbrev CuspSeriesField := FractionRing BaseRing⟦X⟧
abbrev LevelSeriesField (p : ℕ) [Fact p.Prime] := FractionRing (ZMod p)⟦X⟧
def integerSeries : ℤ⟦X⟧ →+* CuspSeriesField :=
  (algebraMap BaseRing⟦X⟧ CuspSeriesField).comp (PowerSeries.map (Int.castRingHom BaseRing))
theorem integerSeries_injective : Function.Injective integerSeries :=
  (IsFractionRing.injective BaseRing⟦X⟧ CuspSeriesField).comp
    (PowerSeries.map_injective (Int.castRingHom BaseRing) Int.cast_injective)
variable (p : ℕ) [hp : Fact p.Prime]
def residueSeries : ℤ⟦X⟧ →+* LevelSeriesField p :=
  (algebraMap (ZMod p)⟦X⟧ (LevelSeriesField p)).comp (PowerSeries.map (Int.castRingHom (ZMod p)))
abbrev levelSeriesGraph := fractionSpecialization integerSeries (residueSeries p)
/-- Residue of the width-one j-invariant. -/
def levelJ := (residueSeries p reciprocalInt)⁻¹
private theorem residue_reciprocal_ne : residueSeries p reciprocalInt ≠ 0 := by
  intro h
  have e := congrArg (residueSeries p) reciprocalInt_mul
  rw [map_mul,h,zero_mul] at e
  exact PowerSeries.X_ne_zero (R := ZMod p) (IsFractionRing.injective (ZMod p)⟦X⟧ (LevelSeriesField p) (by
    change (algebraMap (ZMod p)⟦X⟧ _) PowerSeries.X = (algebraMap (ZMod p)⟦X⟧ _) 0
    rw [← PowerSeries.map_X (Int.castRingHom (ZMod p)), map_zero]
    exact e.symm))
theorem levelJ_transcendental : Transcendental (ZMod p) (levelJ p) := by
  let r := PowerSeries.map (Int.castRingHom (ZMod p))
  have hr : r reciprocalInt ≠ 0 := fun h => residue_reciprocal_ne p (by
    change (algebraMap (ZMod p)⟦X⟧ _) (r _) = 0; rw [h,map_zero])
  have ht : Transcendental (ZMod p) (r reciprocalInt) := by
    intro h
    obtain ⟨c,hc,d,e⟩ := h.exists_ne_zero_dvd (mem_nonZeroDivisors_iff_ne_zero.mpr hr)
    apply hc
    have hc₀ : PowerSeries.constantCoeff (r reciprocalInt) = 0 := by simp [r,reciprocalInt]
    simpa [hc₀] using congrArg PowerSeries.constantCoeff e
  have h := (transcendental_algebraMap_iff
    (IsFractionRing.injective (ZMod p)⟦X⟧ (LevelSeriesField p))).mpr ht
  exact fun e => h (IsAlgebraic.inv_iff.mp e)
theorem residueSeries_expand (z : ℤ⟦X⟧) :
    residueSeries p (PowerSeries.expand p (NeZero.ne p) z) = (residueSeries p z)^p := by
  let r := PowerSeries.map (Int.castRingHom (ZMod p))
  let i := algebraMap (ZMod p)⟦X⟧ (LevelSeriesField p)
  change i (PowerSeries.map _ (PowerSeries.expand p _ z)) = (i (r z))^p
  rw [PowerSeries.map_expand, ← map_pow]
  exact congrArg i (by simpa only [ZMod.card] using FiniteField.PowerSeries.expand_card (r z))
/-- The two marked coordinates specialize to j and its Frobenius power on
the width-one component. -/
theorem level_j_expansions :
    ((jBase p).val, levelJ p) ∈ levelSeriesGraph p ∧
    ((jTarget p).val, (levelJ p)^p) ∈ levelSeriesGraph p := by
  have h := specializes_inverse _ _ integerSeries_injective
    (specializes_image integerSeries (residueSeries p) reciprocalInt) (residue_reciprocal_ne p)
  have e : integerSeries reciprocalInt = algebraMap BaseRing⟦X⟧ _ invJ :=
    congrArg (algebraMap BaseRing⟦X⟧ CuspSeriesField) cast_reciprocalInt
  refine ⟨by change ((algebraMap BaseRing⟦X⟧ _ invJ)⁻¹,_) ∈ _; rwa [← e],?_⟩
  let z := PowerSeries.expand p (NeZero.ne p) reciprocalInt
  have s : residueSeries p z = (residueSeries p reciprocalInt)^p := residueSeries_expand p _
  have H := specializes_inverse _ _ integerSeries_injective (specializes_image _ (residueSeries p) z)
    (s ▸ pow_ne_zero p (residue_reciprocal_ne p))
  have es : integerSeries z = algebraMap BaseRing⟦X⟧ _ (PowerSeries.expand p (NeZero.ne p) invJ) := by
    change algebraMap BaseRing⟦X⟧ _ (PowerSeries.map _ (PowerSeries.expand p _ _)) = _
    rw [PowerSeries.map_expand,cast_reciprocalInt]
  rw [es,s,← inv_pow,PowerSeries.expand_apply] at H
  exact H
/-- The nonzero residue of the reciprocal discriminant ratio on its
width-one branch. -/
def levelDeltaRatio := ((residueSeries p deltaInt)^(p-1))⁻¹
private theorem residue_delta_ne : residueSeries p deltaInt ≠ 0 := by
  rw [deltaInt_eq_X_mul_deltaTail,map_mul]
  apply mul_ne_zero
  · change algebraMap (ZMod p)⟦X⟧ (LevelSeriesField p) (PowerSeries.map (Int.castRingHom (ZMod p)) PowerSeries.X) ≠ 0
    rw [PowerSeries.map_X]
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr PowerSeries.X_ne_zero
  · have h : IsUnit deltaTail := PowerSeries.isUnit_iff_constantCoeff.mpr (constantCoeff_deltaTail ▸ isUnit_one)
    exact (h.map (residueSeries p)).ne_zero
theorem levelDeltaRatio_ne : levelDeltaRatio p ≠ 0 := inv_ne_zero (pow_ne_zero _ (residue_delta_ne p))
theorem discriminant_unit_specializes :
    ((fieldUnit p).val,(residueSeries p deltaInt)^(p-1)) ∈ levelSeriesGraph p := by
  let r := residueSeries p
  let z := PowerSeries.expand p (NeZero.ne p) deltaInt
  have hz := specializes_image integerSeries r z
  have hd := specializes_inverse integerSeries r integerSeries_injective (specializes_image _ r deltaInt)
    (residue_delta_ne p)
  have H := (levelSeriesGraph p).mul_mem hz hd
  change (integerSeries z*(integerSeries deltaInt)⁻¹, r z*(r deltaInt)⁻¹) ∈ _ at H
  rw [← unit_integral_expansion,discrRatio,map_div₀,intSeriesEmbedding_apply,intSeriesEmbedding_apply,
    div_eq_mul_inv]
  have e : r z*(r deltaInt)⁻¹ = (r deltaInt)^(p-1) := by
    have ep : (r deltaInt)^p = (r deltaInt)^(p-1)*r deltaInt := by
      rw [← pow_succ,Nat.sub_add_cancel hp.out.pos]
    rw [show r z = (r deltaInt)^p from residueSeries_expand p deltaInt, ep,
      mul_assoc, mul_inv_cancel₀ (residue_delta_ne p),mul_one]
  rw [e] at H
  exact H
def inverseDiscriminant := (fieldUnit p)⁻¹
def scaledDiscriminant := (p : functionField p)^12*fieldUnit p
/-- On the two vertical branches the integral factors of p¹² have
interchanged zero and nonzero expansions. -/
theorem discriminant_pair_expansions (w : functionField p ≃+* functionField p)
    (hw : w (jBase p) = jTarget p) (hw' : w (jTarget p) = jBase p) :
    ((inverseDiscriminant p).val,levelDeltaRatio p) ∈ levelSeriesGraph p ∧
    ((scaledDiscriminant p).val,0) ∈ levelSeriesGraph p ∧
    w (inverseDiscriminant p) = scaledDiscriminant p ∧
    w (scaledDiscriminant p) = inverseDiscriminant p := by
  have h := discriminant_unit_specializes p
  have hd := specializes_inverse _ _ integerSeries_injective h (pow_ne_zero _ (residue_delta_ne p))
  have hπ : ((p:CuspSeriesField), (0:LevelSeriesField p)) ∈ levelSeriesGraph p := by
    have e := natCast_mem (levelSeriesGraph p) p
    have hz : (p:LevelSeriesField p) = 0 := by
      rw [← map_natCast (algebraMap (ZMod p) (LevelSeriesField p)) p,ZMod.natCast_self,map_zero]
    change ((p:CuspSeriesField),(p:LevelSeriesField p)) ∈ _ at e
    rwa [hz] at e
  have H := (levelSeriesGraph p).mul_mem ((levelSeriesGraph p).pow_mem hπ 12) h
  have hf := fricke_fieldUnit p w hw hw'
  refine ⟨hd,?_,?_,?_⟩
  · change ((p:CuspSeriesField)^12*(fieldUnit p).val,0) ∈ _
    simpa using H
  · exact (map_inv₀ w _).trans (inv_eq_of_mul_eq_one_left hf)
  · rw [scaledDiscriminant,map_mul,map_pow,map_natCast]
    exact eq_inv_of_mul_eq_one_left (by rw [mul_right_comm]; exact hf)
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
