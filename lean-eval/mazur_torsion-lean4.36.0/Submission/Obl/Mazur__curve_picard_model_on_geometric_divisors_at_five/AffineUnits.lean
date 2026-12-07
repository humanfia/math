import Submission.Lib.CurvePicard.Cartier
import Mathlib.RingTheory.Spectrum.Maximal.Localization
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace AffineUnits
open AlgebraicGeometry CategoryTheory
open Submission.Lib.CurvePicard
universe u
noncomputable section
variable {X : Scheme.{u}} [IsIntegral X] {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U]
include hU
theorem of_regular (f : X.functionField) (hf : ∀ (x : X) (_ : x ∈ U),
    f ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range) :
    ∃ a : Γ(X,U), X.germToFunctionField U a = f := by
  let A := Γ(X,U)
  let F := X.functionField
  have : IsDomain A := IsIntegral.component_integral U
  have : IsFractionRing A F := functionField_isFractionRing_of_isAffineOpen X U hU
  change f ∈ Set.range (algebraMap A F)
  rw [← Algebra.mem_bot, ← PrimeSpectrum.iInf_localization_eq_bot A F, Algebra.mem_iInf]
  intro P
  let x := hU.fromSpec P
  have hx : x ∈ U := by
    change x ∈ (U : Set X)
    rw [← hU.range_fromSpec]
    exact Set.mem_range_self P
  let := X.presheaf.algebra_section_stalk (U := U) ⟨x,hx⟩
  have : IsScalarTower A (X.presheaf.stalk x) F := functionField_isScalarTower X U ⟨x,hx⟩
  have : IsLocalization.AtPrime (X.presheaf.stalk x) P.asIdeal := hU.isLocalization_stalk' P hx
  obtain ⟨v, hv⟩ := hf x hx
  change algebraMap (X.presheaf.stalk x) F v = f at hv
  obtain ⟨⟨a, d⟩, h⟩ := IsLocalization.surj P.asIdeal.primeCompl v
  refine ⟨a, d.val, d.property, ?_⟩
  have hd : algebraMap A F d.val ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A F)).mpr
    (fun e => d.property (e ▸ P.asIdeal.zero_mem))
  have he := congrArg (algebraMap (X.presheaf.stalk x) F) h
  dsimp only [Prod.fst, Prod.snd] at he
  symm
  change _ * _⁻¹ = f
  rw [← div_eq_mul_inv, div_eq_iff hd]
  simpa only [map_mul, ← IsScalarTower.algebraMap_apply A (X.presheaf.stalk x) F, hv] using he.symm
theorem of_stalk_units (f : X.functionFieldˣ) (hf : ∀ (x : X) (_ : x ∈ U),
    f ∈ (rationalUnit x).range) :
    ∃ a : Γ(X,U)ˣ, Units.map (X.germToFunctionField U).hom.toMonoidHom a = f := by
  obtain ⟨a, ha⟩ := of_regular hU f.val (fun x hx => by
    obtain ⟨v, hv⟩ := hf x hx
    exact ⟨v.val, congrArg Units.val hv⟩)
  obtain ⟨b, hb⟩ := of_regular hU (↑f⁻¹ : X.functionField) (fun x hx => by
    obtain ⟨v, hv⟩ := (rationalUnit x).range.inv_mem (hf x hx)
    exact ⟨v.val, congrArg Units.val hv⟩)
  have hab : a * b = 1 := (X.germToFunctionField_injective U) (by rw [map_mul, ha, hb, map_one, Units.mul_inv])
  exact ⟨⟨a,b,hab,(mul_comm b a).trans hab⟩, Units.ext ha⟩
end
end AffineUnits
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
