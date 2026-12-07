import Submission.Obl.Mazur__normalized_finite_j_open_smooth.CoverDescent
import Submission.Obl.Mazur__normalized_finite_j_open_smooth.ChartField
import Submission.Obl.Mazur__normalized_finite_j_open_smooth.LegendreEmbedding
namespace Submission.Obl.Mazur__normalized_finite_j_open_smooth
open Polynomial
open scoped TensorProduct
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartCusps
noncomputable section
/-- A generically tame Galois Legendre base change suffices on every fiber
where the Legendre parameter ring is a normal domain. -/
theorem normal_j_fiber_of_legendre (p : ℕ) [Fact p.Prime] (hp : 5 < p)
    (k D K E : Type*) [Field k] [Algebra BaseRing k]
    [CommRing D] [IsDomain D] [IsIntegrallyClosed D]
    [Algebra BaseRing D] [Algebra BaseRing[X] D] [IsScalarTower BaseRing BaseRing[X] D]
    [Algebra.IsIntegral BaseRing[X] D] [IsDomain (k ⊗[BaseRing] D)]
    [IsIntegrallyClosed (k ⊗[BaseRing] D)]
    [Field K] [Field E] [CharZero E] [Algebra BaseRing[X] K] [IsFractionRing BaseRing[X] K]
    [Algebra D E] [IsFractionRing D E] [Algebra BaseRing[X] E] [Algebra K E]
    [IsScalarTower BaseRing[X] K E] [IsScalarTower BaseRing[X] D E]
    [FiniteDimensional K E] [IsGalois K E] (hdeg : IsUnit (Module.finrank K E : BaseRing))
    (t : D) (ht : IsUnit t) (ht' : IsUnit (1-t)) (c : E →+* ℂ)
    (htr : Transcendental ℚ (algebraMap D E t))
    (hJ : algebraMap K E (algebraMap BaseRing[X] K X) = legendreJ (algebraMap D E t)) :
    IsReduced (k ⊗[BaseRing] (jIntegralAlgebra p)) ∧
      IsIntegrallyClosed (k ⊗[BaseRing] (jIntegralAlgebra p)) := by
  obtain ⟨f,hf,hs,hemb⟩ := legendre_periodic_cover (algebraMap BaseRing D) t ht ht' p hp
  let G := f.map (algebraMap D E)
  let F := G.SplittingField
  let ψ := (algebraMap E F).comp (algebraMap D E)
  let : Algebra E ℂ := c.toAlgebra
  let ψc : F →+* ℂ := (IsAlgClosed.lift (R := E)).toRingHom
  have htr' : Transcendental ℚ (ψ t) := fun h => htr
    ((isAlgebraic_algHom_iff (algebraMap E F).toRatAlgHom (algebraMap E F).injective).mp h)
  have hsplit : (f.map ψ).Splits := by
    have h : (G.map (algebraMap E F)).Splits := IsSplittingField.splits F G
    change ((f.map (algebraMap D E)).map (algebraMap E F)).Splits at h
    rwa [map_map] at h
  obtain ⟨φ,hφ⟩ := hemb F ψc ψ htr' hsplit
  have hφ' : φ (sourceParameter p)⁻¹ = algebraMap K F (algebraMap BaseRing[X] K X) := by
    rw [hφ,IsScalarTower.algebraMap_apply K E F,hJ]
    simp only [legendreJ,map_div₀,map_mul,map_pow,map_sub,map_add,map_one,map_ofNat,ψ,
      RingHom.comp_apply]
  obtain ⟨hAlg,hTower,⟨ι⟩⟩ := exists_j_field_algebra p K F φ hφ'
  exact normal_fiber_of_tame_splitting BaseRing k BaseRing[X] D K E (functionField p) F
    hdeg f hf hs ι
end
end Submission.Obl.Mazur__normalized_finite_j_open_smooth
