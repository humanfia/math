import Submission.Obl.hs304_compact_bidual_surjective.Characters
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Haar integrals of circle characters
-/

namespace Submission.Obl.hs304_compact_bidual_surjective

open Set MeasureTheory MeasureTheory.Measure

noncomputable section

section CharacterIntegral

variable {K : Type*} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
  [MeasurableSpace K] [BorelSpace K]

/-- The Haar integral of a nontrivial character vanishes, by translation. -/
theorem integral_character_eq_zero {μ : Measure K} [IsMulLeftInvariant μ]
    (χ : PontryaginDual K) (hχ : χ ≠ 1) :
    (∫ x, (χ x : ℂ) ∂μ) = 0 := by
  obtain ⟨g, hg⟩ : ∃ g : K, χ g ≠ 1 := by
    by_contra h
    apply hχ
    apply PontryaginDual.ext
    intro x
    exact not_not.mp ((not_exists.mp h) x)
  have hmul : (χ g : ℂ) * (∫ x, (χ x : ℂ) ∂μ) = ∫ x, (χ x : ℂ) ∂μ := by
    rw [← integral_const_mul]
    simpa only [map_mul, Circle.coe_mul] using
      integral_mul_left_eq_self (μ := μ) (fun x => (χ x : ℂ)) g
  have hzero : ((χ g : ℂ) - 1) * (∫ x, (χ x : ℂ) ∂μ) = 0 := by
    rw [sub_mul, one_mul, hmul, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left
    (sub_ne_zero.mpr fun h => hg (Circle.coe_eq_one.mp h))

end CharacterIntegral

variable {K : Type*} [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]

/-- Integration of complex continuous functions as a bounded linear functional. -/
def integralFunctional (μ : Measure K) [IsFiniteMeasure μ] : C(K, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x, f x ∂μ
      map_add' := fun f g => integral_add
        (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      map_smul' := fun c f => integral_smul c f }
    (μ.real univ) (fun f => by
      change ‖∫ x, f x ∂μ‖ ≤ μ.real univ * ‖f‖
      simpa only [mul_comm] using
        norm_integral_le_of_norm_le_const (μ := μ)
          (Filter.Eventually.of_forall fun x => f.norm_coe_le_norm x))

theorem integralFunctional_apply (μ : Measure K) [IsFiniteMeasure μ] (f : C(K, ℂ)) :
    integralFunctional μ f = ∫ x, f x ∂μ := rfl

/-- Equality of Haar averages can be checked on a separating group of characters. -/
theorem integral_comp_eq_of_characters
    {X : Type*} [CommGroup X] [TopologicalSpace X] [CompactSpace X]
    (μ : Measure K) [IsFiniteMeasure μ]
    (a b : C(K, X)) (Γ : Subgroup (PontryaginDual X))
    (hsep : ∀ x y : X, x ≠ y →
      ∃ χ : Γ, (χ : PontryaginDual X) x ≠ (χ : PontryaginDual X) y)
    (heq : ∀ χ : Γ, (∫ k, ((χ : PontryaginDual X) (a k) : ℂ) ∂μ) =
      ∫ k, ((χ : PontryaginDual X) (b k) : ℂ) ∂μ)
    (f : C(X, ℂ)) : (∫ k, f (a k) ∂μ) = ∫ k, f (b k) ∂μ := by
  let A : C(X, ℂ) →L[ℂ] ℂ :=
    (integralFunctional μ).comp (ContinuousMap.compCLM ℂ ℂ a)
  let B : C(X, ℂ) →L[ℂ] ℂ :=
    (integralFunctional μ).comp (ContinuousMap.compCLM ℂ ℂ b)
  have hspan : Submodule.span ℂ (range fun χ : Γ => characterFunction (χ : PontryaginDual X)) ≤
      LinearMap.eqLocus A.toLinearMap B.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨χ, rfl⟩
    exact heq χ
  have hclosed : IsClosed (LinearMap.eqLocus A.toLinearMap B.toLinearMap : Set C(X, ℂ)) :=
    isClosed_eq A.continuous B.continuous
  have htop := Submodule.topologicalClosure_minimal _ hspan hclosed
  rw [character_span_dense Γ hsep] at htop
  exact htop (Submodule.mem_top : f ∈ (⊤ : Submodule ℂ C(X, ℂ)))

end

end Submission.Obl.hs304_compact_bidual_surjective
