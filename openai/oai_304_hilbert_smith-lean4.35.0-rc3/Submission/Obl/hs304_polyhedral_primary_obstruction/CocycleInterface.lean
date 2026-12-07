module

public import Submission.Obl.hs304_polyhedral_primary_obstruction.SimplexQuotient

@[expose] public section

namespace Submission.Obl.hs304_polyhedral_primary_obstruction

noncomputable section

abbrev rationalSingularComplex (X : Type) [TopologicalSpace X] :=
  ((AlgebraicTopology.singularChainComplexFunctor.{0, 0, 1} (ModuleCat.{0} ℚ)).obj
    (ModuleCat.of ℚ ℚ)).obj (TopCat.of X)

abbrev RationalChains (X : Type) [TopologicalSpace X] (n : ℕ) :=
  (rationalSingularComplex X).X n

def rationalSimplexGenerator {X : Type} [TopologicalSpace X] {n : ℕ}
    (σ : C(Simplex n, X)) : RationalChains X n :=
  (@SSet.ιChainComplex (ModuleCat.{0} ℚ) inferInstance inferInstance inferInstance
    (TopCat.toSSet.obj (TopCat.of X)) (ModuleCat.of ℚ ℚ) n
    ((TopCat.toSSetObjEquiv (TopCat.of X)
      (Opposite.op (SimplexCategory.mk n))).symm σ)) (1 : ℚ)

def NormalizedCochain (d : ℕ) {Y : Type} [TopologicalSpace Y] (y : Y)
    (e : HomotopyGroup.Pi (d + 2) Y y ≃* Multiplicative ℚ)
    (q : C(Cube (d + 2), Simplex (d + 2)))
    (c : RationalChains Y (d + 2) →ₗ[ℚ] ℚ) : Prop :=
  ∀ (σ : C(Simplex (d + 2), Y)) (f : GenLoop (Fin (d + 2)) Y y),
    (∀ t, f t = σ (q t)) →
      c (rationalSimplexGenerator σ) = Multiplicative.toAdd (e (Quotient.mk' f))

theorem normalizedCochain_prefix {d : ℕ} {Y : Type} [TopologicalSpace Y] (y : Y)
    (e : HomotopyGroup.Pi (d + 2) Y y ≃* Multiplicative ℚ)
    (q : C(Cube (d + 2), Simplex (d + 2)))
    (hq : q = prefixQuotient (d + 2))
    (c : RationalChains Y (d + 2) →ₗ[ℚ] ℚ) (hc : NormalizedCochain d y e q c)
    (σ : C(Simplex (d + 2), Y)) (hσ : ∀ s ∈ simplexBoundary (d + 2), σ s = y) :
    c (rationalSimplexGenerator σ) =
      Multiplicative.toAdd (e (Quotient.mk' (basedPrefixLoop y σ hσ))) := by
  apply hc σ (basedPrefixLoop y σ hσ)
  intro t
  rw [hq]
  rfl

def normalizedCochain_nullHomotopy {d : ℕ} {Y : Type} [TopologicalSpace Y] (y : Y)
    (e : HomotopyGroup.Pi (d + 2) Y y ≃* Multiplicative ℚ)
    (q : C(Cube (d + 2), Simplex (d + 2)))
    (hq : q = prefixQuotient (d + 2))
    (c : RationalChains Y (d + 2) →ₗ[ℚ] ℚ) (hc : NormalizedCochain d y e q c)
    (σ : C(Simplex (d + 2), Y)) (hσ : ∀ s ∈ simplexBoundary (d + 2), σ s = y)
    (hz : c (rationalSimplexGenerator σ) = 0) :
    σ.HomotopyRel (ContinuousMap.const (Simplex (d + 2)) y) (simplexBoundary (d + 2)) :=
  basedSimplexNullHomotopy_of_normalized_zero (d + 1) y e σ hσ
    (c (rationalSimplexGenerator σ)) (normalizedCochain_prefix y e q hq c hc σ hσ) hz

theorem normalizedCochain_realizes {d : ℕ} {Y : Type} [TopologicalSpace Y] (y : Y)
    (e : HomotopyGroup.Pi (d + 2) Y y ≃* Multiplicative ℚ)
    (q : C(Cube (d + 2), Simplex (d + 2)))
    (hq : q = prefixQuotient (d + 2))
    (c : RationalChains Y (d + 2) →ₗ[ℚ] ℚ) (hc : NormalizedCochain d y e q c) (a : ℚ) :
    ∃ σ : C(Simplex (d + 2), Y), (∀ s ∈ simplexBoundary (d + 2), σ s = y) ∧
      c (rationalSimplexGenerator σ) = a := by
  obtain ⟨σ, hσ, ha⟩ := exists_basedSimplex_rational_value (d + 1) y e a
  exact ⟨σ, hσ, (normalizedCochain_prefix y e q hq c hc σ hσ).trans ha⟩

def normalizedCochain_homotopy {d : ℕ} {Y : Type} [TopologicalSpace Y] (y : Y)
    (e : HomotopyGroup.Pi (d + 2) Y y ≃* Multiplicative ℚ)
    (q : C(Cube (d + 2), Simplex (d + 2))) (hq : q = prefixQuotient (d + 2))
    (c : RationalChains Y (d + 2) →ₗ[ℚ] ℚ) (hc : NormalizedCochain d y e q c)
    (σ τ : C(Simplex (d + 2), Y))
    (hσ : ∀ s ∈ simplexBoundary (d + 2), σ s = y)
    (hτ : ∀ s ∈ simplexBoundary (d + 2), τ s = y)
    (heq : c (rationalSimplexGenerator σ) = c (rationalSimplexGenerator τ)) :
    σ.HomotopyRel τ (simplexBoundary (d + 2)) := by
  apply basedSimplexHomotopy_of_class_eq y σ τ hσ hτ
  apply e.injective
  apply Multiplicative.toAdd.injective
  exact (normalizedCochain_prefix y e q hq c hc σ hσ).symm.trans
    (heq.trans (normalizedCochain_prefix y e q hq c hc τ hτ))

end

end Submission.Obl.hs304_polyhedral_primary_obstruction
