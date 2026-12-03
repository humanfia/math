-- Adapted from this LOT tree, obligation o028, session x0078,
-- commit 348055ded2c6bb7dd9cdf11a725c021de8f7047a.
-- Original file: Submission/Obl/hs304_fixed_lattice_characters/IntegralCochainEvaluation.lean.
-- Original provenance comments are retained below.
module

public import Mathlib
public import LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
public import Submission.Obl.hs304_as_sphere_homology_detection.ASEval
import all Submission.Obl.hs304_as_sphere_homology_detection.ASEval
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris

/-!
Evaluate native singular cochains on integral chains, with values in any
commutative ring. The native/coordinate simplex equivalence is IMPORTED
from pinned `LeanPool.HopfProblem/HomologyTheory/SingularMayerVietoris.lean`.
-/

public section

namespace Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.SingularCochainSheaf

open CategoryTheory Opposite Mathoverflow1973
open scoped Simplicial
open Submission.Obl.hs304_as_sphere_homology_detection

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

variable (R : Type) [CommRing R] (X : TopCat.{0})

abbrev nativeSimplexHom {n : ℕ} (σ : (TopCat.toSSet.obj X).obj (op ⦋n⦌)) :
    SimplexCategory.toTop.obj ⦋n⦌ ⟶ X := σ.down

/-- The actual image of a native singular simplex. -/
def nativeSimplexRange {n : ℕ} (σ : (TopCat.toSSet.obj X).obj (op ⦋n⦌)) : Set X :=
  Set.range (nativeSimplexHom X σ).hom

private theorem simplexIndex_range (n : ℕ) (σ : FirstHurewicz.SingularSimplex X n) :
    nativeSimplexRange X (FirstHurewicz.simplexIndex X n σ) = Set.range σ := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨FirstHurewicz.toSimplex n z.down, rfl⟩
  · rintro ⟨z, rfl⟩
    refine ⟨ULift.up (FirstHurewicz.ofSimplex n z), ?_⟩
    exact congrArg σ (FirstHurewicz.toSimplex_ofSimplex n z)

/-- A cochain is an integer-linear functional with arbitrary coefficient values. -/
def integralEvaluation (n : ℕ) (c : (TopCat.toSSet.obj X).obj (op ⦋n⦌) → R) :
    FirstHurewicz.Chains X n →ₗ[ℤ] R :=
  FirstHurewicz.chainLift X n (fun σ => c (FirstHurewicz.simplexIndex X n σ))

private theorem integralEvaluation_simplex (n : ℕ)
    (c : (TopCat.toSSet.obj X).obj (op ⦋n⦌) → R)
    (σ : FirstHurewicz.SingularSimplex X n) :
    integralEvaluation R X n c (FirstHurewicz.simplexChain X n σ) =
      c (FirstHurewicz.simplexIndex X n σ) :=
  FirstHurewicz.chainLift_simplex X n _ σ

theorem integralEvaluation_basis (n : ℕ) (c : (TopCat.toSSet.obj X).obj (op ⦋n⦌) → R)
    (σ : (TopCat.toSSet.obj X).obj (op ⦋n⦌)) :
    integralEvaluation R X n c
      ((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℤ ℤ) σ 1) = c σ := by
  obtain ⟨τ, rfl⟩ := (FirstHurewicz.simplexIndexEquiv X n).surjective σ
  exact integralEvaluation_simplex R X n c τ

def cochainOfIntegralFunctional (n : ℕ) (f : FirstHurewicz.Chains X n →ₗ[ℤ] R) :
    (TopCat.toSSet.obj X).obj (op ⦋n⦌) → R :=
  fun σ => f ((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℤ ℤ) σ 1)

theorem integralEvaluation_cochainOfIntegralFunctional (n : ℕ)
    (f : FirstHurewicz.Chains X n →ₗ[ℤ] R) :
    integralEvaluation R X n (cochainOfIntegralFunctional R X n f) = f := by
  apply FirstHurewicz.chainMap_ext X n
  intro σ
  rw [integralEvaluation_simplex]
  rfl

theorem integralEvaluation_injective (n : ℕ) : Function.Injective (integralEvaluation R X n) := by
  intro c d hcd
  funext σ
  exact (integralEvaluation_basis R X n c σ).symm.trans
    ((LinearMap.congr_fun hcd _).trans (integralEvaluation_basis R X n d σ))

theorem integralEvaluation_zero (n : ℕ) : integralEvaluation R X n 0 = 0 := by
  apply FirstHurewicz.chainMap_ext X n
  intro σ
  rw [integralEvaluation_simplex]
  rfl

/-- The native alternating coboundary is evaluation on the native integral
singular boundary, with the actual signs. -/
theorem integralEvaluation_differential (n : ℕ)
    (c : (TopCat.toSSet.obj X).obj (op ⦋n⦌) → R) :
    integralEvaluation R X (n + 1)
        (fun σ => ∑ i : Fin (n + 2), (-1 : R) ^ i.val * c ((TopCat.toSSet.obj X).δ i σ)) =
      (integralEvaluation R X n c).comp
        ((FirstHurewicz.singularComplex X).d (n + 1) n).hom := by
  apply FirstHurewicz.chainMap_ext X (n + 1)
  intro σ
  rw [integralEvaluation_simplex, LinearMap.comp_apply, FirstHurewicz.boundary_simplex,
    map_sum]
  simp only [map_zsmul, integralEvaluation_simplex]
  change (∑ i : Fin (n + 2), (-1 : R) ^ i.val *
      c ((TopCat.toSSet.obj X).δ i (FirstHurewicz.simplexIndex X (n + 1) σ))) = _
  apply Finset.sum_congr rfl
  intro i _
  simpa [zsmul_eq_mul] using congrArg (fun r : R => (-1 : R) ^ i.val * r)
    (congrArg c (FirstHurewicz.simplexIndex_face X n σ i))

/-- Vanishing on small chains is exactly vanishing on all native simplices
whose images lie in one member of the cover. -/
theorem integralEvaluation_smallChains_iff (n : ℕ) (U : X → Set X)
    (c : (TopCat.toSSet.obj X).obj (op ⦋n⦌) → R) :
    smallChains U n ≤ LinearMap.ker (integralEvaluation R X n c) ↔
      ∀ (i : X) (σ : (TopCat.toSSet.obj X).obj (op ⦋n⦌)),
        nativeSimplexRange X σ ⊆ U i → c σ = 0 := by
  constructor
  · intro hc i σ hσ
    obtain ⟨τ, rfl⟩ := (FirstHurewicz.simplexIndexEquiv X n).surjective σ
    have hτ : Set.range τ ⊆ U i := (simplexIndex_range X n τ).symm.le.trans hσ
    have he := hc (simplexChain_mem_smallChains U n τ i hτ)
    exact (integralEvaluation_simplex R X n c τ).symm.trans he
  · intro hc
    apply Submodule.span_le.mpr
    rintro _ ⟨σ, ⟨i, hσ⟩, rfl⟩
    change integralEvaluation R X n c (FirstHurewicz.simplexChain X n σ) = 0
    rw [integralEvaluation_simplex]
    apply hc i
    exact (simplexIndex_range X n σ).le.trans hσ

end

end Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.SingularCochainSheaf
