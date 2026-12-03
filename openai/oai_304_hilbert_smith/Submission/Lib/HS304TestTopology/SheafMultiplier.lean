-- Adapted from: here:o028
import Submission.Lib.HS304CoefficientSheaf
import Submission.Lib.HS304Characters
import Submission.Lib.HS304TestTopology.FiniteRegion

/-!
# Sheet multipliers on actual real coefficient sheaves

A locally constant circle multiplier is an actual real coefficient-sheaf
isomorphism. Its equivariance induces an isomorphism between the character
kernel sheaves. The coefficient pairing is preserved pointwise.
-/

namespace Submission.Lib.HS304TestTopology

open CategoryTheory TopologicalSpace Opposite Set
open Submission.Lib.HS304CoefficientSheaf Submission.Lib.HS304Characters
open scoped ComplexConjugate

noncomputable def circleMultiplierSectionEquiv (X : TopCat.{0})
    (beta : LocallyConstant X Circle) (U : Opens X) :
    LocallyConstant U ℂ ≃ₗ[ℝ] LocallyConstant U ℂ :=
  (circleMultiplyLinear (beta.comap ⟨Subtype.val, continuous_subtype_val⟩)).restrictScalars ℝ

/-- Multiplication by a locally constant circle function is an isomorphism
of the actual real coefficient sheaf. -/
noncomputable def circleMultiplierSheaf (X : TopCat.{0}) (beta : LocallyConstant X Circle) :
    locallyConstantModuleSheaf ℝ ℂ X ≅ locallyConstantModuleSheaf ℝ ℂ X := by
  let eta : locallyConstantModulePresheaf ℝ ℂ X ≅ locallyConstantModulePresheaf ℝ ℂ X :=
    NatIso.ofComponents (fun U => (circleMultiplierSectionEquiv X beta U.unop).toModuleIso)
      (by intro U V i; ext s x; rfl)
  exact (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).preimageIso eta

/-- The multiplier descends as a coefficient automorphism of any direct
image; it need not be invariant under the upstairs action. -/
noncomputable def orbitCircleMultiplier {X Y : TopCat.{0}} (q : X ⟶ Y)
    (beta : LocallyConstant X Circle) :
    locallyConstantPushforward ℝ ℂ q ≅ locallyConstantPushforward ℝ ℂ q :=
  (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) q).mapIso (circleMultiplierSheaf X beta)

noncomputable def orbitMultiplierSection {X Y : TopCat.{0}} (q : X ⟶ Y)
    (beta : LocallyConstant X Circle) (U : Opens Y) :
    LocallyConstant (q ⁻¹' (U : Set Y)) ℂ →ₗ[ℝ] LocallyConstant (q ⁻¹' (U : Set Y)) ℂ :=
  ((orbitCircleMultiplier q beta).hom.hom.app (op U)).hom

theorem orbitMultiplierSection_apply {X Y : TopCat.{0}} (q : X ⟶ Y)
    (beta : LocallyConstant X Circle) (U : Opens Y)
    (s : LocallyConstant (q ⁻¹' (U : Set Y)) ℂ) (x : q ⁻¹' (U : Set Y)) :
    orbitMultiplierSection q beta U s x = (beta x.1 : ℂ) * s x := rfl

/-- The sheaf multiplier retains the real pairing on every local section. -/
theorem orbitMultiplierSection_preserves_pairing {X Y : TopCat.{0}} (q : X ⟶ Y)
    (beta : LocallyConstant X Circle) (U : Opens Y)
    (s t : LocallyConstant (q ⁻¹' (U : Set Y)) ℂ) (x : q ⁻¹' (U : Set Y)) :
    (orbitMultiplierSection q beta U s x * conj (orbitMultiplierSection q beta U t x)).re =
      (s x * conj (t x)).re :=
  circleMultiply_preserves_real_pairing (beta x.1) (s x) (t x)

set_option backward.isDefEq.respectTransparency false in
/-- Equivariance of the multiplier gives a commuting square of actual
character sheaf operators, with invertible maps on both sides. -/
theorem circleMultiplier_operator_square {X Y : TopCat.{0}} (q : X ⟶ Y)
    (h : C(X, X)) (hq : ∀ x : X, q (h x) = q x)
    (beta : LocallyConstant X Circle) (delta : Circle)
    (hbeta : ∀ x : X, beta (h x) = delta * beta x) (zeta : ℂ) :
    characterSheafOperator q h hq zeta ≫
        ((orbitCircleMultiplier q beta).trans
          (orbitCircleMultiplier q (LocallyConstant.const X delta))).hom =
      (orbitCircleMultiplier q beta).hom ≫
        characterSheafOperator q h hq ((delta : ℂ) * zeta) := by
  apply (TopCat.Sheaf.forget (ModuleCat.{0} ℝ) Y).map_injective
  ext U s
  change LocallyConstant (q ⁻¹' (U : Set Y)) ℂ at s
  apply LocallyConstant.ext
  intro x
  let hx : q ⁻¹' (U : Set Y) :=
    ⟨h x.1, by change q (h x.1) ∈ U; rw [hq]; exact x.2⟩
  change (delta : ℂ) * ((beta x.1 : ℂ) * (s hx - zeta * s x)) =
    (beta (h x.1) : ℂ) * s hx - ((delta : ℂ) * zeta) * ((beta x.1 : ℂ) * s x)
  rw [hbeta, Circle.coe_mul]
  ring

/-- The actual character kernel sheaves are isomorphic under a sheet
multiplier, with all complex characters retained as real sheaf summands. -/
noncomputable def circleMultiplier_eigenSheafIso {X Y : TopCat.{0}} (q : X ⟶ Y)
    (h : C(X, X)) (hq : ∀ x : X, q (h x) = q x)
    (beta : LocallyConstant X Circle) (delta : Circle)
    (hbeta : ∀ x : X, beta (h x) = delta * beta x) (zeta : ℂ) :
    characterEigenSheaf q h hq zeta ≅ characterEigenSheaf q h hq ((delta : ℂ) * zeta) :=
  Limits.kernel.mapIso (characterSheafOperator q h hq zeta)
    (characterSheafOperator q h hq ((delta : ℂ) * zeta))
    (orbitCircleMultiplier q beta)
    ((orbitCircleMultiplier q beta).trans (orbitCircleMultiplier q (LocallyConstant.const X delta)))
    (circleMultiplier_operator_square q h hq beta delta hbeta zeta)

/-- On the actual kernel inclusions, the character isomorphism is exactly
the pairing-preserving coefficient multiplier. -/
theorem circleMultiplier_eigenSheafIso_hom_ι {X Y : TopCat.{0}} (q : X ⟶ Y)
    (h : C(X, X)) (hq : ∀ x : X, q (h x) = q x)
    (beta : LocallyConstant X Circle) (delta : Circle)
    (hbeta : ∀ x : X, beta (h x) = delta * beta x) (zeta : ℂ) :
    (circleMultiplier_eigenSheafIso q h hq beta delta hbeta zeta).hom ≫
        Limits.kernel.ι (characterSheafOperator q h hq ((delta : ℂ) * zeta)) =
      Limits.kernel.ι (characterSheafOperator q h hq zeta) ≫
        (orbitCircleMultiplier q beta).hom := by
  exact Limits.kernel.lift_ι _ _ _

end Submission.Lib.HS304TestTopology
