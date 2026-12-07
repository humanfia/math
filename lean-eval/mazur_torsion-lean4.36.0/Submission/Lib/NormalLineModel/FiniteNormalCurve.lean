import Submission.Lib.NormalLineModel.NormalCurve
/-! Adapted from: here:o024 (eb3308a). -/
namespace Submission.Lib.NormalLineModel
open Polynomial Algebra
open scoped Polynomial nonZeroDivisors TensorProduct
noncomputable section
/-- Integral closure commutes with a finite product of algebras. -/
def integralClosureProduct (R : Type*) [CommRing R] {ι : Type*} [Finite ι]
    (F : ι → Type*) [∀ i, CommRing (F i)] [∀ i, Algebra R (F i)] :
    integralClosure R (∀ i, F i) ≃ₐ[R] (∀ i, integralClosure R (F i)) := by
  classical
  let f : integralClosure R (∀ i, F i) →ₐ[R] (∀ i, integralClosure R (F i)) :=
    AlgHom.pi fun i => (Pi.evalAlgHom R F i).mapIntegralClosure
  apply AlgEquiv.ofBijective f
  refine ⟨fun x y h => Subtype.ext (funext (fun i => congrArg Subtype.val (congrFun h i))), ?_⟩
  intro y
  let : Fintype ι := Fintype.ofFinite ι
  choose P hmon hP using fun i => (y i).property
  let z : ∀ i, F i := fun i => y i
  have hz : aeval z (∏ i, P i) = 0 := by
    ext i
    change Pi.evalAlgHom R F i (aeval z _) = 0
    rw [← aeval_algHom_apply, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hP i)
  exact ⟨⟨z, ∏ i, P i, monic_prod_of_monic _ _ (fun i _ => hmon i), hz⟩, rfl⟩
/-- The integral closure in a reduced Artinian ring is a product of its
integral closures in the component fields. -/
def integralClosureComponents (R A T : Type*) [CommRing R] [CommRing A] [CommRing T]
    [Algebra R A] [Algebra A T] [Algebra R T] [IsScalarTower R A T] [IsIntegralClosure A R T]
    [IsArtinianRing T] [IsReduced T] :
    A ≃ₐ[R] (∀ j : MaximalSpectrum T, integralClosure R (T ⧸ j.asIdeal)) :=
  ((IsIntegralClosure.equiv R A T (integralClosure R T)).trans
    ((IsArtinianRing.equivPi T).restrictScalars R).mapIntegralClosure).trans
    (integralClosureProduct R _)
private theorem smoothOfReducedGenericRing (k A T : Type*) [Field k] [PerfectField k]
    [CommRing A] [CommRing T] [Algebra k A] [Algebra k[X] A] [IsScalarTower k k[X] A]
    [Module.Finite k[X] A] [Algebra A T] [Algebra k[X] T] [IsScalarTower k[X] A T]
    [IsIntegralClosure A k[X] T] [IsArtinianRing T] [IsReduced T] : Algebra.Smooth k A := by
  classical
  let F (j : MaximalSpectrum T) := T ⧸ j.asIdeal
  let C (j : MaximalSpectrum T) : Type _ := integralClosure k[X] (F j)
  let e := integralClosureComponents k[X] A T
  let (j : MaximalSpectrum T) : Algebra k (C j) :=
    ((algebraMap k[X] (C j)).comp (algebraMap k k[X])).toAlgebra
  have (j : MaximalSpectrum T) : IsScalarTower k k[X] (C j) := IsScalarTower.of_algebraMap_eq' rfl
  let e' : A ≃ₐ[k] (∀ j, C j) := e.restrictScalars k
  have : Algebra.FiniteType k A := Algebra.FiniteType.trans (S := k[X]) inferInstance inferInstance
  have (j : MaximalSpectrum T) : Algebra.FormallySmooth k (C j) := by
    let : Field (F j) := Ideal.Quotient.field j.asIdeal
    have : Algebra.FiniteType k (C j) := Algebra.FiniteType.of_surjective
      ((Pi.evalAlgHom k C j).comp e'.toAlgHom) ((Function.surjective_eval j).comp e'.surjective)
    have : IsNoetherianRing (C j) := Algebra.FiniteType.isNoetherianRing k _
    have : IsIntegrallyClosed (C j) := IsIntegrallyClosed.of_isIntegrallyClosedIn (C j) (F j)
    have : IsDedekindDomain (C j) := { ‹IsNoetherianRing (C j)›, ‹IsIntegrallyClosed (C j)›,
      (inferInstance : Ring.DimensionLEOne (C j)) with }
    exact (smooth_of_dedekind k (C j)).formallySmooth
  have : Algebra.FormallySmooth k (∀ j, C j) := (Algebra.FormallySmooth.pi_iff C).mpr this
  exact ⟨Algebra.FormallySmooth.of_equiv e'.symm, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
/-- A finite flat cover of the affine line over a perfect field is smooth if
its coordinate ring is reduced and integrally closed, allowing disconnected covers. -/
theorem smooth_of_finite_normal_curve (k A : Type*) [Field k] [PerfectField k] [CommRing A]
    [Algebra k A] [Algebra k[X] A] [IsScalarTower k k[X] A] [Module.Finite k[X] A]
    [Module.Flat k[X] A] [IsReduced A] [IsIntegrallyClosed A] : Algebra.Smooth k A := by
  let R := k[X]
  let K := FractionRing R
  let T := K ⊗[R] A
  let M := Algebra.algebraMapSubmonoid A R⁰
  let : Algebra A T := Algebra.TensorProduct.rightAlgebra
  have : IsArtinianRing T := IsArtinianRing.of_finite K T
  have : IsReduced T := by
    let e := IsLocalization.algEquiv M T (Localization M)
    exact ⟨fun x hx => e.injective ((hx.map e).eq_zero.trans e.map_zero.symm)⟩
  have hM : M ≤ A⁰ := by
    rintro _ ⟨a, ha, rfl⟩
    apply mem_nonZeroDivisors_iff_left.mpr
    intro x hx
    have h : a • x = 0 := by simpa [Algebra.smul_def, mul_comm] using hx
    exact (smul_eq_zero.mp h).resolve_left (mem_nonZeroDivisors_iff_ne_zero.mp ha)
  have : IsFractionRing A T := IsLocalization.of_le M A⁰ hM (fun _ hz =>
    IsArtinianRing.isUnit_of_mem_nonZeroDivisors (IsLocalization.nonZeroDivisors_le_comap M T hz))
  have : IsIntegralClosure A R T := {
    algebraMap_injective := IsFractionRing.injective A T
    isIntegral_iff := by
      intro x
      refine ⟨fun hx => (isIntegrallyClosed_iff T).mp ‹IsIntegrallyClosed A› hx.tower_top, ?_⟩
      rintro ⟨a, rfl⟩
      exact (Algebra.IsIntegral.isIntegral (R := R) a).map (IsScalarTower.toAlgHom R A T) }
  exact smoothOfReducedGenericRing k A T
end
end Submission.Lib.NormalLineModel
