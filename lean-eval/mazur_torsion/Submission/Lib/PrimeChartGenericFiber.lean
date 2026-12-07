import Mathlib
import Submission.Lib.GroupHomExtension.Descent
import Submission.Lib.PrimeChartNormalization
/-! Geometric integrality of the generic modular chart, by coefficient extension.
Adapted from: here:o034
-/
namespace Submission.Lib.PrimeChartGenericFiber
open scoped TensorProduct PowerSeries
open PowerSeries
noncomputable section
variable {R : Type*} [CommRing R] {B : Type*} [CommRing B] [Algebra R B]
/-- Extend a power-series realization along a homomorphism of coefficient rings. -/
def extendCoefficients (e : B →ₐ[R] PowerSeries R) (L : Type*) [CommRing L] [Algebra R L] :
    L ⊗[R] B →ₐ[L] PowerSeries L :=
  AlgHom.liftEquiv R L B (PowerSeries L) <|
    ((PowerSeries.mapAlgHom (Algebra.ofId R L)).comp e)
variable {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A]
    (e : A →ₐ[k] PowerSeries k) (K : Type*) [Field K] [Algebra k K]
/-- Coefficient extension preserves an injective formal expansion over a field.
The coordinates of each coefficient with respect to a basis of the extension
recover the expansions of the corresponding components of the tensor. -/
theorem fieldExtension_injective (he : Function.Injective e) : Function.Injective (extendCoefficients e K) := by
  classical
  let b := Module.Free.chooseBasis k K
  let u := TensorProduct.equivFinsuppOfBasisLeft (N := A) b
  have h (x : K ⊗[k] A) (n : ℕ) (i : Module.Free.ChooseBasisIndex k K) :
      coeff n (e (u x i)) = b.repr (coeff n (extendCoefficients e K x)) i := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp [hx, hy]
    | tmul a v =>
      simp only [u, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, map_smul,
        extendCoefficients, AlgHom.liftEquiv_tmul, AlgHom.comp_apply, PowerSeries.mapAlgHom_apply,
        coeff_map]
      change (b.repr a i) * coeff n (e v) = b.repr (a * algebraMap k K (coeff n (e v))) i
      rw [mul_comm a, ← Algebra.smul_def, map_smul]
      exact mul_comm _ _
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply u.injective
  simp only [map_zero]
  ext i
  apply he
  ext n
  simp [h, hx]
open scoped nonZeroDivisors
/-- Passing to the fraction field preserves an injective formal expansion. -/
theorem fractionExtension_injective [IsDomain R] (e : B →ₐ[R] PowerSeries R)
    (he : Function.Injective e) (L : Type*) [Field L] [Algebra R L] [IsFractionRing R L] :
    Function.Injective (extendCoefficients e L) := by
  let : Algebra B (L ⊗[R] B) := Algebra.TensorProduct.rightAlgebra
  let M := Algebra.algebraMapSubmonoid B R⁰
  have : IsLocalization M (L ⊗[R] B) := IsLocalization.tensorRight L R⁰
  apply IsLocalization.injective_of_map_algebraMap_zero (M := M) (L ⊗[R] B) (extendCoefficients e L).toRingHom
  intro a ha
  have h : PowerSeries.map (algebraMap R L) (e a) = 0 := by
    change extendCoefficients e L (1 ⊗ₜ[R] a) = 0 at ha
    simpa [extendCoefficients, PowerSeries.mapAlgHom_apply] using ha
  have he0 := (PowerSeries.map_injective (algebraMap R L) (IsFractionRing.injective R L))
    (h.trans (map_zero _).symm)
  rw [he (he0.trans (map_zero _).symm), map_zero]
open AlgebraicGeometry CategoryTheory Limits
universe u
/-- An affine algebra embedded in the one-variable power series over its
coefficient field is geometrically integral. -/
theorem geometricallyIntegral_of_expansion {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    (e : A →ₐ[k] PowerSeries k) (he : Function.Injective e) :
    GeometricallyIntegral (Spec.map (CommRingCat.ofHom (algebraMap k A))) := by
  constructor
  intro K _ f Z fst snd h
  obtain ⟨φ, rfl⟩ := Spec.map_surjective f
  let := φ.hom.toAlgebra
  let g := h.flip.isoPullback ≪≫ pullbackSpecIso k K A
  have : IsDomain (K ⊗[k] A) :=
    Function.Injective.isDomain (extendCoefficients e K) (fieldExtension_injective e K he)
  exact IsIntegral.of_isIso g.inv
theorem geometricallyIntegral_generic {R A : Type u} [CommRing R] [IsDomain R] [CommRing A]
    [Algebra R A] (e : A →ₐ[R] PowerSeries R) (he : Function.Injective e)
    (L : Type u) [Field L] [Algebra R L] [IsFractionRing R L] :
    GeometricallyIntegral (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (Spec.map (CommRingCat.ofHom (algebraMap R L)))) := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap R A))
  let j := Spec.map (CommRingCat.ofHom (algebraMap R L))
  let g := pullbackSymmetry f j ≪≫ pullbackSpecIso R L A
  have hw : g.inv ≫ pullback.snd f j =
      Spec.map (CommRingCat.ofHom (algebraMap L (L ⊗[R] A))) := by
    change ((pullbackSpecIso R L A).inv ≫ (pullbackSymmetry f j).inv) ≫ pullback.snd f j = _
    rw [Category.assoc, pullbackSymmetry_inv_comp_snd, pullbackSpecIso_inv_fst']
  have h : IsPullback g.hom (pullback.snd f j)
      (Spec.map (CommRingCat.ofHom (algebraMap L (L ⊗[R] A)))) (𝟙 _) :=
    .of_horiz_isIso ⟨by rw [← hw, Iso.hom_inv_id_assoc, Category.comp_id]⟩
  exact MorphismProperty.of_isPullback (P := @GeometricallyIntegral) h
    (geometricallyIntegral_of_expansion (extendCoefficients e L) (fractionExtension_injective e he L))
/-- Geometric integrality over a field descends along a quasi-compact,
schematically dominant morphism. -/
theorem geometricallyIntegral_of_dense {k : Type u} [Field k] {U C : Over (Spec (.of k))}
    (i : U ⟶ C) [IsSchemeTheoreticallyDominant i.left] [QuasiCompact i.left]
    [GeometricallyIntegral U.hom] : GeometricallyIntegral C.hom := by
  constructor
  intro K _ f Z fst snd h
  obtain ⟨φ, rfl⟩ := Spec.map_surjective f
  let := φ.hom.toAlgebra
  have : Flat (Spec.map φ) := Flat.SpecMap_iff.mpr
    (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat k K))
  have : Flat fst := MorphismProperty.of_isPullback (P := @Flat) h.flip inferInstance
  let v := pullback.snd i.left fst
  have hp := (IsPullback.of_hasPullback i.left fst).paste_vert h
  rw [i.w] at hp
  have : IsIntegral (pullback i.left fst) := GeometricallyIntegral.geometrically_isIntegral _ _ _ hp
  have : IsReduced Z := IsSchemeTheoreticallyDominant.isReduced v
  have : IrreducibleSpace Z := by
    rw [irreducibleSpace_def]
    simpa [v.denseRange.closure_range] using
      ((IrreducibleSpace.isIrreducible_univ _).image _ v.continuous.continuousOn).closure
  exact isIntegral_of_irreducibleSpace_of_isReduced _
open Submission.Lib.ModularCuspChart
abbrev genericInclusion := Spec.map (CommRingCat.ofHom (algebraMap BaseRing ℚ))
theorem geometricallyIntegral_chart_generic (p : ℕ) :
    GeometricallyIntegral ((Over.pullback genericInclusion).obj (chart p)).hom :=
  geometricallyIntegral_generic (chartAlgebra p).val Subtype.val_injective ℚ
/-- Every integral, quasi-separated model in which the chart is dense has
geometrically integral generic fiber. -/
theorem geometricallyIntegral_model_generic (p : ℕ) {C : Over base} (i : chart p ⟶ C)
    [IsIntegral C.left] [QuasiSeparated C.hom] [IsDominant i.left] :
    GeometricallyIntegral ((Over.pullback genericInclusion).obj C).hom := by
  let j := genericInclusion
  let F := Over.pullback j
  have : QuasiCompact (i.left ≫ C.hom) := by rw [i.w]; exact inferInstanceAs (QuasiCompact (Spec.map _))
  have : QuasiCompact i.left := QuasiCompact.of_comp _ C.hom
  have : IsSchemeTheoreticallyDominant i.left := .of_isDominant _
  have : Flat j := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr
    (IsLocalization.flat ℚ (nonZeroDivisors BaseRing)))
  have hs := Submission.Lib.GroupHomExtension.base_change_square j i
  have : IsSchemeTheoreticallyDominant (F.map i).left :=
    IsSchemeTheoreticallyDominant.of_isPullback hs.flip
  have : QuasiCompact (F.map i).left :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) hs.flip inferInstance
  have : GeometricallyIntegral (F.obj (chart p)).hom := geometricallyIntegral_chart_generic p
  exact geometricallyIntegral_of_dense (F.map i)
end
end Submission.Lib.PrimeChartGenericFiber
