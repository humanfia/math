import Submission.Lib.AbelSumDetection.SpecialPullback
namespace Submission.Obl.Mazur__cotangent_expansion_injective_of_smooth_sum
open AlgebraicGeometry CategoryTheory Limits IsLocalRing PowerSeries
open Submission.Lib.ModularCuspChart Submission.Lib.PointedAlbanese
open Submission.Lib.CuspTangent Submission.Lib.CuspVelocity Submission.Lib.CuspCotangentMap
open Submission.Lib.GeometricDivisors
open Submission.Lib.HeckeCuspDisk (testScheme)
noncomputable section
open Submission.Lib.AbelSumDetection Submission.Lib.AbelSumDetection.SpecialChart
namespace SpecialSeries
set_option backward.isDefEq.respectTransparency false
abbrev S := PowerSeries k
abbrev globalSeries (p : ℕ) := (PowerSeries.map r).comp (seriesValue p)
def arc (p : ℕ) : testScheme (C (R := k)) ⟶ U p :=
  FiberPoint.up r C (C.comp r) (chartPoint _ (globalSeries p) (baseHom_ext ..))
private theorem section_fst (p : ℕ) :
    (pullSection i (infinity p)).left ≫ pullback.fst (chart p).hom i = i ≫ (infinity p).left := by
  let ε := Functor.LaxMonoidal.ε (Over.pullback i)
  change (ε.left ≫ ((Over.pullback i).map (infinity p)).left) ≫ _ = _
  rw [Category.assoc]
  simp only [Over.pullback_map_left, pullback.lift_fst]
  have h : pullback.fst (𝟙 base) i = pullback.snd (𝟙 base) i ≫ i := by
    simpa using (pullback.condition (f := 𝟙 base) (g := i))
  change ε.left ≫ pullback.fst (𝟙 base) i ≫ _ = _
  rw [h, Category.assoc, ← Category.assoc]
  change (ε.left ≫ ((Over.pullback i).obj (Over.mk (𝟙 base))).hom) ≫ _ ≫ _ = _
  have he : ε.left ≫ ((Over.pullback i).obj (Over.mk (𝟙 base))).hom = 𝟙 _ := ε.w
  rw [he, Category.id_comp]
theorem arc_center (p : ℕ) : (arc p).left (closedPoint S) = c p := by
  let j := Spec.map (CommRingCat.ofHom (constantCoeff (R := k)))
  have he : j ≫ (arc p).left = (pullSection i (infinity p)).left := by
    apply pullback.hom_ext
    · rw [Category.assoc, show (arc p).left ≫ _ = _ from FiberPoint.up_fst .., section_fst]
      change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
      rw [← Spec.map_comp, ← Spec.map_comp, Spec.map_inj]
      apply CommRingCat.hom_ext
      ext x
      change constantCoeff (PowerSeries.map r (x : integralSeries)) = _
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_map]
      rw [coeff_zero_eq_constantCoeff_apply]
      rfl
    · change (j ≫ (arc p).left) ≫ (U p).hom = (pullSection i (infinity p)).left ≫ (U p).hom
      rw [Category.assoc, (arc p).w, (pullSection i (infinity p)).w]
      change Spec.map _ ≫ Spec.map _ = 𝟙 _
      rw [← Spec.map_comp, ← Spec.map_id, Spec.map_inj]
      exact CommRingCat.hom_ext (RingHom.ext fun _ ↦ constantCoeff_C _)
  have : IsLocalHom (constantCoeff (R := k)) := ⟨fun _ hv ↦ isUnit_iff_constantCoeff.mpr hv⟩
  change (arc p).left _ = (pullSection i (infinity p)).left (closedPoint k)
  rw [← he]
  change _ = (arc p).left (PrimeSpectrum.comap constantCoeff (closedPoint k))
  rw [comap_closedPoint]
def series (p : ℕ) : B p →+* S := germValue (c p) (arc p).left (arc_center p)
theorem spec_series (p : ℕ) : Spec.map (CommRingCat.ofHom (series p)) ≫ (U p).left.fromSpecStalk (c p) =
    (arc p).left := spec_germValue _ _ _
theorem series_germ (p : ℕ) : (series p).comp (germ p) = globalSeries p := by
  apply congrArg CommRingCat.Hom.hom
    (α := CommRingCat.of (chartAlgebra p) ⟶ CommRingCat.of S)
  apply Spec.map_inj.mp
  change Spec.map (CommRingCat.ofHom (germ p) ≫ CommRingCat.ofHom (series p)) = _
  rw [Spec.map_comp]
  change Spec.map _ ≫ Spec.map (Spec.preimage _) = _
  rw [Spec.map_preimage, ← Category.assoc, spec_series]
  exact FiberPoint.up_fst ..
theorem series_scalar (p : ℕ) : (series p).comp (algebraMap k (B p)) = C := by
  apply congrArg CommRingCat.Hom.hom
    (α := CommRingCat.of k ⟶ CommRingCat.of S)
  apply Spec.map_inj.mp
  change Spec.map (Spec.preimage _ ≫ CommRingCat.ofHom (series p)) = _
  rw [Spec.map_comp, Spec.map_preimage, ← Category.assoc, spec_series]
  exact (arc p).w
/-- Evaluate differentials on the derivative of the reduced formal disk. -/
def slope (p : ℕ) : Ω[B p⁄k] →ₛₗ[series p] S := by
  letI := (series p).toAlgebra
  haveI : IsScalarTower k (B p) S := IsScalarTower.of_algebraMap_eq' (series_scalar p).symm
  let d := (derivative (R := k)).compAlgebraMap (B p)
  exact {
    toFun := d.liftKaehlerDifferential
    map_add' := d.liftKaehlerDifferential.map_add
    map_smul' := d.liftKaehlerDifferential.map_smul }
theorem slope_D (p : ℕ) (x : B p) :
    slope p (KaehlerDifferential.D k (B p) x) = derivative (series p x) := by
  let := (series p).toAlgebra
  have : IsScalarTower k (B p) S := IsScalarTower.of_algebraMap_eq' (series_scalar p).symm
  dsimp only [slope, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Derivation.liftKaehlerDifferential_comp_D]
  rfl
theorem slope_germ (p : ℕ) (x : chartAlgebra p) :
    slope p (KaehlerDifferential.D k _ (germ p x)) = PowerSeries.map r (derivative (x : integralSeries)) := by
  rw [slope_D, show series p (germ p x) = _ from RingHom.congr_fun (series_germ p) x]
  change derivative (PowerSeries.map r _) = _
  ext n
  simp [coeff_derivative]
theorem slope_form {p : ℕ} {J : AbelianScheme base} (a : chart p ⟶ J.group.X) (u : originStalk J) :
    slope p (form a u) = PowerSeries.map r (velocityGerm a u).snd :=
  evaluate_pulledDifferential a r (germ p) (baseHom_ext ..) (series p) (slope p)
    (PowerSeries.map r) (series_germ p) (slope_germ p) u
/-- The reduction of the power series of a vanishing expansion vanishes over the base residue field. -/
theorem slope_form_of_zero {p : ℕ} {J : AbelianScheme base} (a : chart p ⟶ J.group.X) (u : originStalk J)
    (h : invariantExpansion a u = 0) : slope p (form a u) = 0 := by
  change X * PowerSeries.map (cuspScalar p) _ = 0 at h
  have h' := (mul_eq_zero.mp h).resolve_left PowerSeries.X_ne_zero
  rw [slope_form]
  ext n
  rw [coeff_map, map_zero]
  have hn := congrArg (coeff n) h'
  rw [coeff_map, map_zero] at hn
  rw [← RingHom.congr_fun (baseHom_ext ((cuspToBaseResidue p).comp (cuspScalar p)) r)]
  exact (congrArg (cuspToBaseResidue p) hn).trans (map_zero _)
end SpecialSeries
end
end Submission.Obl.Mazur__cotangent_expansion_injective_of_smooth_sum
