-- Adapted from: here:o050
import Submission.Lib.GeometricCuspOrders.ChartOrders
namespace Submission.Lib.GeometricCuspOrders
open AlgebraicGeometry CategoryTheory Limits PowerSeries
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartGenericFiber
open Submission.Lib.PrimeChartCusps Submission.Lib.GeometricDivisors
open Submission.Lib.CuspidalRootObstruction Submission.Lib.CuspidalDivisorCriterion
open scoped TensorProduct PowerSeries
noncomputable section
private abbrev coefficients {R A : Type} [CommRing R] [CommRing A] [Algebra R A] :=
  Spec.map (CommRingCat.ofHom (algebraMap R A))
private def constantSection {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (e : A →ₐ[R] R⟦X⟧) : Over.mk (𝟙 (Spec (.of R))) ⟶ Over.mk (coefficients (R := R) (A := A)) := by
  let c := constantCoeff.comp e.toRingHom
  refine Over.homMk (Spec.map (CommRingCat.ofHom c)) ?_
  change Spec.map _ ≫ Spec.map _ = _
  rw [← Spec.map_comp, ← Spec.map_id]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  ext r
  change constantCoeff (e (algebraMap R A r)) = r
  rw [e.commutes]
  exact constantCoeff_C r
private theorem constantSection_left {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (e : A →ₐ[R] R⟦X⟧) :
    Spec.map (CommRingCat.ofHom (constantCoeff : R⟦X⟧ →+* R)) ≫ Spec.map (CommRingCat.ofHom e.toRingHom) =
      (constantSection e).left :=
  (Spec.map_comp (CommRingCat.ofHom e.toRingHom) (CommRingCat.ofHom (constantCoeff : R⟦X⟧ →+* R))).symm
private theorem section_fst {R S : Scheme} {X : Over R} (j : S ⟶ R) (s : Over.mk (𝟙 R) ⟶ X) :
    (pullSection j s).left ≫ pullback.fst X.hom j = j ≫ s.left := by
  simp only [pullSection, Over.comp_left, Category.assoc, Over.pullback_map_left,
    pullback.lift_fst, Over.ε_pullback_left]
  change inv (pullback.snd (𝟙 R) j) ≫ pullback.fst (𝟙 R) j ≫ s.left = j ≫ s.left
  rw [← Category.assoc]
  congr 1
  apply (cancel_epi (pullback.snd (𝟙 R) j)).mp
  rw [IsIso.hom_inv_id_assoc, ← pullback.condition, Category.comp_id]
private theorem section_comp {R S : Scheme} {X Y : Over R} (j : S ⟶ R)
    (s : Over.mk (𝟙 R) ⟶ X) (g : X ⟶ Y) :
    pullSection j (s ≫ g) = pullSection j s ≫ (Over.pullback j).map g := by
  simp only [pullSection, Functor.map_comp, Category.assoc]
private theorem affine_inv_fst (R A K : Type) [CommRing R] [CommRing A] [CommRing K]
    [Algebra R A] [Algebra R K] :
    (affinePullbackIso R A K).inv.left ≫ pullback.fst (coefficients (R := R) (A := A))
      (coefficients (R := R) (A := K)) =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : A →ₐ[R] K ⊗[R] A).toRingHom) := by
  change ((pullbackSpecIso R K A).inv ≫ (pullbackSymmetry _ _).inv) ≫ _ = _
  rw [Category.assoc, pullbackSymmetry_inv_comp_fst, pullbackSpecIso_inv_snd]
  rfl
private theorem constantSection_extend {R A K : Type} [CommRing R] [CommRing A] [CommRing K]
    [Algebra R A] [Algebra R K] (e : A →ₐ[R] R⟦X⟧) :
    pullSection (coefficients (R := R) (A := K)) (constantSection e) =
    constantSection (extendCoefficients e K) ≫ (affinePullbackIso R A K).inv := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · rw [section_fst, Over.comp_left, Category.assoc]
    change _ = (constantSection (extendCoefficients e K)).left ≫ (affinePullbackIso R A K).inv.left ≫
      pullback.fst (coefficients (R := R) (A := A)) (coefficients (R := R) (A := K))
    erw [affine_inv_fst R A K]
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    ext a
    change algebraMap R K (constantCoeff (e a)) = constantCoeff (extendCoefficients e K (1 ⊗ₜ[R] a))
    simp only [extendCoefficients, AlgHom.liftEquiv_tmul, one_smul, AlgHom.comp_apply, PowerSeries.mapAlgHom_apply]
    rw [← coeff_zero_eq_constantCoeff_apply (PowerSeries.map _ _), coeff_map, coeff_zero_eq_constantCoeff_apply]
    rfl
  · exact (Over.w _).trans (Over.w _).symm
variable {p : ℕ} (b : CuspBranch p) (K : Type) [Field K] [CharZero K]
    {Y : Over (Spec (.of ℚ))} (i : (Over.pullback genericInclusion).obj (chart p) ⟶ Y)
def CuspBranch.sectionOverBase : Section (chart p) := constantSection b.series
private theorem chart_center_section :
    pullSection (baseExtension K) (pullSection genericInclusion b.sectionOverBase) =
    constantSection (b.geometricSeries K) ≫ (geometricChartIso p K).inv := by
  change pullSection (baseExtension K) (pullSection genericInclusion (constantSection b.series)) = _
  rw [constantSection_extend (K := ℚ) b.series, section_comp, constantSection_extend (K := K)]
  dsimp only [geometricChartIso, CuspBranch.geometricSeries, Iso.trans_inv, Functor.mapIso_inv]
  exact Category.assoc _ _ _
theorem CuspBranch.disk_center :
    b.disk K i (IsLocalRing.closedPoint K⟦X⟧) =
    (pullSection (baseExtension K) (pullSection genericInclusion b.sectionOverBase ≫ i)).left
      (IsLocalRing.closedPoint K) := by
  let j := Spec.map (CommRingCat.ofHom (constantCoeff : K⟦X⟧ →+* K))
  have : IsLocalHom (constantCoeff : K⟦X⟧ →+* K) := ⟨fun a h => PowerSeries.isUnit_iff_constantCoeff.mpr h⟩
  have hj : j (IsLocalRing.closedPoint K) = IsLocalRing.closedPoint K⟦X⟧ := IsLocalRing.comap_closedPoint (constantCoeff : K⟦X⟧ →+* K)
  let s := pullSection (baseExtension K) (pullSection genericInclusion b.sectionOverBase ≫ i)
  have hmap : j ≫ b.disk K i = s.left := by
    dsimp only [s]
    rw [section_comp, chart_center_section]
    simp only [CuspBranch.disk, geometricInclusion, Over.comp_left, Category.assoc]
    have h := constantSection_left (R := K) (A := geometricChartRing p K) (b.geometricSeries K)
    rw [← Category.assoc j]
    apply congrArg (· ≫ _) h
  rw [← hj]
  exact congrArg (fun v : Spec (.of K) ⟶ pullback Y.hom (baseExtension K) => v (IsLocalRing.closedPoint K)) hmap
open Submission.Lib.CuspidalTorsion in
theorem CuspBranch.disk_center_geometric :
    b.disk (AlgebraicClosure ℚ) i (IsLocalRing.closedPoint (PowerSeries (AlgebraicClosure ℚ))) =
    divisorPoint (geometric (pullSection genericInclusion b.sectionOverBase ≫ i)) := by
  rw [b.disk_center]
  let x := pullSection genericInclusion b.sectionOverBase ≫ i
  let g := geometric x
  have h : (pullSection (geometricPoint ℚ) x).left =
      pullback.lift g.left (𝟙 _) (g.w.trans (Category.id_comp _).symm) := by
    apply pullback.hom_ext
    · rw [section_fst]
      exact (pullback.lift_fst ..).symm
    · exact (Over.w _).trans (pullback.lift_snd ..).symm
  exact congrArg (fun v : Spec (.of (AlgebraicClosure ℚ)) ⟶ geometricCurve Y => v (IsLocalRing.closedPoint _)) h
open Submission.Lib.CuspidalTorsion
private abbrev k := AlgebraicClosure ℚ
private abbrev FF (R : Type) [CommRing R] := FractionRing (PowerSeries R)
private local instance (R : Type) [CommRing R] [CharZero R] : CharZero (PowerSeries R) :=
  constantCoeff.charZero
private local instance (R : Type) [CommRing R] [IsDomain R] [CharZero R] : CharZero (FF R) :=
  IsFractionRing.charZero (PowerSeries R)
variable [GeometricallyIntegral Y.hom] [IsOpenImmersion i.left] [IsProper Y.hom] [SmoothOfRelativeDimension 1 Y.hom]
private local instance geometric_integral : IsIntegral (geometricCurve Y) :=
  pullback_of_geometrically (GeometricallyIntegral.geometrically_isIntegral (f := Y.hom)) _ _
/-- The two actual cusp coefficients of the discriminant ratio on the complete
geometric model, from its ordinary and Fricke expansions. -/
theorem cusp_unit_orders [Fact p.Prime] (u : functionField p) (c : ℚ) (hc : c ≠ 0)
    (hinf : u.val = intSeriesEmbedding (discrRatio p))
    (h₀ : frickeExpansion p u = (c : FF BaseRing) / intSeriesEmbedding (discrRatio p)) :
    let v := chartFunctionOnModel k i u
    (geometricCurve Y).ord v (divisorPoint (geometric (pullSection genericInclusion (infinity p) ≫ i))) = (p-1 : ℕ) ∧
    (geometricCurve Y).ord v (divisorPoint (geometric (pullSection genericInclusion (zeroCusp p) ≫ i))) = -((p-1 : ℕ) : ℤ) := by
  have hp := (Fact.out : p.Prime).one_lt
  let v := chartFunctionOnModel k i u
  have he (d : CuspBranch p) : (geometricCurve Y).ord v
      (divisorPoint (geometric (pullSection genericInclusion d.sectionOverBase ≫ i))) =
      diskOrd (mapBaseFraction k (d.fraction u)) := by
    rw [← d.disk_center_geometric, d.ord_at_center]
    exact congrArg diskOrd (d.expansion_chartFunction k i u)
  constructor
  · have h := he (infinityBranch p)
    change (geometricCurve Y).ord v _ = diskOrd (mapBaseFraction k u.val) at h
    rwa [hinf, mapBaseFraction_int, diskOrd_discrRatio] at h
  · have h := he (frickeBranch p)
    change (geometricCurve Y).ord v _ = diskOrd (mapBaseFraction k (frickeExpansion p u)) at h
    have hconst : (c : FF k) = algebraMap (PowerSeries k) (FF k) (PowerSeries.C (c : k)) := by
      let j := ((algebraMap (PowerSeries k) (FF k)).comp PowerSeries.C).comp (Rat.castHom k)
      exact RingHom.congr_fun (Subsingleton.elim (Rat.castHom (FF k)) j) c
    have hU : mapIntFraction k (discrRatio p) ≠ 0 := by
      intro hzero
      have hz := diskOrd_discrRatio (K := k) p
      rw [hzero] at hz
      simp [diskOrd] at hz
      omega
    rwa [h₀, map_div₀, mapBaseFraction_int, map_ratCast, hconst,
      diskOrd_scaled_inv hU _ (Rat.cast_ne_zero.mpr hc), diskOrd_discrRatio] at h
/-- The two expansions together with unit status away from the cusps give
the required principal multiple and the nonprincipal cusp difference. -/
theorem cusp_divisor_from_support [Fact p.Prime] (hp : 13 < p) (u : functionField p)
    (c : ℚ) (hc : c ≠ 0) (hinf : u.val = intSeriesEmbedding (discrRatio p))
    (h₀ : frickeExpansion p u = (c : FF BaseRing) / intSeriesEmbedding (discrRatio p))
    (haway : ∀ x : Points Y,
      x ≠ geometric (pullSection genericInclusion (infinity p) ≫ i) →
      x ≠ geometric (pullSection genericInclusion (zeroCusp p) ≫ i) →
      (geometricCurve Y).ord (chartFunctionOnModel k i u) (divisorPoint x) = 0) :
    IsPrincipal ((p-1) • cuspDifference p i) ∧ ¬ IsPrincipal (cuspDifference p i) := by
  classical
  let v := chartFunctionOnModel k i u
  let a := geometric (pullSection genericInclusion (infinity p) ≫ i)
  let b := geometric (pullSection genericInclusion (zeroCusp p) ≫ i)
  obtain ⟨ha, hb⟩ := cusp_unit_orders i u c hc hinf h₀
  change (geometricCurve Y).ord v (divisorPoint a) = _ at ha
  change (geometricCurve Y).ord v (divisorPoint b) = _ at hb
  have hab : a ≠ b := by
    intro e
    rw [← e, ha] at hb
    omega
  have hv : v ≠ 0 := by
    intro hz
    rw [hz, Scheme.ord_zero, Pi.zero_apply] at ha
    omega
  have hq : modelExpansion k i v = mapIntFraction k (discrRatio p) := by
    rw [show modelExpansion k i v = _ from chartFunctionOnModel_expansion k i u, hinf, mapBaseFraction_int]
  have hdiv (x : Points Y) : (geometricCurve Y).ord v (divisorPoint x) =
      (p-1 : ℕ) * (cuspDifference p i).val x := by
    change _ = _ * ((Finsupp.single a (1 : ℤ) - Finsupp.single b 1 : Points Y →₀ ℤ) x)
    by_cases hxa : x = a
    · subst x
      simpa [hab.symm] using ha
    by_cases hxb : x = b
    · subst x
      simpa [hab] using hb
    simpa [Ne.symm hxa, Ne.symm hxb] using haway x hxa hxb
  exact ⟨cusp_multiple_principal_of_orders i v hv hdiv,
    cusp_nonprincipal_of_discriminant_unit hp i v hv hq hdiv⟩
end
end Submission.Lib.GeometricCuspOrders
