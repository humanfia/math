import Submission.Lib.PrimeChartGenericFiber
import Submission.Lib.CuspDiskDescent.CuspParameter
import Submission.Lib.PrimeChartNormalization
namespace Submission.Obl.Mazur__prime_level_chart_compactification
open Submission.Lib.PrimeChartGenericFiber
open AlgebraicGeometry CategoryTheory Limits
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartNormalization
open scoped Polynomial TensorProduct PowerSeries
noncomputable section
variable (k : Type) [Field k] [Algebra BaseRing k]
/-- The reciprocal-j series still vanishes to order one after any specialization. -/
theorem transcendental_invJ_specialization :
    Transcendental k (PowerSeries.map (algebraMap BaseRing k) invJ) := by
  let t := PowerSeries.map (algebraMap BaseRing k) invJ
  have hc : PowerSeries.constantCoeff t = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, Submission.Lib.CuspDiskDescent.invJ_initial.1,
      map_zero]
  have ht : PowerSeries.coeff 1 t = 1 := by
    simp [t, Submission.Lib.CuspDiskDescent.invJ_initial.2]
  have hn : t ≠ 0 := fun h => (one_ne_zero : (1 : k) ≠ 0) (by simpa [h] using ht.symm)
  change Transcendental k t
  intro h
  obtain ⟨a, ha, b, hab⟩ := h.exists_ne_zero_dvd (mem_nonZeroDivisors_iff_ne_zero.mpr hn)
  exact ha (by simpa [hc] using congrArg PowerSeries.constantCoeff hab)
/-- Finite extension of the reciprocal line makes the reduced expansion
injective as soon as the fiber ring is a domain. -/
theorem chartExpansion_injective (p : ℕ) [Fact p.Prime]
    [IsDomain (k ⊗[BaseRing] chartAlgebra p)] :
    Function.Injective (extendCoefficients (chartAlgebra p).val k) := by
  let g := (lineToChart p).comp reciprocalLineEquiv.toAlgHom
  have hg : g.toRingHom.Finite :=
    (show (lineToChart p).toRingHom.Finite from
      RingHom.finite_algebraMap.mpr (chart_module_finite p)).comp reciprocalLineEquiv.toRingEquiv.finite
  let m := Algebra.TensorProduct.map (AlgHom.id BaseRing k) g
  have hm : m.toRingHom.Finite := RingHom.Finite.tensorProductMap (f := AlgHom.id BaseRing k) (RingHom.Finite.id k) hg
  let b := polyEquivTensor' BaseRing k
  let q : k[X] →+* k ⊗[BaseRing] chartAlgebra p := m.toRingHom.comp b.toRingHom
  have hq : q.Finite := hm.comp b.toRingEquiv.finite
  let e := extendCoefficients (chartAlgebra p).val k
  let t := PowerSeries.map (algebraMap BaseRing k) invJ
  have he : e.toRingHom.comp q = (Polynomial.aeval (R := k) t).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro c
      simp [q, b, m, e, polyEquivTensor', extendCoefficients, Algebra.smul_def]
    · simp [q, b, m, e, polyEquivTensor', extendCoefficients, g, reciprocalLineEquiv,
        PowerSeries.mapAlgHom_apply, t]
      exact congrArg (fun v : reciprocalLine => PowerSeries.map (algebraMap BaseRing k) (v : PowerSeries BaseRing))
        (Polynomial.algEquivOfTranscendental_apply_X invJ invJ_transcendental)
  let := q.toAlgebra
  let := e.toRingHom.toAlgebra
  let := (e.toRingHom.comp q).toAlgebra
  have : IsScalarTower k[X] (k ⊗[BaseRing] chartAlgebra p) k⟦X⟧ :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : Module.Finite k[X] (k ⊗[BaseRing] chartAlgebra p) := hq
  apply Algebra.IsAlgebraic.injective_tower_top (R := k[X]) (k ⊗[BaseRing] chartAlgebra p)
  change Function.Injective (e.toRingHom.comp q)
  rw [he]
  exact transcendental_iff_injective.mp (transcendental_invJ_specialization k)
set_option backward.isDefEq.respectTransparency false in
/-- An integral fiber of the chart over a field is geometrically integral. -/
theorem geometricallyIntegral_chartFiber_of_integral (p : ℕ) [Fact p.Prime]
    [AlgebraicGeometry.IsIntegral (pullback (chart p).hom (Spec.map (CommRingCat.ofHom (algebraMap BaseRing k))))] :
    GeometricallyIntegral (pullback.snd (chart p).hom (Spec.map (CommRingCat.ofHom (algebraMap BaseRing k)))) := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap BaseRing k))
  let j := pullbackSymmetry (chart p).hom g ≪≫ pullbackSpecIso BaseRing k (chartAlgebra p)
  have : IsDomain (k ⊗[BaseRing] chartAlgebra p) :=
    (affine_isIntegral_iff _).mp (IsIntegral.of_isIso j.hom)
  have hj : j.inv ≫ pullback.snd (chart p).hom g =
      Spec.map (CommRingCat.ofHom (algebraMap k (k ⊗[BaseRing] chartAlgebra p))) := by
    change ((pullbackSpecIso BaseRing k (chartAlgebra p)).inv ≫ (pullbackSymmetry (chart p).hom g).inv) ≫ _ = _
    rw [Category.assoc, pullbackSymmetry_inv_comp_snd]
    exact pullbackSpecIso_inv_fst' _ _ _
  exact (MorphismProperty.cancel_left_of_respectsIso @GeometricallyIntegral j.inv _).mp
    (hj ▸ geometricallyIntegral_of_expansion _ (chartExpansion_injective k p))
set_option backward.isDefEq.respectTransparency false in
/-- For any integral fiber of an open compactification of the prime-level
chart, integrality persists over arbitrary field extensions. -/
theorem geometricallyIntegral_modelFiber_of_integral (p : ℕ) [Fact p.Prime]
    {C : Over base} (i : chart p ⟶ C) [QuasiSeparated C.hom] [IsOpenImmersion i.left]
    [AlgebraicGeometry.IsIntegral (pullback C.hom (Spec.map (CommRingCat.ofHom (algebraMap BaseRing k))))] :
    GeometricallyIntegral (pullback.snd C.hom (Spec.map (CommRingCat.ofHom (algebraMap BaseRing k)))) := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap BaseRing k))
  let F := Over.pullback g
  let j := (F.map i).left
  have h := Submission.Lib.GroupHomExtension.base_change_square g i
  have : IsOpenImmersion j := MorphismProperty.of_isPullback (P := @IsOpenImmersion) h.flip inferInstance
  have : QuasiCompact (i.left ≫ C.hom) := by
    rw [i.w]
    exact inferInstanceAs (QuasiCompact (Spec.map _))
  have : QuasiCompact i.left := QuasiCompact.of_comp _ C.hom
  have : QuasiCompact j := MorphismProperty.of_isPullback (P := @QuasiCompact) h.flip inferInstance
  let cusp : Spec (.of k) ⟶ pullback (chart p).hom g := pullback.lift (g ≫ (infinity p).left) (𝟙 _) (by simp)
  have : Nonempty ↥(pullback (chart p).hom g) := Nonempty.map cusp inferInstance
  have : Nonempty ↥((F.obj (chart p)).left) := Nonempty.map cusp inferInstance
  have : AlgebraicGeometry.IsIntegral (F.obj C).left := inferInstanceAs (AlgebraicGeometry.IsIntegral (pullback C.hom g))
  have : IrreducibleSpace ↥((F.obj C).left) := inferInstanceAs (IrreducibleSpace ↥(pullback C.hom g))
  have : IsDominant j := ⟨j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j⟩
  have : IsReduced (F.obj C).left := inferInstanceAs (IsReduced (pullback C.hom g))
  have : IsSchemeTheoreticallyDominant j := .of_isDominant _
  have : AlgebraicGeometry.IsIntegral (pullback (chart p).hom g) := isIntegral_of_isOpenImmersion j
  have : GeometricallyIntegral (F.obj (chart p)).hom := geometricallyIntegral_chartFiber_of_integral k p
  exact geometricallyIntegral_of_dense (F.map i)
end
end Submission.Obl.Mazur__prime_level_chart_compactification
