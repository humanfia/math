import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.NormalizationSections
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.MarkedModularOrders
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.MarkedProjectiveLine
open CategoryTheory AlgebraicGeometry Polynomial
open Submission.Lib.PrimeChartCompactification.ProjectiveLine Submission.Lib.FiniteProjectiveLineFiber
open Submission.Obl.Mazur__normalized_finite_j_open_smooth
open scoped Polynomial
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type} [Field K]
/-- The marked field point of the projective line in reciprocal coordinates. -/
def markedLinePoint (t : K) : Spec (.of K) ⟶ Proj (grading ℤ) :=
  Spec.map (CommRingCat.ofHom (eval₂RingHom (Int.castRingHom K) t)) ≫ affineChart ℤ
theorem markedLinePoint_base (t : K) :
    markedLinePoint t ≫ structureMap ℤ = Spec.map (CommRingCat.ofHom (Int.castRingHom K)) := by
  rw [markedLinePoint, Category.assoc, affineChart_structureMap, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (Subsingleton.elim _ _))
local instance (t : K) : QuasiCompact (markedLinePoint t) := by
  have := proper_structureMap ℤ
  have : QuasiCompact (markedLinePoint t ≫ structureMap ℤ) := by rw [markedLinePoint_base]; infer_instance
  exact QuasiCompact.of_comp _ (structureMap ℤ)
local instance (t : K) : QuasiSeparated (markedLinePoint t) := by
  have : QuasiSeparated (markedLinePoint t ≫ structureMap ℤ) := by rw [markedLinePoint_base]; infer_instance
  exact QuasiSeparated.of_comp _ (structureMap ℤ)
private abbrev tEquiv := coordSectionsEquiv ℤ (affineEquiv ℤ)
private abbrev jEquiv := coordSectionsEquiv ℤ (finiteLineEquiv ℤ)
private theorem reciprocal_factor (t : K) :
    markedLinePoint t = Spec.map (CommRingCat.ofHom
      ((eval₂RingHom (Int.castRingHom K) t).comp tEquiv.toRingHom)) ≫ (coordAffine ℤ 1).fromSpec := by
  change _ = Spec.map (CommRingCat.ofHom tEquiv.toRingHom ≫ CommRingCat.ofHom _) ≫ _
  rw [Spec.map_comp, Category.assoc, coordSectionsEquiv_fromSpec]
  rfl
theorem markedLinePoint_reciprocal_open (t : K) : ⊤ ≤ markedLinePoint t ⁻¹ᵁ coordOpen ℤ 1 := by
  rw [reciprocal_factor, Scheme.Hom.comp_preimage, IsAffineOpen.fromSpec_preimage_self,
    Scheme.Hom.preimage_top]
theorem markedLinePoint_finite_open {t : K} (ht : t ≠ 0) : ⊤ ≤ markedLinePoint t ⁻¹ᵁ coordOpen ℤ 0 := by
  rw [markedLinePoint, Scheme.Hom.comp_preimage,
    Submission.Obl.Mazur__prime_level_chart_compactification.affineChart_preimage_finiteJ]
  intro y _
  change eval₂ (Int.castRingHom K) t X ∉ y.asIdeal
  rw [eval₂_X]
  exact fun h => y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h (isUnit_iff_ne_zero.mpr ht))
theorem reciprocal_evaluation (t : K) : evaluateSections (markedLinePoint t) _ (markedLinePoint_reciprocal_open t) =
    (eval₂RingHom (Int.castRingHom K) t).comp tEquiv.toRingHom := by
  let g : Γ(Proj (grading ℤ), coordOpen ℤ 1) ⟶ CommRingCat.of K := CommRingCat.ofHom ((eval₂RingHom (Int.castRingHom K) t).comp tEquiv.toRingHom)
  have aux (f : Spec (.of K) ⟶ Proj (grading ℤ)) (h : ⊤ ≤ f ⁻¹ᵁ coordOpen ℤ 1)
      (he : f = Spec.map g ≫ (coordAffine ℤ 1).fromSpec) :
      evaluateSections f _ h = g.hom := by
    subst f
    exact evaluateSections_spec (coordOpen ℤ 1) (coordAffine ℤ 1) g h
  exact aux (markedLinePoint t) (markedLinePoint_reciprocal_open t) (reciprocal_factor t)
theorem finite_evaluation {t : K} (ht : t ≠ 0) : evaluateSections (markedLinePoint t) _ (markedLinePoint_finite_open ht) =
    (eval₂RingHom (Int.castRingHom K) t⁻¹).comp jEquiv.toRingHom := by
  let f := markedLinePoint t
  let U := coordOpen ℤ 0
  let V := coordOpen ℤ 1
  have hU := markedLinePoint_finite_open ht
  have hV := markedLinePoint_reciprocal_open t
  have hUV : ⊤ ≤ f ⁻¹ᵁ (U ⊓ V) := by rw [f.preimage_inf]; exact le_inf hU hV
  let j := coordSection ℤ 0 1
  let s := coordSection ℤ 1 0
  have H := congrArg (evaluateSections f (U ⊓ V) hUV)
    (reciprocal_ratioSections (coordMem ℤ 0) (coordMem ℤ 1))
  rw [map_mul,map_one,evaluateSections_res,evaluateSections_res] at H
  have h₁ : evaluateSections f V hV s = t := by
    rw [reciprocal_evaluation]
    change eval₂ _ _ (tEquiv _) = _
    rw [show tEquiv s = X from (coordSectionsEquiv_apply ℤ _ _).trans (reciprocalLineEquiv_ratio ℤ)]
    exact eval₂_X ..
  change evaluateSections f U hU j * evaluateSections f V hV s = 1 at H
  rw [h₁] at H
  let g := (evaluateSections f U hU).comp jEquiv.symm.toRingHom
  have he : g = eval₂RingHom (Int.castRingHom K) t⁻¹ := by
    apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    change evaluateSections f U hU (jEquiv.symm X) = _
    rw [show jEquiv.symm X = j from jEquiv.symm_apply_eq.mpr ((coordSectionsEquiv_apply ℤ _ _).trans (finiteLineEquiv_ratio ℤ)).symm]
    exact (eq_inv_of_mul_eq_one_left H).trans (eval₂_X ..).symm
  ext a
  exact (congrArg (evaluateSections f U hU) (jEquiv.symm_apply_apply a)).symm.trans (DFunLike.congr_fun he (jEquiv a))
abbrev markedProjectiveCurve (t : K) := (markedLinePoint t).normalization
abbrev markedProjection (t : K) := (markedLinePoint t).fromNormalization
/-- On each standard open the normalization has the original marked field
as ambient ring, with the finite and reciprocal parameters acting by inversion. -/
def reciprocalSections (t : K) :
    Γ(markedProjectiveCurve t, markedProjection t ⁻¹ᵁ coordOpen ℤ 1) ≃+* MarkedModularOrders.order t :=
  letI := (eval₂RingHom (Int.castRingHom K) t).toAlgebra
  normalizationSectionEquiv _ _ (coordAffine ℤ 1) _ tEquiv (reciprocal_evaluation t)
def finiteSections {t : K} (ht : t ≠ 0) :
    Γ(markedProjectiveCurve t, markedProjection t ⁻¹ᵁ coordOpen ℤ 0) ≃+* MarkedModularOrders.order t⁻¹ :=
  letI := (eval₂RingHom (Int.castRingHom K) t⁻¹).toAlgebra
  normalizationSectionEquiv _ _ (coordAffine ℤ 0) _ jEquiv (finite_evaluation ht)
private theorem finite_normalized_chart {Y : Scheme} (f : Spec (.of K) ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] (U : Y.Opens) (hU : IsAffineOpen U) (h : ⊤ ≤ f ⁻¹ᵁ U)
    (x : K) (e : Γ(Y,U) ≃+* ℤ[X]) (he : evaluateSections f U h =
      (eval₂RingHom (Int.castRingHom K) x).comp e.toRingHom) (hf : (MarkedModularOrders.polynomialMap x).Finite) :
    (f.fromNormalization.app U).hom.Finite := by
  let := (eval₂RingHom (Int.castRingHom K) x).toAlgebra
  let v := normalizationSectionEquiv f U hU h e he
  have H : (f.fromNormalization.app U).hom =
      v.symm.toRingHom.comp ((MarkedModularOrders.polynomialMap x).comp e.toRingHom) := by
    ext a
    exact v.eq_symm_apply.mpr (normalizationSectionEquiv_scalar f U hU h e he a)
  rw [H]
  exact v.symm.finite.comp (hf.comp e.finite)
/-- Finiteness of both normal affine orders gives a finite morphism to the integral projective line. -/
theorem finite_markedProjection {t : K} (ht : t ≠ 0) (hj : (MarkedModularOrders.polynomialMap t⁻¹).Finite)
    (hs : (MarkedModularOrders.polynomialMap t).Finite) : IsFinite (markedProjection t) := by
  let U (i : Fin 2) : (Proj (grading ℤ)).affineOpens := ⟨coordOpen ℤ i,coordAffine ℤ i⟩
  have hc : ⨆ i, (U i).1 = ⊤ := by
    apply top_unique
    intro y _
    rcases Submission.Obl.Mazur__prime_level_chart_compactification.mem_coordinate_open ℤ y with h | h
    · exact TopologicalSpace.Opens.mem_iSup.mpr ⟨0,h⟩
    · exact TopologicalSpace.Opens.mem_iSup.mpr ⟨1,h⟩
  apply (HasAffineProperty.iff_of_iSup_eq_top (P := @IsFinite) U hc).mpr
  intro i
  refine ⟨(U i).2.preimage (markedProjection t),?_⟩
  rw [morphismRestrict_appTop, CommRingCat.hom_comp, RingHom.finite_respectsIso.cancel_right_isIso]
  change ((markedProjection t).app ((U i).1.ι ''ᵁ ⊤)).hom.Finite
  rw [Scheme.Opens.ι_image_top]
  fin_cases i
  · exact finite_normalized_chart _ _ (coordAffine ℤ 0) _ t⁻¹ jEquiv (finite_evaluation ht) hj
  · exact finite_normalized_chart _ _ (coordAffine ℤ 1) _ t tEquiv (reciprocal_evaluation t) hs
open Submission.Lib.PrimeChartCusps Submission.Lib.ModularCuspChart
abbrev curve (p : ℕ) := markedProjectiveCurve (sourceParameter p)
abbrev projection (p : ℕ) := markedProjection (sourceParameter p)
abbrev structureHom (p : ℕ) := projection p ≫ structureMap ℤ
theorem parameter_ne_zero (p : ℕ) : sourceParameter p ≠ 0 := by
  let : CharZero (PowerSeries BaseRing) := PowerSeries.constantCoeff.charZero
  let : CharZero (FractionRing (PowerSeries BaseRing)) := IsFractionRing.charZero (PowerSeries BaseRing)
  have h := source_j_transcendental p
  intro hz
  rw [hz,inv_zero] at h
  exact h isAlgebraic_zero
theorem finite_projection (p : ℕ) [Fact p.Prime] : IsFinite (projection p) :=
  finite_markedProjection (parameter_ne_zero p) MarkedModularOrders.finite_orders.2 MarkedModularOrders.finite_orders.1
theorem proper_structure (p : ℕ) [Fact p.Prime] : IsProper (structureHom p) := by
  have := finite_projection p
  have := proper_structureMap ℤ
  exact inferInstanceAs (IsProper (projection p ≫ structureMap ℤ))
/-- The two affine opens are given by the normalizations in the reciprocal
and finite j-coordinates, with no choice of generators of the extension. -/
def chartIso (p : ℕ) [Fact p.Prime] (i : Fin 2) :
    (projection p ⁻¹ᵁ coordOpen ℤ i).toScheme ≅
      Spec (.of (MarkedModularOrders.order (if i = 0 then (sourceParameter p)⁻¹ else sourceParameter p))) := by
  have := finite_projection p
  refine ((coordAffine ℤ i).preimage (projection p)).isoSpec ≪≫ ?_
  by_cases h : i = 0
  · subst i
    exact Scheme.Spec.mapIso (finiteSections (parameter_ne_zero p)).toCommRingCatIso.symm.op
  · have h1 : i = 1 := Fin.ext (by omega)
    subst i
    exact Scheme.Spec.mapIso (reciprocalSections (sourceParameter p)).toCommRingCatIso.symm.op
end
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.MarkedProjectiveLine
