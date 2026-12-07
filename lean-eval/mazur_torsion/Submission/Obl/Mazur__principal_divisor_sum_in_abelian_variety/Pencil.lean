import Submission.Obl.Mazur__principal_divisor_sum_in_abelian_variety.CurvePoints
import Submission.Lib.PrimeChartCompactification.ProjectiveLine
namespace Submission.Obl.Mazur__principal_divisor_sum_in_abelian_variety
open AlgebraicGeometry CategoryTheory Limits Polynomial TopologicalSpace
open Submission.Lib.PrimeChartCompactification.ProjectiveLine
open scoped Polynomial
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 1200000
lemma specMap_injective {A B : Type u} [CommRing A] [CommRing B] {f g : A →+* B}
    (h : specMap f = specMap g) : f = g := congrArg CommRingCat.Hom.hom (Spec.map_inj.mp h)
/-- Identify a local ring on an affine open with the localization of its ring. -/
def stalkLocalizationIso {A : Type u} [CommRing A] {Y : Scheme.{u}}
    (j : Spec (.of A) ⟶ Y) [IsOpenImmersion j] (w : PrimeSpectrum A) :
    Y.presheaf.stalk (j w) ≅ CommRingCat.of (Localization.AtPrime w.asIdeal) :=
  asIso (j.stalkMap w) ≪≫ Spec.stalkIso (.of A) w
theorem dedekind_of_affine_curve {k A : Type u} [Field k] [PerfectField k]
    [CommRing A] [IsDomain A] [IsNoetherianRing A] {Y : Scheme.{u}} [IsIntegral Y]
    (s : Y ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 s]
    (j : Spec (.of A) ⟶ Y) [IsOpenImmersion j] : IsDedekindDomain A := by
  apply isDedekindDomain_iff_isDiscreteValuationRing_atPrime.mpr
  refine ⟨inferInstance, ?_⟩
  intro p hp hp'
  let w : PrimeSpectrum A := ⟨p, hp'⟩
  let e := (stalkLocalizationIso j w).commRingCatIsoToRingEquiv
  have := Submission.Lib.SmoothCurveExtension.valuationRing_stalk_of_smooth_curve s (j w)
  have hv : ValuationRing (Localization.AtPrime p) := e.surjective.valuationRing e.toRingHom
  exact ((IsDiscreteValuationRing.TFAE _ (IsLocalization.AtPrime.not_isField A hp _)).out 2 1).mp hv
lemma specMap_closedPoint {A k : Type u} [CommRing A] [Field k] (z : A →+* k) :
    (specMap z (IsLocalRing.closedPoint k)).asIdeal = RingHom.ker z := by
  change (IsLocalRing.maximalIdeal k).comap z = _
  rw [IsLocalRing.maximalIdeal_eq_bot]
  rfl
/-- The affine part of the pencil of a nonconstant rational function, with
its coordinate ring finite over the polynomial line. -/
structure AffinePencil {k : Type u} [Field k] {Y : Scheme.{u}} [IsIntegral Y]
    (s : Y ⟶ Spec (.of k)) (φ : k[X] →+* Y.functionField) where
  A : Type u
  [ring : CommRing A]
  [dedekind : IsDedekindDomain A]
  [alg : Algebra k[X] A]
  [torsionFree : Module.IsTorsionFree k[X] A]
  [finite : Module.Finite k[X] A]
  j : Spec (.of A) ⟶ Y
  [open_j : IsOpenImmersion j]
  q : Y ⟶ Proj (grading k)
  square : IsPullback j (specMap (algebraMap k[X] A)) q (affineChart k)
  base_eq : j ≫ s = specMap (algebraMap k[X] A) ≫ specMap C
  ρ : A →+* Y.functionField
  coord : ρ.comp (algebraMap k[X] A) = φ
  generic : specMap ρ ≫ j = Y.fromSpecStalk (genericPoint Y)
attribute [scoped instance] AffinePencil.ring AffinePencil.dedekind AffinePencil.alg
  AffinePencil.torsionFree AffinePencil.finite AffinePencil.open_j
theorem exists_affinePencil {k : Type u} [Field k] [PerfectField k]
    {Y : Scheme.{u}} [IsIntegral Y] (s : Y ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 s] [IsProper s]
    (φ : k[X] →+* Y.functionField) (hφ : Function.Injective φ)
    (hc : φ.comp C = stalkScalars s (genericPoint Y)) : Nonempty (AffinePencil s φ) := by
  let η := Y.fromSpecStalk (genericPoint Y)
  let chart := affineChart k
  let π := structureMap k
  have : IsProper π := proper_structureMap k
  have : IsOpenImmersion chart := openImmersion_affineChart k
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  have hπ : chart ≫ π = specMap C := affineChart_structureMap k
  obtain ⟨q, hq, hη⟩ := extend_curve_generic s π (specMap φ ≫ chart) (by
    rw [Category.assoc, hπ, specMap_comp, hc, specMap_stalkScalars])
  have : IsProper (q ≫ π) := hq ▸ ‹IsProper s›
  have : IsProper q := .of_comp q π
  let W := pullback q chart
  let l := pullback.fst q chart
  let r := pullback.snd q chart
  let i := pullback.lift η (specMap φ) hη
  let w := i (IsLocalRing.closedPoint Y.functionField)
  have : Nonempty W := ⟨w⟩
  have : IsIntegral W := isIntegral_of_isOpenImmersion l
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian r
  have : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace r
  have : IsNoetherian W := {}
  have hi : r w = specMap φ (IsLocalRing.closedPoint Y.functionField) :=
    congrArg (fun a : Spec (.of Y.functionField) ⟶ Spec (.of k[X]) =>
      a (IsLocalRing.closedPoint Y.functionField)) (pullback.lift_snd ..)
  have hn : ¬ IsClosed ({r w} : Set (Spec (.of k[X]))) := by
    intro h
    have hm := (PrimeSpectrum.isClosed_singleton_iff_isMaximal (r w)).mp h
    rw [hi, specMap_closedPoint, (RingHom.injective_iff_ker_eq_bot φ).mp hφ] at hm
    exact Polynomial.not_isField k ((RingEquiv.quotientBot k[X]).symm.isField
      ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp hm))
  have : LocallyQuasiFinite r := locallyQuasiFinite_of_curve r r.isClosedMap
    (fun x => (coheight_eq_of_isOpenImmersion l).symm.trans_le (smooth_curve_coheight_le_one s (l x)))
    (fun hg => hn (by rwa [show r w = r (genericPoint W) from
      ((genericPoint_specializes w).map r.continuous).mem_closed hg rfl]))
  have : IsFinite r := .of_isProper_of_locallyQuasiFinite _
  have : IsAffine W := isAffine_of_isAffineHom r
  let A := Γ(W, ⊤)
  let j := W.isoSpec.inv ≫ l
  let m := W.isoSpec.inv ≫ r
  let a : k[X] →+* A := (Spec.preimage m).hom
  let : Algebra k[X] A := a.toAlgebra
  have ha : specMap (algebraMap k[X] A) = m := Spec.map_preimage _
  let ρ : A →+* Y.functionField := (Spec.preimage (i ≫ W.isoSpec.hom)).hom
  have hρ : specMap ρ = i ≫ W.isoSpec.hom := Spec.map_preimage _
  have hj : specMap ρ ≫ j = η := by simp [hρ, j, i, l]
  have he : ρ.comp (algebraMap k[X] A) = φ := by
    apply specMap_injective
    rw [← specMap_comp, ha, hρ]
    simp [m, i, r]
  have : IsFinite (specMap (algebraMap k[X] A)) := ha ▸ (inferInstance : IsFinite m)
  have : Module.Finite k[X] A := (IsFinite.SpecMap_iff (CommRingCat.ofHom a)).mp this
  have : IsNoetherianRing A := IsNoetherianRing.of_finite k[X] A
  have : IsDedekindDomain A := dedekind_of_affine_curve s j
  have hinj : Function.Injective (algebraMap k[X] A) :=
    Function.Injective.of_comp (f := ρ) (by change Function.Injective (ρ.comp _); rwa [he])
  have : Module.IsTorsionFree k[X] A := Module.IsTorsionFree.of_smul_eq_zero fun b x hx => by
    rw [Algebra.smul_def, mul_eq_zero] at hx
    exact hx.imp (fun h => hinj (h.trans (map_zero _).symm)) id
  have comm : j ≫ q = specMap (algebraMap k[X] A) ≫ chart := by
    simp only [j, ha, m, l, r, Category.assoc, pullback.condition]
  refine ⟨⟨A, j, q, IsPullback.of_iso_pullback ⟨comm⟩ W.isoSpec.symm rfl ha.symm, ?_, ρ, he, hj⟩⟩
  rw [← hq, ← Category.assoc, comm, Category.assoc, hπ]
end
end Submission.Obl.Mazur__principal_divisor_sum_in_abelian_variety
