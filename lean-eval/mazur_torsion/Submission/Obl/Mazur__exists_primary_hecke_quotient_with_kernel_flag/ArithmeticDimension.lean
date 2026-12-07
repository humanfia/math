import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticCurve
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.GenericOrderComparison
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.RationalChartCurve
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticCurve
open AlgebraicGeometry CategoryTheory Limits
open Submission.Lib.ModularCuspChart Submission.Lib.GeometricDivisors
open Submission.Lib.PrimeEisensteinQuotient Submission.Lib.PrimeChartGenericFiber
open Submission.Obl.Mazur__hecke_translate_unramified_stalk.MarkedRestriction
open Submission.Obl.Mazur__abelian_hom_connected_finite_factor
open scoped TensorProduct
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable (p : ℕ) [Fact p.Prime]
section
attribute [local instance 2000] Algebra.toModule Ring.toIntAlgebra
/-- The rational reciprocal chart on the integral modular curve. -/
def rationalChartIso : chartQ p ≅ (baseChange ℚ).obj (affine ℤ (GenericOrderComparison.A p)) := by
  refine affineFiberIso BaseRing ℚ (chartAlgebra p) ≪≫ ?_ ≪≫ (affineFiberIso ℤ ℚ _).symm
  let e := GenericOrderComparison.equiv p
  refine Over.isoMk (Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op) ?_
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp,Spec.map_inj]
  exact CommRingCat.hom_ext (RingHom.ext e.commutes)
end
def rationalInclusion : chartQ p ⟶ fiber p ℚ :=
  (rationalChartIso p).hom ≫ (baseChange ℚ).map (inclusion p 1)
theorem rational_open : IsOpenImmersion (rationalInclusion p).left := by
  have : IsOpenImmersion ((baseChange ℚ).map (inclusion p 1)).left :=
    MorphismProperty.overPullbackMap (P := @IsOpenImmersion) (scalarMap ℤ ℚ) _ (open_inclusion p 1)
  exact inferInstanceAs (IsOpenImmersion ((rationalChartIso p).hom.left ≫ _))
def sectionOver (R : Type) [CommRing R] : Over.mk (𝟙 (Spec (.of R))) ⟶ fiber p R :=
  pullSection (scalarMap ℤ R) (cusp p)
omit [Fact p.Prime] in
def iterated {R S : Type} [CommRing R] [CommRing S] (i : Spec (.of S) ⟶ Spec (.of R)) :
    (Over.pullback i).obj (fiber p R) ≅ fiber p S := by
  let f := (model p).hom
  let j := scalarMap ℤ R
  let k := scalarMap ℤ S
  let a := pullback.fst (fiber p R).hom i
  let b := pullback.snd (fiber p R).hom i
  let c := pullback.fst f j
  let u := pullback.fst f k
  let v := pullback.snd f k
  let toOne : ((Over.pullback i).obj (fiber p R)).left ⟶ (fiber p S).left :=
    pullback.lift (a ≫ c) b (specZIsTerminal.hom_ext _ _)
  let toR : (fiber p S).left ⟶ (fiber p R).left := pullback.lift u (v ≫ i) (specZIsTerminal.hom_ext _ _)
  let toTwo : (fiber p S).left ⟶ ((Over.pullback i).obj (fiber p R)).left :=
    pullback.lift toR v (pullback.lift_snd ..)
  refine Over.isoMk ⟨toOne,toTwo,?_,?_⟩ (pullback.lift_snd ..)
  · apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp [toOne,toTwo,toR,a,b,c,u,v,f,j,k]
      · simpa [toOne,toTwo,toR,a,b,c,u,v,f,j,k] using (pullback.condition (f := (fiber p R).hom) (g := i)).symm
    · simp [toOne,toTwo,toR,a,b,c,u,v,f,j,k]
  · apply pullback.hom_ext
    · simp [toOne,toTwo,toR,a,b,c,u,v,f,j,k]
    · simp [toOne,toTwo,toR,a,b,c,u,v,f,j,k]
omit [Fact p.Prime] in
theorem iterated_inv_fst {R S : Type} [CommRing R] [CommRing S] (i : Spec (.of S) ⟶ Spec (.of R)) :
    (iterated p i).inv.left ≫ pullback.fst (fiber p R).hom i ≫ pullback.fst (model p).hom (scalarMap ℤ R) =
      pullback.fst (model p).hom (scalarMap ℤ S) := by
  change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ pullback.fst _ _ = _
  rw [pullback.lift_fst_assoc,pullback.lift_fst]
private theorem transport_dimension {S : Scheme} {U V : Over S} (n : ℕ) (e : U ≅ V)
    (h : SmoothOfRelativeDimension n U.hom) : SmoothOfRelativeDimension n V.hom := by
  rw [← e.inv.w]
  exact Nat.zero_add n ▸ smoothOfRelativeDimension_comp 0 n e.inv.left U.hom
private theorem dimension_from_chart (n : ℕ) (h : SmoothOfRelativeDimension n (fiber p ℚ).hom) :
    n = 1 := by
  have := rational_open p
  let j := rationalInclusion p
  have h' : SmoothOfRelativeDimension n (chartQ p).hom := by
    rw [← j.w]
    exact Nat.zero_add n ▸ smoothOfRelativeDimension_comp 0 n j.left (fiber p ℚ).hom
  have : Nonempty (chartQ p).left := ⟨(infinityQ p).left (IsLocalRing.closedPoint ℚ)⟩
  exact smooth_dimension_unique _ h' (RationalChartCurve.chart_dimension p)
/-- Smoothness over the integer open has constant dimension, determined by the original rational chart. -/
theorem dimension_away : ∃ d : ℤ, d ≠ 0 ∧ ∀ (S : Type) [CommRing S], IsUnit (d : S) →
    SmoothOfRelativeDimension 1 (fiber p S).hom := by
  obtain ⟨d,hd,hs⟩ := smooth_away p
  let R := Localization.Away d
  have hr : IsUnit (d : R) := by
    simpa using IsLocalization.Away.algebraMap_isUnit (S := Localization.Away d) d
  let v {S : Type} [CommRing S] (h : IsUnit (d : S)) : Spec (.of S) ⟶ Spec (.of R) :=
    Spec.map (CommRingCat.ofHom (IsLocalization.Away.lift (S := R) (g := Int.castRingHom S) d h))
  have hQ : IsUnit (d : ℚ) := isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hd)
  have : Nonempty (fiber p R).left := ⟨(sectionOver p R).left (v hQ (IsLocalRing.closedPoint ℚ))⟩
  let iR := Spec.map (CommRingCat.ofHom (Int.castRingHom R))
  have : IsOpenImmersion iR := by
    rw [over_int iR (Spec.map (CommRingCat.ofHom (algebraMap ℤ (Localization.Away d))))]
    exact Scheme.isOpenImmersion_SpecMap_localizationAway (R := .of ℤ) d
  have := integral p
  have : IsIntegral (fiber p R).left :=
    isIntegral_of_isOpenImmersion (pullback.fst (model p).hom iR)
  have := hs R hr
  obtain ⟨n,hn⟩ := exists_smooth_relative_dimension (fiber p R).hom
  have H (S : Type) [CommRing S] (hu : IsUnit (d : S)) : SmoothOfRelativeDimension n (fiber p S).hom :=
    transport_dimension n (iterated p (v hu))
      (inferInstanceAs (SmoothOfRelativeDimension n (pullback.snd (fiber p R).hom (v hu))))
  obtain rfl := dimension_from_chart p n (H ℚ hQ)
  exact ⟨d,hd,H⟩
end
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticCurve
