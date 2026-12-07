import Submission.Obl.Mazur__abelian_scheme_neron_extension_for_curves_at_five.SectionExtension
import Submission.Lib.ValuativeHomExtension
namespace Submission.Obl.Mazur__abelian_scheme_neron_extension_for_curves_at_five
open AlgebraicGeometry CategoryTheory Limits IsLocalRing TensorProduct
open Submission.Lib.GroupHomExtension
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
/-- The prime away from a uniformizer of a DVR is its generic point. -/
theorem dvr_generic_range (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] {π : R} (hp : Irreducible π)
    (x : PrimeSpectrum R) : x ∈ Set.range (specAlg (B := K)) ↔ π ∉ x.asIdeal := by
  have hbot : specAlg (A := R) (B := K) (⟨⊥, inferInstance⟩ : PrimeSpectrum K) =
      (⟨⊥, inferInstance⟩ : PrimeSpectrum R) :=
    PrimeSpectrum.ext ((RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective R K))
  constructor
  · rintro ⟨z,rfl⟩
    rw [Subsingleton.elim z (⟨⊥, inferInstance⟩ : PrimeSpectrum K), hbot]
    exact hp.ne_zero
  · intro hx
    suffices x.asIdeal = ⊥ from ⟨_, hbot.trans (PrimeSpectrum.ext this).symm⟩
    by_contra h
    have hh := ((IsDiscreteValuationRing.iff_pid_with_one_nonzero_prime R).mp inferInstance).2
    have he := hh.unique ⟨h, x.isPrime⟩
      ⟨IsDiscreteValuationRing.not_a_field R, (maximalIdeal.isMaximal R).isPrime⟩
    apply hx
    rw [he, hp.maximalIdeal_eq]
    exact Ideal.subset_span (by simp)
variable {R A : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing A] [Algebra R A]
abbrev chartOver (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] :
    Over (Spec (.of R)) := Over.mk (specAlg (A := R) (B := A))
theorem chart_uniformizer_prime {X : Over (Spec (.of R))} [GeometricallyIntegral X.hom]
    [IsDomain A] [Module.Flat R A] (j : chartOver R A ⟶ X) [IsOpenImmersion j.left]
    {π : R} (hp : Irreducible π) (x : PrimeSpectrum A) (hx : algebraMap R A π ∈ x.asIdeal) :
    Prime (algebraMap R A π) := by
  let I := maximalIdeal R
  let k := ResidueField R
  let J := I.map (algebraMap R A)
  have hJ : J = Ideal.span {algebraMap R A π} := by
    simp only [J, I, hp.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
  have hne : J ≠ ⊤ := ne_top_of_le_ne_top x.isPrime.ne_top (by
    rw [hJ, Ideal.span_singleton_le_iff_mem]; exact hx)
  have : Nontrivial (A ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hne
  let e := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot A I).toRingEquiv.toCommRingCatIso
  let i := specAlg (A := R) (B := k)
  let v : Spec (.of (A ⧸ J)) ⟶ ((Over.pullback i).obj X).left :=
    Spec.map e.inv ≫ (pullbackSpecIso R A k).inv ≫ ((Over.pullback i).map j).left
  have : IsOpenImmersion ((Over.pullback i).map j).left :=
    MorphismProperty.of_isPullback (base_change_square i j).flip (inferInstance : IsOpenImmersion j.left)
  have : IsOpenImmersion v := by unfold v; infer_instance
  have : IsIntegral ((Over.pullback i).obj X).left :=
    GeometricallyIntegral.geometrically_isIntegral (f := X.hom) _ _ _ (.of_hasPullback _ _)
  have : IsDomain (A ⧸ J) := (affine_isIntegral_iff (.of _)).mp (isIntegral_of_isOpenImmersion v)
  have hpr : J.IsPrime := (Ideal.Quotient.isDomain_iff_prime J).mp inferInstance
  rw [hJ, Ideal.span_singleton_prime] at hpr
  · exact hpr
  · exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R A)).mpr hp.ne_zero
/-- At the generic point of a nonempty integral special fiber the stalk is a valuation ring. -/
theorem valuative_chart_point {X : Scheme.{u}} [IsIntegral X] [IsDomain A] [IsNoetherianRing A]
    (j : Spec (.of A) ⟶ X) [IsOpenImmersion j] (z : PrimeSpectrum A) {a : A}
    (hz : z.asIdeal = Ideal.span {a}) : ValuationRing (X.presheaf.stalk (j z)) := by
  let L := Localization.AtPrime z.asIdeal
  have hm : (maximalIdeal L).IsPrincipal := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    change (z.asIdeal.map (algebraMap A L)).IsPrincipal
    rw [congrArg (Ideal.map (algebraMap A L)) hz, Ideal.map_span, Set.image_singleton]
    infer_instance
  have hval : ValuationRing L :=
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain L).out 5 2).mp hm
  let e := (asIso (j.stalkMap z) ≪≫ Spec.stalkIso (.of A) z).commRingCatIsoToRingEquiv
  exact ValuationRing.iff_dvd_total.mpr ⟨fun x y =>
    by simpa using (ValuationRing.dvd_total (e x) (e y)).imp (map_dvd e.symm) (map_dvd e.symm)⟩
end
end Submission.Obl.Mazur__abelian_scheme_neron_extension_for_curves_at_five
