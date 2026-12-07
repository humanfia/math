import Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five.EffectiveDivisors
import Submission.Obl.Mazur__principal_divisor_sum_in_abelian_variety
import Submission.Lib.DominantDivisorFamily
namespace Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five
open AlgebraicGeometry CategoryTheory FunctionField
open scoped Polynomial RatFunc nonZeroDivisors
open Submission.Lib.CurvePicard
open Submission.Obl.Mazur__principal_divisor_sum_in_abelian_variety
open scoped Submission.Obl.Mazur__principal_divisor_sum_in_abelian_variety
universe u
noncomputable section
variable {k : Type u} [Field k] {Y : Scheme.{u}} [IsIntegral Y]
private theorem pencil_fraction_ring {s : Y ⟶ Spec (.of k)} {φ : k[X] →+* Y.functionField}
    (P : AffinePencil s φ) : letI := P.ρ.toAlgebra; IsFractionRing P.A Y.functionField := by
  let := P.ρ.toAlgebra
  let w := (⊥ : PrimeSpectrum P.A)
  let L := Localization.AtPrime w.asIdeal
  have : IsFractionRing P.A L := by
    change IsLocalization P.A⁰ L
    rw [← Ideal.primeCompl_bot]
    exact (inferInstance : IsLocalization w.asIdeal.primeCompl L)
  let e := (stalkLocalizationIso P.j w).symm.commRingCatIsoToRingEquiv
  have hf : IsField L := IsFractionRing.isDomain_iff_isField (R := P.A) (K := L) |>.mp inferInstance
  let a := algebraMap (Y.presheaf.stalk (P.j w)) Y.functionField
  let t := RingEquiv.ofBijective a ⟨IsFractionRing.injective _ _,
    IsFractionRing.surjective_iff_isField.mpr (e.symm.isField hf)⟩
  let g : L ≃ₐ[P.A] Y.functionField := {
    __ := e.trans t
    commutes' := P.generic_via_stalk w }
  exact IsFractionRing.of_algEquiv g
variable [CharZero k] [IsAlgClosed k] [IsLocallyNoetherian Y]
/-- A degree-zero divisor on a smooth proper curve over an algebraically closed
field of characteristic zero has a representative consisting of a bounded number
of point differences from the base point. -/
theorem uniform_curve_divisors (s : Y ⟶ Spec (.of k)) [IsProper s] [SmoothOfRelativeDimension 1 s]
    (c : CurveDivisors.Point Y) :
    ∃ N : ℕ, ∀ D : CurveDivisors.Point Y →₀ ℤ, D.sum (fun _ n => n) = 0 →
      ∃ (f : Y.functionFieldˣ) (x : Fin N → CurveDivisors.Point Y), ∀ p : CurveDivisors.Point Y,
        D p + Finsupp.single c (N : ℤ) p + Y.ord f.val p.val =
          (∑ i, Finsupp.single (x i) (1 : ℤ)) p := by
  classical
  let := (CurvePlaces.scalar s (genericPoint Y)).toAlgebra
  let v := CurvePlaces.placesEquiv s rfl (dvr_curve_point s) c
  have hex : ∃ t : Y.functionField, Transcendental k t := by
    by_contra! h
    have : Algebra.IsAlgebraic k Y.functionField := ⟨fun t => of_not_not (h t)⟩
    apply v.ne_top
    apply top_unique
    intro z _
    obtain ⟨b, rfl⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := Y.functionField)).surjective z
    exact v.triv_on_k b
  obtain ⟨t, ht⟩ := hex
  let φ := (Polynomial.aeval (R := k) t).toRingHom
  have hi : Function.Injective φ := transcendental_iff_injective.mp ht
  have hc : φ.comp Polynomial.C = stalkScalars s (genericPoint Y) :=
    RingHom.ext (fun b => Polynomial.aeval_C t b)
  obtain ⟨P⟩ := exists_affinePencil s φ hi hc
  let := φ.toAlgebra
  let := (IsFractionRing.lift (K := k⟮X⟯) hi).toAlgebra
  let := P.ρ.toAlgebra
  have : IsFractionRing P.A Y.functionField := pencil_fraction_ring P
  have : IsScalarTower k k[X] Y.functionField :=
    .of_algebraMap_eq' hc.symm
  have : IsScalarTower k[X] k⟮X⟯ Y.functionField :=
    .of_algebraMap_eq fun b => (IsFractionRing.lift_algebraMap hi b).symm
  have : IsScalarTower k[X] P.A Y.functionField := .of_algebraMap_eq' P.coord.symm
  have : FunctionField k Y.functionField := Module.Finite.of_isLocalization k[X] P.A k[X]⁰
  obtain ⟨N, hN⟩ := RiemannRoch.bounded_curve_divisors s rfl
  exact ⟨N, hN c⟩
open CategoryTheory.MonObj CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Submission.Lib.GeometricDivisors Submission.Lib.GeometricDivisorDescent
open Submission.Lib.DominantDivisorFamily Submission.Lib.PointedAlbanese
private theorem tupleDivisor_lift {K : Type u} [Field K] (X : Over (Spec (.of K)))
    (c : Over.mk (𝟙 _) ⟶ X) (n : ℕ) (z : Fin n → Points X) :
    (tupleDivisor c n (Pi.lift z)).val = (∑ i, Finsupp.single (z i) 1) -
      Finsupp.single (toUnit _ ≫ c) (n : ℤ) := by
  classical
  let b : Points X := toUnit _ ≫ c
  change (DivisorZero X).subtype (∑ i, pointDifference (Pi.lift z ≫ Pi.π _ i) b) = _
  rw [map_sum]
  change (∑ i : Fin n, (Finsupp.single (Pi.lift z ≫ Pi.π (fun _ : Fin n => X) i) (1 : ℤ) - Finsupp.single b 1)) = _
  simp only [Pi.lift_comp_π]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Finsupp.smul_single, nsmul_eq_mul, _root_.mul_one, b]
/-- Ordered tuples of one bounded length cover all geometric degree-zero divisors
up to principal equivalence. -/
theorem bounded_tuple_divisors {K : Type u} [Field K] [CharZero K] (X : Over (Spec (.of K)))
    [GeometricallyIntegral X.hom] [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    (c : Over.mk (𝟙 _) ⟶ X) :
    ∃ n : ℕ, ∀ D : DivisorZero X, ∃ w : Points (piObj (fun _ : Fin n => X)),
      IsPrincipal (tupleDivisor c n w - D) := by
  classical
  let t := geometricPoint K
  let s := pullback.snd X.hom t
  let Y := pullback X.hom t
  have : IsIntegral Y := pullback_of_geometrically (GeometricallyIntegral.geometrically_isIntegral
    (f := X.hom)) _ _
  have := SmoothOfRelativeDimension.smooth 1 s
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  let e := pointsEquiv X t
  let b : Points X := toUnit _ ≫ c
  obtain ⟨n, hn⟩ := uniform_curve_divisors s (e b)
  refine ⟨n, fun D => ?_⟩
  let d := D.val.equivMapDomain e
  have hd : d.sum (fun _ a => a) = 0 := by
    rw [show d = D.val.mapDomain e from Finsupp.equivMapDomain_eq_mapDomain ..,
      Finsupp.sum_mapDomain_index_inj e.injective]
    exact D.property
  obtain ⟨f, x, hx⟩ := hn d hd
  let z := e.symm ∘ x
  refine ⟨Pi.lift z, f.val, f.ne_zero, fun p => ?_⟩
  change ((tupleDivisor c n (Pi.lift z)).val - D.val) p = Y.ord f.val (e p).val
  rw [tupleDivisor_lift]
  have h := hx (e p)
  simp only [d, Finsupp.equivMapDomain_apply, e.symm_apply_apply, Finsupp.single_apply,
    Finsupp.finsetSum_apply, e.apply_eq_iff_eq] at h
  simp only [Finsupp.sub_apply, Finsupp.finsetSum_apply, Finsupp.single_apply,
    z, Function.comp_apply, Equiv.symm_apply_eq]
  change _ - (if b = p then (n : ℤ) else 0) - D.val p = _
  omega
/-- On a pointed complete curve over the rationals a single Abel sum has the same
geometric image as evaluation of all degree-zero divisors, uniformly in the abelian target. -/
theorem bounded_abel_values (X : Over (Spec (.of ℚ)))
    [GeometricallyIntegral X.hom] [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    (c : Over.mk (𝟙 _) ⟶ X) : ∃ n : ℕ, ∀ (A : AbelianScheme (Spec (.of ℚ)))
      (a : X ⟶ A.group.X) (_ : c ≫ a = η[A.group.X]) (D : DivisorZero X),
      ∃ w : Points (piObj (fun _ : Fin n => X)), w ≫ Lib.AbelSum.sumMap A a n = value A a D := by
  obtain ⟨n, hn⟩ := bounded_tuple_divisors X c
  refine ⟨n, fun A a ha D => ?_⟩
  obtain ⟨w, hw⟩ := hn D
  have h := Mazur.principal_divisor_sum_in_abelian_variety X A a _ hw
  change valueHom A a (Multiplicative.ofAdd (tupleDivisor c n w) / Multiplicative.ofAdd D) = 1 at h
  rw [map_div, div_eq_one] at h
  exact ⟨w, (sumMap_eq_value c A a ha n w).trans h⟩
end
end Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five
