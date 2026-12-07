import Submission.Obl.Mazur__prime_chart_smooth_at_cusps.CuspFiber
import Submission.Obl.Mazur__abelian_hom_connected_finite_factor.Dimension
namespace Submission.Obl.Mazur__prime_chart_smooth_at_cusps
open IsLocalRing AlgebraicGeometry CategoryTheory
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartNormalization
open Submission.Lib.PrimeChartCusps Submission.Lib.CuspTangent
noncomputable section
/-- Every homomorphism from a subring of the rationals is determined by the
integer constants. For r in the subring its reduced denominator is a unit there. -/
theorem ratSubring_hom_ext {A : Type*} [CommRing A] {O : Subring ℚ} (f g : O →+* A) : f = g := by
  ext r
  let q : ℚ := r.val
  have h : (q.den : O) * r = (q.num : O) := Subtype.ext q.den_mul_eq_num
  obtain ⟨a, b, hab⟩ := q.isCoprime_num_den
  have hunit : IsUnit (q.den : O) := by
    apply isUnit_iff_exists_inv.mpr
    refine ⟨(a : O)*r+b, ?_⟩
    calc
      _ = a*((q.den : O)*r)+b*q.den := by ring
      _ = 1 := by rw [h]; exact_mod_cast hab
  have hf : (q.den : A) * f r = q.num := by simpa using congrArg f h
  have hg : (q.den : A) * g r = q.num := by simpa using congrArg g h
  exact (show IsUnit (q.den : A) by simpa using hunit.map f).mul_left_cancel (hf.trans hg.symm)
variable (p : ℕ) [Fact p.Prime]
private theorem smooth_base_of_formallyEtale {B : Type*} [CommRing B] (f : reciprocalLine →+* B)
    (hf : f.FormallyEtale) (g : BaseRing →+* B) : g.FormallySmooth := by
  let := f.toAlgebra
  have : Algebra.FormallyEtale reciprocalLine B := hf
  have hf' : f.FormallySmooth := inferInstanceAs (Algebra.FormallySmooth reciprocalLine B)
  have hs : Algebra.FormallySmooth BaseRing reciprocalLine := Algebra.FormallySmooth.of_equiv reciprocalLineEquiv
  have h := (RingHom.formallySmooth_algebraMap.mpr hs).comp hf'
  exact (ratSubring_hom_ext _ g) ▸ h
private theorem etale_ringEquiv {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) :
    e.toRingHom.FormallyEtale := (RingHom.Etale.of_bijective e.bijective).formallyEtale
omit [Fact p.Prime] in
set_option backward.isDefEq.respectTransparency false in
private theorem smoothAt_of_stalk_equiv {x : PrimeSpectrum (chartAlgebra p)}
    (f : reciprocalLine →+* (chart p).left.presheaf.stalk x) (hf : f.FormallyEtale) :
    Algebra.IsSmoothAt BaseRing x.asIdeal := by
  let S : Type := (Spec.structureSheaf (CommRingCat.of (chartAlgebra p))).presheaf.stalk x
  let B := Localization.AtPrime x.asIdeal
  let e : S ≃+* B := (IsLocalization.algEquiv x.asIdeal.primeCompl S B).toRingEquiv
  let f' : reciprocalLine →+* S := f
  have h₁ := etale_ringEquiv (A := S) (B := B) e
  have h₂ := RingHom.FormallyEtale.comp (R := reciprocalLine) (S := S) (T := B) (f := f') (g := e.toRingHom) hf h₁
  exact RingHom.formallySmooth_algebraMap.mp (smooth_base_of_formallyEtale (e.toRingHom.comp f') h₂ _)
/-- Every chart prime containing 1/j belongs to the relative smooth locus,
including all special- and generic-fiber points lying over the pole of j. -/
theorem isSmoothAt_of_parameter_mem (x : PrimeSpectrum (chartAlgebra p)) (hx : parameter p ∈ x.asIdeal) :
    Algebra.IsSmoothAt BaseRing x.asIdeal := by
  have := baseRing_noetherian
  have := chart_finiteType p
  have : Algebra.FinitePresentation BaseRing (chartAlgebra p) := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have ho : IsOpen (Algebra.smoothLocus BaseRing (chartAlgebra p)) := Algebra.isOpen_smoothLocus
  let y := PrimeSpectrum.comap (algebraMap BaseRing (chartAlgebra p)) x
  have hy := specializes_closedPoint y
  obtain h | h := point_over_cusp p x hx
  · rw [h]
    apply (hy.map (PrimeSpectrum.continuous_comap _)).mem_open ho
    exact smoothAt_of_stalk_equiv p (x := cuspPoint p) (lineGerm p) (lineGerm_formallyEtale p)
  · rw [h]
    apply (hy.map (PrimeSpectrum.continuous_comap _)).mem_open ho
    exact smoothAt_of_stalk_equiv p (x := zeroCuspPoint p) (dualLineGerm p) (dualLineGerm_formallyEtale p)
/-- A single smooth basic affine open contains the entire cuspidal fiber.
The integral coordinate that distinguishes the cusps patches basic opens
at their two closed points. -/
theorem exists_smooth_neighborhood_of_cusps :
    ∃ b : chartAlgebra p, Algebra.Smooth BaseRing (Localization.Away b) ∧
      ∀ x : PrimeSpectrum (chartAlgebra p), parameter p ∈ x.asIdeal → b ∉ x.asIdeal := by
  have := baseRing_noetherian
  have := chart_finiteType p
  have : Algebra.FinitePresentation BaseRing (chartAlgebra p) := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  let I := (cuspPoint p).asIdeal
  let J := (zeroCuspPoint p).asIdeal
  let z := Submission.Obl.Mazur__x0_section_reducing_to_infinity.cuspCoordinate p
  have hI : parameter p ∈ I := by
    change PowerSeries.constantCoeff invJ ∈ maximalIdeal BaseRing
    rw [Submission.Obl.Mazur__x0_section_reducing_to_infinity.invJ_const]; exact Ideal.zero_mem _
  have hJ : parameter p ∈ J := by
    change zeroCuspChar p (parameter p) ∈ maximalIdeal BaseRing
    rw [zeroCuspChar_parameter]; exact Ideal.zero_mem _
  obtain ⟨a, ha, hA⟩ := (isSmoothAt_of_parameter_mem p (cuspPoint p) hI).exists_notMem_smooth _ I
  obtain ⟨c, hc, hC⟩ := (isSmoothAt_of_parameter_mem p (zeroCuspPoint p) hJ).exists_notMem_smooth _ J
  let b := z*a + (1-z)*c
  have hbI : b ∉ I := by
    have hz : (infinityChar p) z = 1 := Submission.Obl.Mazur__x0_section_reducing_to_infinity.cuspCoordinate_const p
    change (infinityChar p) b ∉ maximalIdeal BaseRing
    simpa only [b, map_add, map_mul, map_sub, map_one, hz, one_mul, sub_self, zero_mul, add_zero] using
      (show (infinityChar p) a ∉ maximalIdeal BaseRing from ha)
  have hbJ : b ∉ J := by
    have hz := zeroCuspChar_of_mul p z (Submission.Obl.Mazur__x0_section_reducing_to_infinity.cuspCoordinate_mul p)
    change (zeroCuspChar p) b ∉ maximalIdeal BaseRing
    simpa only [b, map_add, map_mul, map_sub, map_one, hz, zero_mul, sub_zero, one_mul, zero_add] using
      (show (zeroCuspChar p) c ∉ maximalIdeal BaseRing from hc)
  refine ⟨b, Algebra.basicOpen_subset_smoothLocus_iff_smooth.mp ?_, ?_⟩
  · intro x hx
    by_cases h : a ∈ x.asIdeal
    · have h' : c ∉ x.asIdeal := fun hc => hx <| x.asIdeal.add_mem
        (x.asIdeal.mul_mem_left z h) (x.asIdeal.mul_mem_left (1-z) hc)
      exact (Algebra.basicOpen_subset_smoothLocus_iff_smooth.mpr hC) h'
    · exact (Algebra.basicOpen_subset_smoothLocus_iff_smooth.mpr hA) h
  · intro x hx
    let y := PrimeSpectrum.comap (algebraMap BaseRing (chartAlgebra p)) x
    have hy := specializes_closedPoint y
    obtain h | h := point_over_cusp p x hx
    · rw [h]
      exact (hy.map (PrimeSpectrum.continuous_comap (infinityChar p).toRingHom)).mem_open
        (PrimeSpectrum.basicOpen b).isOpen hbI
    · rw [h]
      exact (hy.map (PrimeSpectrum.continuous_comap (zeroCuspChar p).toRingHom)).mem_open
        (PrimeSpectrum.basicOpen b).isOpen hbJ
private theorem line_smooth_dim_one :
    SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap BaseRing reciprocalLine))) := by
  let e := (MvPolynomial.uniqueAlgEquiv BaseRing (Fin 1)).trans reciprocalLineEquiv
  have h := Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv 1 e
  exact (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)).mpr <|
    RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
      ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).mpr h)
/-- A curve chart of relative dimension one containing the width-one special cusp,
with the map to the actual prime-level scheme. -/
theorem exists_curve_chart_at_infinity : ∃ (V : Scheme) (i : V ⟶ (chart p).left),
    IsOpenImmersion i ∧ cuspPoint p ∈ Set.range i ∧ SmoothOfRelativeDimension 1 (i ≫ (chart p).hom) := by
  obtain ⟨d, hd, he⟩ := exists_etale_cusp_neighborhood p
  let B := Localization.Away d
  let i : Spec (.of B) ⟶ (chart p).left := Spec.map (CommRingCat.ofHom (algebraMap (chartAlgebra p) B))
  let v : Spec (.of B) ⟶ Spec (.of reciprocalLine) := Spec.map (CommRingCat.ofHom (algebraMap reciprocalLine B))
  let l : Spec (.of reciprocalLine) ⟶ base := Spec.map (CommRingCat.ofHom (algebraMap BaseRing reciprocalLine))
  have hev : Etale v := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr he)
  have : SmoothOfRelativeDimension 0 v := (Etale.iff_smoothOfRelativeDimension_zero v).mp hev
  have : SmoothOfRelativeDimension 1 l := line_smooth_dim_one
  refine ⟨Spec (.of B), i, IsOpenImmersion.of_isLocalization d, ?_, ?_⟩
  · exact (PrimeSpectrum.localization_away_comap_range B d).symm ▸ hd
  · have h : i ≫ (chart p).hom = v ≫ l := by
      change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
      rw [← Spec.map_comp, ← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (ratSubring_hom_ext _ _))
    rw [h]
    exact smoothOfRelativeDimension_comp 0 1 v l
open Submission.Obl.Mazur__abelian_hom_connected_finite_factor
open Limits
private theorem connected_spec_domain (B : Type) [CommRing B] [IsDomain B] : ConnectedSpace (Spec (.of B)) := by infer_instance
/-- A smooth relative curve neighborhood contains every point of the cuspidal
fiber, on a single basic affine open of the original chart. -/
theorem exists_curve_chart_at_all_cusps : ∃ (V : Scheme) (i : V ⟶ (chart p).left),
    IsOpenImmersion i ∧ (∀ x : PrimeSpectrum (chartAlgebra p), parameter p ∈ x.asIdeal → x ∈ Set.range i) ∧
      SmoothOfRelativeDimension 1 (i ≫ (chart p).hom) := by
  obtain ⟨b, hs, hb⟩ := exists_smooth_neighborhood_of_cusps p
  let B := Localization.Away b
  let V := Spec (.of B)
  let i : V ⟶ (chart p).left := Spec.map (CommRingCat.ofHom (algebraMap (chartAlgebra p) B))
  have : IsOpenImmersion i := IsOpenImmersion.of_isLocalization b
  have hb' (x : PrimeSpectrum (chartAlgebra p)) (ht : parameter p ∈ x.asIdeal) : x ∈ Set.range i :=
    (PrimeSpectrum.localization_away_comap_range B b).symm ▸ hb x ht
  refine ⟨V, i, inferInstance, hb', ?_⟩
  have hpt : parameter p ∈ (cuspPoint p).asIdeal := by
    change PowerSeries.constantCoeff invJ ∈ maximalIdeal BaseRing
    rw [Submission.Obl.Mazur__x0_section_reducing_to_infinity.invJ_const]; exact Ideal.zero_mem _
  have hne : b ≠ 0 := fun h => hb (cuspPoint p) hpt (h ▸ (cuspPoint p).asIdeal.zero_mem)
  have : IsDomain B := Localization.Away.isDomain hne
  have : ConnectedSpace V := connected_spec_domain B
  have : Smooth (i ≫ (chart p).hom) := by
    change Smooth (Spec.map _ ≫ Spec.map _)
    rw [← Spec.map_comp]
    apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    let f := (algebraMap (chartAlgebra p) B).comp (algebraMap BaseRing (chartAlgebra p))
    change RingHom.Smooth (R := BaseRing) (S := B) f
    rw [ratSubring_hom_ext (A := B) (O := (@Rat.padicValuation 5 ⟨Nat.prime_five⟩).valuationSubring.toSubring)
      f (algebraMap BaseRing B)]
    exact RingHom.smooth_algebraMap.mpr hs
  obtain ⟨n, hn⟩ := exists_smooth_relative_dimension (i ≫ (chart p).hom)
  obtain ⟨D, j, hj, hC, hd⟩ := exists_curve_chart_at_infinity p
  obtain ⟨v, hv⟩ := hb' (cuspPoint p) hpt
  obtain ⟨d, hD⟩ := hC
  have : Nonempty ↑(pullback i j) := ⟨(Scheme.Pullback.exists_preimage_pullback v d (hv.trans hD.symm)).choose⟩
  have hdim : SmoothOfRelativeDimension n (pullback.fst i j ≫ i ≫ (chart p).hom) :=
    Nat.zero_add n ▸ smoothOfRelativeDimension_comp 0 n (pullback.fst i j) (i ≫ (chart p).hom)
  have hdim' : SmoothOfRelativeDimension 1 (pullback.fst i j ≫ i ≫ (chart p).hom) := by
    rw [pullback.condition_assoc]
    exact smoothOfRelativeDimension_comp 0 1 (pullback.snd i j) (j ≫ (chart p).hom)
  exact smooth_dimension_unique _ hdim hdim' ▸ hn
/-- Every cusp point belongs to a smooth relative curve open in the original scheme. -/
theorem exists_smooth_open_at_cusp (x : PrimeSpectrum (chartAlgebra p)) (hx : parameter p ∈ x.asIdeal) :
    ∃ V : (chart p).left.Opens, x ∈ V ∧ SmoothOfRelativeDimension 1 (V.ι ≫ (chart p).hom) := by
  obtain ⟨U, j, hj, h, hs⟩ := exists_curve_chart_at_all_cusps p
  refine ⟨j.opensRange, h x hx, ?_⟩
  rw [← j.isoOpensRange_inv_comp, Category.assoc]
  exact smoothOfRelativeDimension_comp 0 1 j.isoOpensRange.inv (j ≫ (chart p).hom)
end
end Submission.Obl.Mazur__prime_chart_smooth_at_cusps
