import Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five.NormalizationModel
import Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five.ReducedDivisor
namespace Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five
open AlgebraicGeometry CategoryTheory Limits TensorProduct
universe u
/-- A section of an integral morphism defined over an extension ring descends
when the base ring is integrally closed in the extension ring. -/
theorem extend_affine_integral_lift (C L : Type u) [CommRing C] [CommRing L] [Algebra C L]
    [IsIntegrallyClosedIn C L] {Z : Scheme.{u}} (v : Z ⟶ Spec (.of C)) [IsIntegralHom v]
    (g : Spec (.of L) ⟶ Z)
    (hg : g ≫ v = Spec.map (CommRingCat.ofHom (algebraMap C L))) :
    ∃ s : Spec (.of C) ⟶ Z, Spec.map (CommRingCat.ofHom (algebraMap C L)) ≫ s = g ∧
      s ≫ v = 𝟙 _ := by
  have : IsAffine Z := isAffine_of_isAffineHom v
  let V := Γ(Z, ⊤)
  let a := Spec.preimage (Z.isoSpec.inv ≫ v)
  let b := Spec.preimage (g ≫ Z.isoSpec.hom)
  have ha : a.hom.IsIntegral := IsIntegralHom.SpecMap_iff.mp (by
    rw [Spec.map_preimage]; infer_instance)
  have hab : a ≫ b = CommRingCat.ofHom (algebraMap C L) := by
    apply Spec.map_injective
    simp [a, b, hg]
  let := a.hom.toAlgebra
  let b' : V →ₐ[C] L := ⟨b.hom, fun c ↦ congrArg (fun h ↦ CommRingCat.Hom.hom h c) hab⟩
  have hint (x : V) : _root_.IsIntegral C x := ha x
  let E := integralClosure C L
  let c : C →ₐ[C] E := Algebra.ofId _ _
  have hc : Function.Bijective c := by
    refine ⟨fun x y h ↦ IsIntegralClosure.algebraMap_injective C C L (congrArg Subtype.val h), ?_⟩
    intro z
    obtain ⟨x, hx⟩ := (IsIntegralClosure.isIntegral_iff (A := C)).mp z.property
    exact ⟨x, Subtype.ext hx⟩
  let e := AlgEquiv.ofBijective c hc
  let d := e.symm.toAlgHom.comp (b'.codRestrict E (fun x ↦ (hint x).map b'))
  have hd : (algebraMap C L).comp d.toRingHom = b.hom := by
    ext x
    exact congrArg Subtype.val (e.apply_symm_apply ((b'.codRestrict E
      (fun x ↦ (hint x).map b')) x))
  let s := Spec.map (CommRingCat.ofHom d.toRingHom) ≫ Z.isoSpec.inv
  refine ⟨s, ?_, ?_⟩
  · apply (cancel_mono Z.isoSpec.hom).mp
    rw [Category.assoc, show s ≫ Z.isoSpec.hom = Spec.map (CommRingCat.ofHom d.toRingHom) by simp [s],
      ← Spec.map_comp, ← Spec.map_preimage (g ≫ Z.isoSpec.hom)]
    exact congrArg Spec.map (CommRingCat.hom_ext hd)
  · change (Spec.map _ ≫ Z.isoSpec.inv) ≫ v = 𝟙 _
    rw [Category.assoc, ← Spec.map_preimage (Z.isoSpec.inv ≫ v), ← Spec.map_comp,
      ← Spec.map_id]
    apply congrArg Spec.map
    ext c
    exact d.commutes c
/-- For a flat algebra with reduced closed fiber, every integral extension of
a generic section descends to the affine chart. -/
theorem closedIn_generic_tensor {R K C : Type u} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] [CommRing C] [Algebra R C]
    [Module.Flat R C] (π : R) [IsLocalization.Away π K]
    [IsReduced (C ⧸ Ideal.span {algebraMap R C π})] :
    IsIntegrallyClosedIn C (C ⊗[R] K) := by
  have hloc := IsLocalization.tensor (S := C) K (.powers π)
  rw [Algebra.algebraMapSubmonoid, Submonoid.map_powers] at hloc
  exact integrallyClosedIn_away_of_reduced (algebraMap R C π) (Algebra.TensorProduct.includeLeft_injective (R := R) (S := R) (A := C) (B := K)
    (IsFractionRing.injective R K))
private theorem normalization_over_affine {C L : Type u} [CommRing C] [CommRing L] [Algebra C L]
    [IsIntegrallyClosedIn C L] {U : Scheme.{u}} (p : U ⟶ Spec (.of C))
    [QuasiCompact p] [QuasiSeparated p] (e : Spec (.of L) ≅ U)
    (he : e.hom ≫ p = Spec.map (CommRingCat.ofHom (algebraMap C L))) :
    IsIso p.fromNormalization := by
  obtain ⟨s, hs, ht⟩ := extend_affine_integral_lift C L p.fromNormalization
    (e.hom ≫ p.toNormalization) (by rw [Category.assoc, p.toNormalization_fromNormalization, he])
  apply isIso_fromNormalization_of_section p s _ ht
  apply (cancel_epi e.hom).mp
  rw [← Category.assoc, he, hs]
private theorem localization_away_dvr {R K : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {π : R} (hp : Irreducible π) : IsLocalization.Away π K := by
  let A := Localization.Away π
  have h : IsFractionRing R A := by
    apply IsLocalization.of_le_of_exists_dvd (Submonoid.powers π)
    · rintro _ ⟨n, rfl⟩
      exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
    · intro x hx
      obtain ⟨n, a, ha⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
        (mem_nonZeroDivisors_iff_ne_zero.mp hx) hp
      exact ⟨_, ⟨n, rfl⟩, by simp [ha]⟩
  exact (IsLocalization.isLocalization_iff_of_algEquiv (.powers π)
    (IsLocalization.algEquiv (nonZeroDivisors R) A K)).mp inferInstance
private theorem reduced_chart_divisor {R C : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CommRing C] [Algebra R C]
    (h : GeometricallyReduced (Spec.map (CommRingCat.ofHom (algebraMap R C))))
    {π : R} (hp : Irreducible π) : IsReduced (C ⧸ Ideal.span {algebraMap R C π}) := by
  let I := IsLocalRing.maximalIdeal R
  let k := IsLocalRing.ResidueField R
  have hI : I.map (algebraMap R C) = Ideal.span {algebraMap R C π} := by
    simp [I, hp.maximalIdeal_eq, Ideal.map_span]
  let i := Spec.map (CommRingCat.ofHom (algebraMap R k))
  let w := Spec.map (CommRingCat.ofHom (algebraMap R C))
  have : AlgebraicGeometry.IsReduced (pullback w i) :=
    h.geometrically_isReduced i _ _ (.of_hasPullback w i)
  have he := isReduced_of_isOpenImmersion (pullbackSpecIso R C k).inv
  have : _root_.IsReduced (C ⊗[R] (R ⧸ I)) := (affine_isReduced_iff (.of (C ⊗[R] k))).mp he
  rw [← hI]
  let e := Algebra.TensorProduct.quotIdealMapEquivTensorQuot C I
  exact isReduced_of_injective e e.injective
/-- A flat model with geometrically reduced fibers over a DVR is integrally
closed in its generic fiber. This applies to products as well. -/
theorem isIso_fromNormalization_of_reduced_fibers {R K : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} (w : X ⟶ Spec (.of R)) [Flat w] [GeometricallyReduced w] :
    IsIso (pullback.fst w (Spec.map (CommRingCat.ofHom (algebraMap R K)))).fromNormalization := by
  let i := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let p := pullback.fst w i
  change IsIso p.fromNormalization
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := .isomorphisms _) X.affineCover).mpr
  intro z
  let C := X.affineOpenCover.X z
  let j : Spec C ⟶ X := X.affineOpenCover.f z
  let φ := Spec.preimage (j ≫ w)
  let : Algebra R C := φ.hom.toAlgebra
  have hj : j ≫ w = Spec.map (CommRingCat.ofHom (algebraMap R C)) := (Spec.map_preimage _).symm
  have hjopen : IsOpenImmersion j := X.affineCover.map_prop z
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have : IsLocalization.Away π K := localization_away_dvr hπ
  have hf : Flat (Spec.map (CommRingCat.ofHom (algebraMap R C))) := hj ▸ inferInstanceAs (Flat (j ≫ w))
  have : Module.Flat R C := RingHom.flat_algebraMap_iff.mp (Flat.SpecMap_iff.mp hf)
  have hred : GeometricallyReduced (j ≫ w) := by
    constructor
    rw [geometrically_iff_of_isClosedUnderIsomorphisms]
    intro F _ s
    let f := pullback.map (j ≫ w) s w s j (𝟙 _) (𝟙 _) (by simp) (by simp)
    have hpb : IsPullback (pullback.fst (j ≫ w) s) f j (pullback.fst w s) := by
      apply IsPullback.of_bot _ _ (IsPullback.of_hasPullback w s)
      · simpa [f] using IsPullback.of_hasPullback (j ≫ w) s
      · simp [f]
    have : IsOpenImmersion f := MorphismProperty.of_isPullback hpb hjopen
    have : AlgebraicGeometry.IsReduced (pullback w s) :=
      GeometricallyReduced.geometrically_isReduced s _ _ (.of_hasPullback w s)
    exact isReduced_of_isOpenImmersion f
  have := reduced_chart_divisor (hj ▸ hred) hπ
  have htest := closedIn_generic_tensor (K := K) (C := C) π
  let p' := pullback.snd p j
  let e := (pullbackSpecIso R C K).symm ≪≫ pullback.congrHom hj.symm rfl ≪≫
    (pullbackRightPullbackFstIso w i j).symm ≪≫ pullbackSymmetry j p
  have he : e.hom ≫ p' = Spec.map (CommRingCat.ofHom (algebraMap C (C ⊗[R] K))) := by
    simp [e, p', p, i]
  have hn := @normalization_over_affine C (C ⊗[R] K) C.commRing inferInstance inferInstance htest _ p' _ _ e he
  change IsIso (pullback.snd p.fromNormalization j)
  rw [← isIso_comp_left_iff (p.normalizationPullback j), p.normalizationPullback_snd]
  exact hn
end Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five
