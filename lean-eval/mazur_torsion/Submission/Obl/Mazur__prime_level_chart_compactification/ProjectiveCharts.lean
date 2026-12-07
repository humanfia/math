import Submission.Lib.PrimeChartFiniteJ
namespace Submission.Obl.Mazur__prime_level_chart_compactification
open AlgebraicGeometry CategoryTheory Limits
open Submission.Lib.PrimeChartCompactification.ProjectiveLine
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
variable (R : Type*) [CommRing R]
/-- The standard opens where t and j are finite cover the projective line. -/
theorem mem_coordinate_open (x : Proj (grading R)) :
    x ∈ Proj.basicOpen (grading R) (MvPolynomial.X 0) ∨
      x ∈ Proj.basicOpen (grading R) (coordinate R) := by
  have hgen : Algebra.adjoin (grading R 0) (Set.range (MvPolynomial.X (R := R) (σ := Fin 2))) = ⊤ := by
    apply top_unique
    intro z hz
    clear hz
    induction z using MvPolynomial.induction_on with
    | C r => exact Subalgebra.algebraMap_mem _ (algebraMap R (grading R 0) r)
    | add f g hf hg => exact add_mem hf hg
    | mul_X f i hf => exact mul_mem hf (Algebra.subset_adjoin ⟨i, rfl⟩)
  have hcov := Proj.iSup_basicOpen_eq_top' (grading R) _ (fun i ↦
    ⟨1, MvPolynomial.isHomogeneous_X R i⟩) hgen
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (hcov.ge (Set.mem_univ x))
  fin_cases i
  · exact Or.inl hi
  · exact Or.inr hi
/-- The polynomial chart covers D₊(X₁). -/
theorem range_affineChart :
    Set.range (affineChart R) = Proj.basicOpen (grading R) (coordinate R) := by
  have : IsIso (CommRingCat.ofHom (affineEquiv R).toRingHom) :=
    (affineEquiv R).toCommRingCatIso.isIso_hom
  have := openImmersion_affineChart R
  rw [← Scheme.Hom.coe_opensRange (affineChart R)]
  rw [show (affineChart R).opensRange = _ from
    Scheme.Hom.opensRange_comp_of_isIso _ _, Proj.opensRange_awayι]
/-- In the polynomial coordinates of D₊(X₁), the open D₊(X₀) is D(t). -/
theorem affineChart_preimage_finiteJ :
    affineChart R ⁻¹ᵁ Proj.basicOpen (grading R) (MvPolynomial.X 0) =
      PrimeSpectrum.basicOpen (Polynomial.X : Polynomial R) := by
  let h₁ : coordinate R ∈ grading R 1 := MvPolynomial.isHomogeneous_X R 1
  let h₀ : MvPolynomial.X 0 ∈ grading R 1 := MvPolynomial.isHomogeneous_X R 0
  rw [affineChart, Scheme.Hom.comp_preimage, Proj.awayι_preimage_basicOpen _ h₁ zero_lt_one h₀ zero_lt_one]
  change PrimeSpectrum.basicOpen (affineEquiv R (HomogeneousLocalization.Away.isLocalizationElem h₁ h₀)) = _
  congr 1
  let e : MvPolynomial (Fin 2) R →+* Polynomial R := (MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial R)]).toRingHom
  have he : e (coordinate R) = 1 := by simp [e, coordinate]
  change Localization.awayLift e (coordinate R) (he ▸ isUnit_one) (Localization.mk ((MvPolynomial.X 0)^1)
    ⟨coordinate R ^ 1, 1, rfl⟩) = _
  rw [Localization.awayLift_mk _ _ _ (1 : Polynomial R) (by rw [he, one_mul])]
  simp [e]
/-- A proper chart over an open of the target exhausts the inverse image of
that open in a separated model containing the chart densely. -/
theorem mem_range_of_proper_chart {U C A P : Scheme} (i : U ⟶ C) (h : C ⟶ P)
    (q : U ⟶ A) (a : A ⟶ P) [IsDominant i] [IsProper q] [IsOpenImmersion a]
    [IsSeparated h] (w : i ≫ h = q ≫ a) (x : C) (hx : h x ∈ Set.range a) :
    x ∈ Set.range i := by
  let l := pullback.lift i q w
  have hl₁ : l ≫ pullback.fst h a = i := pullback.lift_fst ..
  have hl₂ : l ≫ pullback.snd h a = q := pullback.lift_snd ..
  have : IsProper (l ≫ pullback.snd h a) := hl₂.symm ▸ ‹IsProper q›
  have : IsDominant (l ≫ pullback.fst h a) := hl₁.symm ▸ ‹IsDominant i›
  have := IsProper.of_comp l (pullback.snd h a)
  have := IsDominant.of_comp_of_isOpenImmersion l (pullback.fst h a)
  have hx' : x ∈ Set.range (pullback.fst h a) := by
    rw [IsOpenImmersion.range_pullbackFst]
    exact hx
  obtain ⟨z, rfl⟩ := hx'
  obtain ⟨y, rfl⟩ := l.surjective z
  exact ⟨y, congrArg (fun f : U ⟶ C ↦ f y) hl₁.symm⟩
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartNormalization
open Submission.Lib.PrimeChartCompactification.ChartModel Submission.Lib.PrimeChartFiniteJ
private abbrev toAffineLine (p : ℕ) : (chart p).left ⟶ Spec (.of (Polynomial BaseRing)) :=
  Spec.map (CommRingCat.ofHom (lineToChart p).toRingHom) ≫
    Spec.map (CommRingCat.ofHom reciprocalLineEquiv.toRingHom)
private theorem finite_toAffineLine (p : ℕ) [Fact p.Prime] : IsFinite (toAffineLine p) := by
  have : IsFinite (Spec.map (CommRingCat.ofHom (lineToChart p).toRingHom)) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr (chart_module_finite p))
  have : IsIso (CommRingCat.ofHom reciprocalLineEquiv.toRingHom) :=
    reciprocalLineEquiv.toRingEquiv.toCommRingCatIso.isIso_hom
  exact MorphismProperty.comp_mem (@IsFinite) _ _
    ‹IsFinite (Spec.map (CommRingCat.ofHom (lineToChart p).toRingHom))›
    (inferInstance : IsFinite (Spec.map (CommRingCat.ofHom reciprocalLineEquiv.toRingHom)))
variable (p : ℕ) [Fact p.Prime]
private theorem inclusion_projection :
    (inclusion p).left ≫ projection p = toAffineLine p ≫ affineChart BaseRing := by
  have : IsAffine (chart p).left := inferInstanceAs (IsAffine (Spec (.of (chartAlgebra p))))
  have := proper_structureMap BaseRing
  have := quasiSeparatedSpace_of_quasiSeparated (structureMap BaseRing)
  exact Scheme.Hom.toNormalization_fromNormalization (toProjectiveLine p)
/-- Once the model is proper over the base, its integral projection to the
separated projective line is finite. -/
theorem finite_projection [IsProper (curve p).hom] : IsFinite (projection p) := by
  have : IsAffine (chart p).left := inferInstanceAs (IsAffine (Spec (.of (chartAlgebra p))))
  have := proper_structureMap BaseRing
  have := quasiSeparatedSpace_of_quasiSeparated (structureMap BaseRing)
  have : IsIntegralHom (projection p) := inferInstanceAs
    (IsIntegralHom (toProjectiveLine p).fromNormalization)
  have : IsProper (projection p ≫ structureMap BaseRing) := ‹IsProper (curve p).hom›
  have := IsProper.of_comp (projection p) (structureMap BaseRing)
  exact IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance, inferInstance⟩
/-- Each point outside the finite-j open lifts to a prime of the original
chart containing its reciprocal-j parameter. -/
theorem exists_cusp_of_not_mem_finiteJ (x : (curve p).left) (hx : x ∉ finiteJ p) :
    ∃ y : PrimeSpectrum (chartAlgebra p), parameter p ∈ y.asIdeal ∧ (inclusion p).left y = x := by
  have hx₀ : projection p x ∉ Proj.basicOpen (grading BaseRing) (MvPolynomial.X 0) := hx
  have hx₁ := (mem_coordinate_open BaseRing (projection p x)).resolve_left hx₀
  have hr : projection p x ∈ Set.range (affineChart BaseRing) := by
    rw [range_affineChart]
    exact hx₁
  have := finite_toAffineLine p
  have := dominant_inclusion p
  have := openImmersion_affineChart BaseRing
  have : IsSeparated (projection p ≫ structureMap BaseRing) := separated_curve p
  have := IsSeparated.of_comp (projection p) (structureMap BaseRing)
  obtain ⟨y, rfl⟩ := mem_range_of_proper_chart _ _ _ _ (inclusion_projection p) x hr
  refine ⟨y, ?_, rfl⟩
  by_contra ht
  apply hx₀
  change y ∈ ((inclusion p).left ≫ projection p) ⁻¹ᵁ Proj.basicOpen _ _
  rw [inclusion_projection, Scheme.Hom.comp_preimage, affineChart_preimage_finiteJ]
  change (lineToChart p) (reciprocalLineEquiv Polynomial.X) ∉ y.asIdeal
  have he : (lineToChart p) (reciprocalLineEquiv Polynomial.X) = parameter p :=
    congrArg (lineToChart p) (Polynomial.algEquivOfTranscendental_apply_X invJ invJ_transcendental)
  rwa [he]
/-- Smoothness on the finite-j open and on cusp neighborhoods suffices on the
whole relative normalization. -/
theorem smooth_of_finiteJ_of_cusps
    (hj : SmoothOfRelativeDimension 1 ((finiteJ p).ι ≫ (curve p).hom))
    (hc : ∀ y : PrimeSpectrum (chartAlgebra p), parameter p ∈ y.asIdeal →
      ∃ V : (chart p).left.Opens, y ∈ V ∧ SmoothOfRelativeDimension 1 (V.ι ≫ (chart p).hom)) :
    SmoothOfRelativeDimension 1 (curve p).hom := by
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{0} 1) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @SmoothOfRelativeDimension 1)
  have := openImmersion_inclusion p
  have hn (x : (curve p).left) : ∃ V : (curve p).left.Opens, x ∈ V ∧
      SmoothOfRelativeDimension 1 (V.ι ≫ (curve p).hom) := by
    by_cases hx : x ∈ finiteJ p
    · exact ⟨finiteJ p, hx, hj⟩
    obtain ⟨y, hy, rfl⟩ := exists_cusp_of_not_mem_finiteJ p x hx
    obtain ⟨V, hV, hs⟩ := hc y hy
    let g := V.ι ≫ (inclusion p).left
    have hg : SmoothOfRelativeDimension 1 (g ≫ (curve p).hom) := by
      simpa only [g, Category.assoc, Over.w] using hs
    refine ⟨g.opensRange, ⟨⟨y, hV⟩, rfl⟩, ?_⟩
    rw [← g.isoOpensRange_inv_comp, Category.assoc]
    exact IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension 1) hg _
  choose V hx hs using hn
  apply IsZariskiLocalAtSource.of_iSup_eq_top (P := @SmoothOfRelativeDimension 1) V _ hs
  exact top_unique fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hx x⟩
end
end Submission.Obl.Mazur__prime_level_chart_compactification
