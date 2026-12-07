-- Adapted from this LOT tree, o098/x0233 at 5ba9177, Submission/Obl/Mazur__prime_level_jacobian_split_toric_reduction/LevelCrossings/CuspDivisors.lean.
-- Adapted from this tree, o097/x0221, NodalCurve/CuspDivisors.lean at 8059307.
import Submission.Obl.Mazur__prime_level_jacobian_neron_model.LevelCrossings.IntegralCusps
import Submission.Obl.Mazur__prime_level_jacobian_neron_model.LevelCrossings.SectionEquations
namespace Submission.Obl.Mazur__prime_level_jacobian_neron_model.LevelCrossings.IntegralCusps
open AlgebraicGeometry CategoryTheory Limits Polynomial
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartCusps
open Submission.Lib.CurvePicard Submission.Lib.CurvePicardDiagonal
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag
open Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level
open Submission.Obl.Mazur__abelian_hom_connected_finite_factor
open Submission.Obl.Mazur__hecke_translate_unramified_stalk.MarkedRestriction
open ArithmeticCurve MarkedModularOrders MarkedProjectiveLine
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable (p : ℕ) [Fact p.Prime]
abbrev sectionOf (e : A p →+* ℤ) : Over.mk (𝟙 (Spec (.of ℤ))) ⟶ model p :=
  Over.homMk (Spec.map (CommRingCat.ofHom e) ≫ (inclusion p 1).left) (over_int _ _)
theorem infinity_eq : sectionOf p (infinityChar p) = cusp p := by
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom ((PowerSeries.constantCoeff).comp (IntegralModularDisk.disk p))) ≫ _ =
    Spec.map _ ≫ Spec.map _ ≫ _
  rw [← Category.assoc,← Spec.map_comp]
  rfl
/-- The two section images are disjoint even as subsets of the integer model. -/
theorem disjoint_images : Disjoint (Set.range (zeroSection p).left) (Set.range (cusp p).left) := by
  rw [← infinity_eq p]
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨y,he⟩
  have := open_inclusion p 1
  have hh := (inclusion p 1).left.isOpenEmbedding.injective he
  have e : PrimeSpectrum.comap (infinityChar p) y = PrimeSpectrum.comap (zeroChar p) x := hh
  have hn : primitive p ∉ (PrimeSpectrum.comap (infinityChar p) y).asIdeal := by
    change infinityChar p (primitive p) ∉ y.asIdeal
    rw [infinityChar_primitive]
    exact y.isPrime.one_notMem
  apply hn
  rw [e]
  change zeroChar p (primitive p) ∈ x.asIdeal
  rw [zeroChar_primitive]
  exact x.asIdeal.zero_mem
private theorem locally_finitely_presented : LocallyOfFinitePresentation (model p).hom := by
  have : IsProper (model p).hom := proper_structure p
  have : IsNoetherianRing (CommRingCat.of ℤ) := inferInstanceAs (IsNoetherianRing ℤ)
  infer_instance
attribute [local instance] locally_finitely_presented
abbrev smoothOpen := (model p).hom.smoothLocus
private theorem affine_smooth_at {B : Type} [CommRing B] [Algebra.FinitePresentation ℤ B]
    {Y : Scheme} (f : Y ⟶ Spec (.of ℤ)) [LocallyOfFinitePresentation f]
    (i : Spec (.of B) ⟶ Y) [IsOpenImmersion i] (y : PrimeSpectrum B) [Algebra.IsSmoothAt ℤ y.asIdeal] :
    i y ∈ f.smoothLocus := by
  obtain ⟨a, ha, hb⟩ := Algebra.IsSmoothAt.exists_notMem_smooth ℤ y.asIdeal
  let D := Localization.Away a
  let j : Spec (.of D) ⟶ Spec (.of B) := Spec.map (CommRingCat.ofHom (algebraMap B D))
  have : IsOpenImmersion j := Scheme.isOpenImmersion_SpecMap_localizationAway (R := .of B) a
  have hm : Smooth ((j ≫ i) ≫ f) := by
    have eq : (j ≫ i) ≫ f = Spec.map (CommRingCat.ofHom (algebraMap ℤ D)) := over_int _ _
    rw [eq]
    exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (RingHom.smooth_algebraMap.mpr hb)
  have hyj : y ∈ Set.range j := by
    change y ∈ Set.range (PrimeSpectrum.comap (algebraMap B D))
    rwa [PrimeSpectrum.localization_away_comap_range D a]
  obtain ⟨z,rfl⟩ := hyj
  change z ∈ (j ≫ i) ⁻¹ᵁ f.smoothLocus
  rw [Scheme.Hom.preimage_smoothLocus_eq, Scheme.Hom.smoothLocus_eq_top]
  trivial
private theorem smoothOpen_contains (e : A p →+* ℤ) (h : e (t p) = 0) :
    Set.range (sectionOf p e).left ⊆ smoothOpen p := by
  rintro _ ⟨x,rfl⟩
  let i := inclusion p 1
  have := open_inclusion p 1
  let y := PrimeSpectrum.comap e x
  have hy : t p ∈ y.asIdeal := by change e (t p) ∈ x.asIdeal; rw [h]; exact x.asIdeal.zero_mem
  have hsm := smooth_integer_cusps p y.asIdeal hy
  let := (lineMap (sourceParameter p)).toAlgebra
  have : Module.Finite ℤ[X] (A p) := RingHom.finite_algebraMap.mp finite_orders.1
  have : Algebra.FiniteType ℤ (A p) := Algebra.FiniteType.trans (S := ℤ[X]) inferInstance inferInstance
  have : Algebra.FinitePresentation ℤ (A p) := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact affine_smooth_at (model p).hom i.left y
private theorem relative_one : SmoothOfRelativeDimension 1 ((smoothOpen p).ι ≫ (model p).hom) := by
  let X := model p
  let U := smoothOpen p
  let W : Over (Spec (.of ℤ)) := Over.mk (U.ι ≫ X.hom)
  let j : W ⟶ X := Over.homMk U.ι rfl
  have := integral p
  have hU := smoothOpen_contains p (zeroChar p) (zeroChar_t p)
  have : Nonempty U := ⟨⟨_,hU ⟨(⊥ : PrimeSpectrum ℤ),rfl⟩⟩⟩
  have : LocallyOfFinitePresentation W.hom := inferInstanceAs (LocallyOfFinitePresentation (U.ι ≫ (model p).hom))
  have : Smooth W.hom := Scheme.Hom.smoothLocus_eq_top_iff.mp (by
    change (U.ι ≫ X.hom).smoothLocus = ⊤
    rw [← Scheme.Hom.preimage_smoothLocus_eq]
    ext x
    exact iff_of_true x.property trivial)
  have : ConnectedSpace W.left := inferInstanceAs (ConnectedSpace U.toScheme)
  obtain ⟨n, hn⟩ := exists_smooth_relative_dimension W.hom
  let q := scalarMap ℤ ℚ
  let V := (Over.pullback q).obj W
  let g := (Over.pullback q).map j
  have hj : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion U.ι)
  have : IsOpenImmersion g.left := MorphismProperty.overPullbackMap (P := @IsOpenImmersion) q j hj
  have h₁ : SmoothOfRelativeDimension n V.hom :=
    inferInstanceAs (SmoothOfRelativeDimension n (pullback.snd W.hom q))
  obtain ⟨d, hd, hs⟩ := ArithmeticCurve.dimension_away p
  have : SmoothOfRelativeDimension 1 (fiber p ℚ).hom := hs ℚ (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hd))
  have h₂ : SmoothOfRelativeDimension 1 V.hom := by
    rw [← g.w]
    exact smoothOfRelativeDimension_comp 0 1 g.left (fiber p ℚ).hom
  let s := (zeroSection p).left
  let hUs : Set.range s ⊆ Set.range U.ι := U.range_ι ▸ hU
  let t' := IsOpenImmersion.lift U.ι s hUs
  let t'' : Over.mk (𝟙 (Spec (.of ℤ))) ⟶ W :=
    Over.homMk t' (by change t' ≫ U.ι ≫ X.hom = _; rw [← Category.assoc,IsOpenImmersion.lift_fac]; exact (zeroSection p).w)
  have : Nonempty V.left := ⟨(Submission.Lib.GeometricDivisors.pullSection q t'').left (IsLocalRing.closedPoint ℚ)⟩
  exact (smooth_dimension_unique V.hom h₁ h₂) ▸ hn
private theorem cusp_equations (s t' : Over.mk (𝟙 (Spec (.of ℤ))) ⟶ model p)
    (hs : Set.range s.left ⊆ smoothOpen p) (ht : Disjoint (Set.range s.left) (Set.range t'.left)) :
    ∃ E : EffectiveEquations (model p).left, ∀ y, stalkIdeal s.left.ker y =
      Ideal.span {(model p).left.presheaf.germ _ y (E.mem y) (E.sectionAt y)} := by
  have hi := integral p
  have hp : IsProper (model p).hom := proper_structure p
  have := relative_one p
  have hw : s.left ≫ (model p).hom  = 𝟙 (Spec (.of ℤ)) := s.w
  have : IsClosedImmersion (s.left ≫ (model p).hom) :=
    (congrArg (fun f : Spec (.of ℤ) ⟶ Spec (.of ℤ) ↦ IsClosedImmersion f) hw).mpr inferInstance
  have : IsClosedImmersion s.left := .of_comp s.left (model p).hom
  apply exists_effectiveEquations
  · change genericPoint (model p).left ∉ (s.left.ker.support : Set (model p).left)
    rw [Scheme.Hom.support_ker,s.left.isClosedEmbedding.isClosed_range.closure_eq]
    intro h
    let z := t'.left (⊥ : PrimeSpectrum ℤ)
    have hz := ((genericPoint_spec (model p).left).specializes (Set.mem_univ z)).mem_closed
      s.left.isClosedEmbedding.isClosed_range h
    exact Set.disjoint_left.mp ht hz ⟨_,rfl⟩
  · exact SectionEquations.generator_on_open _ _ hw _ hs
theorem zero_equations : ∃ E : EffectiveEquations (model p).left, ∀ y,
    stalkIdeal (zeroSection p).left.ker y = Ideal.span {(model p).left.presheaf.germ _ y (E.mem y) (E.sectionAt y)} :=
  cusp_equations p _ _ (smoothOpen_contains p _ (zeroChar_t p)) (disjoint_images p)
theorem infinity_equations : ∃ E : EffectiveEquations (model p).left, ∀ y,
    stalkIdeal (cusp p).left.ker y = Ideal.span {(model p).left.presheaf.germ _ y (E.mem y) (E.sectionAt y)} :=
  cusp_equations p _ _ (infinity_eq p ▸ smoothOpen_contains p _ (infinityChar_t p)) (disjoint_images p).symm
end
end Submission.Obl.Mazur__prime_level_jacobian_neron_model.LevelCrossings.IntegralCusps
