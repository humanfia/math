-- Adapted from: here:o047
import Mathlib
import Submission.Lib.FiniteProjectiveLineFiber.ReciprocalCover
import Submission.Lib.PrimeChartCompactification.ProjectiveLine
namespace Submission.Lib.FiniteProjectiveLineFiber
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open Submission.Lib.PrimeChartCompactification.ProjectiveLine
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
universe u
variable {R : Type u} [CommRing R]
variable {f g : MvPolynomial (Fin 2) R}
private theorem spec_sections_away (hf : f ∈ grading R 1) :
    Spec.map (Proj.awayToSection (grading R) f) ≫ Proj.awayι (grading R) f hf zero_lt_one =
      (Proj.isAffineOpen_basicOpen (grading R) f hf zero_lt_one).fromSpec := by
  let H := Proj.isAffineOpen_basicOpen (grading R) f hf zero_lt_one
  rw [← cancel_epi H.isoSpec.hom, H.isoSpec_hom_fromSpec, ← Category.assoc,
    ← Proj.basicOpenIsoSpec_inv_ι]
  exact Iso.hom_inv_id_assoc (Proj.basicOpenIsoSpec (grading R) f hf zero_lt_one) _
/-- The ratio of two homogeneous elements of degree one as a section on the
basic open where its denominator is invertible. -/
abbrev ratioSection (hf : f ∈ grading R 1) (hg : g ∈ grading R 1) :=
  Proj.awayToSection (grading R) f (Away.isLocalizationElem hf hg)
theorem basicOpen_ratioSection (hf : f ∈ grading R 1) (hg : g ∈ grading R 1) :
    Proj.basicOpen (grading R) f ⊓ Proj.basicOpen (grading R) g =
      (Proj (grading R)).basicOpen (ratioSection hf hg) := by
  let H := Proj.isAffineOpen_basicOpen (grading R) f hf zero_lt_one
  have hpre : H.fromSpec ⁻¹ᵁ Proj.basicOpen (grading R) g =
      PrimeSpectrum.basicOpen (ratioSection hf hg) := by
    rw [← spec_sections_away hf, Scheme.Hom.comp_preimage,
      Proj.awayι_preimage_basicOpen _ hf zero_lt_one hg zero_lt_one]
    rfl
  rw [← H.fromSpec_image_basicOpen, ← hpre]
  apply TopologicalSpace.Opens.ext
  change _ = H.fromSpec '' (H.fromSpec ⁻¹' (Proj.basicOpen (grading R) g : Set _))
  rw [Set.image_preimage_eq_range_inter, H.range_fromSpec]
  rfl
private theorem reciprocal_on_product (hf : f ∈ grading R 1) (hg : g ∈ grading R 1)
    (W : (Proj (grading R)).Opens) (hW : W = Proj.basicOpen (grading R) (f*g))
    (h₁ : W ≤ Proj.basicOpen (grading R) f) (h₂ : W ≤ Proj.basicOpen (grading R) g) :
    (Proj (grading R)).presheaf.map (homOfLE h₁).op (ratioSection hf hg) *
      (Proj (grading R)).presheaf.map (homOfLE h₂).op (ratioSection hg hf) = 1 := by
  subst W
  let z := Away.isLocalizationElem hf hg
  let w := Away.isLocalizationElem hg hf
  let A := Proj.awayToSection (grading R) (f*g)
  have hleft : (Proj (grading R)).presheaf.map (homOfLE h₁).op (ratioSection hf hg) =
      A (awayMap (grading R) hg (rfl : f*g=f*g) z) :=
    (congrArg (fun h : CommRingCat.of (Away (grading R) f) ⟶ _ ↦ h z)
      (Proj.awayMap_awayToSection (grading R) hg (rfl : f*g=f*g))).symm
  have hright : (Proj (grading R)).presheaf.map (homOfLE h₂).op (ratioSection hg hf) =
      A (awayMap (grading R) hf (mul_comm f g) w) :=
    (congrArg (fun h : CommRingCat.of (Away (grading R) g) ⟶ _ ↦ h w)
      (Proj.awayMap_awayToSection (grading R) hf (mul_comm f g))).symm
  rw [hleft, hright, ← map_mul]
  apply Eq.trans _ (map_one A.hom)
  apply congrArg A
  apply HomogeneousLocalization.val_injective
  simp only [z, w, Away.isLocalizationElem, awayMap_mk, val_mul, Away.val_mk,
    val_one, Localization.mk_mul, pow_one]
  rw [← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  use 1
  simp
  ring
theorem reciprocal_ratioSections (hf : f ∈ grading R 1) (hg : g ∈ grading R 1) :
    (Proj (grading R)).presheaf.map (homOfLE (inf_le_left :
      Proj.basicOpen (grading R) f ⊓ Proj.basicOpen (grading R) g ≤ _)).op (ratioSection hf hg) *
    (Proj (grading R)).presheaf.map (homOfLE (inf_le_right :
      Proj.basicOpen (grading R) f ⊓ Proj.basicOpen (grading R) g ≤ _)).op (ratioSection hg hf) = 1 :=
  reciprocal_on_product hf hg _ (Proj.basicOpen_mul _ f g).symm _ _
open scoped Polynomial
private abbrev coordDeg (R : Type*) [CommRing R] (i : Fin 2) :
    MvPolynomial.X i ∈ grading R 1 := MvPolynomial.isHomogeneous_X R i
private theorem affineEquiv_parameter :
    affineEquiv R (Away.isLocalizationElem (coordDeg R 1) (coordDeg R 0)) = Polynomial.X := by
  let ev : MvPolynomial (Fin 2) R →+* R[X] :=
    (MvPolynomial.aeval ![Polynomial.X, (1 : R[X])]).toRingHom
  have he : ev (coordinate R) = 1 := by simp [ev, coordinate]
  change Localization.awayLift ev (coordinate R) (he ▸ isUnit_one)
    (Localization.mk ((MvPolynomial.X 0)^1) ⟨coordinate R ^ 1, 1, rfl⟩) = _
  rw [Localization.awayLift_mk _ _ _ (1 : R[X]) (by rw [he, one_mul])]
  simp [ev]
private theorem finite_polynomial_chart :
    let := openScalars (structureMap R) (Proj.basicOpen (grading R) (coordinate R))
    (Polynomial.aeval (R := R) (ratioSection (coordDeg R 1) (coordDeg R 0))).toRingHom.Finite := by
  let U := Proj.basicOpen (grading R) (coordinate R)
  let H := Proj.isAffineOpen_basicOpen (grading R) (coordinate R) (coordDeg R 1) zero_lt_one
  let I := Proj.basicOpenIsoAway (grading R) (coordinate R) (coordDeg R 1) zero_lt_one
  let e : Γ(Proj (grading R),U) ≃+* R[X] :=
    I.symm.commRingCatIsoToRingEquiv.trans (affineEquiv R)
  have ec (z : Away (grading R) (coordinate R)) : e (I.hom z) = affineEquiv R z := by
    exact congrArg (affineEquiv R) (I.commRingCatIsoToRingEquiv.symm_apply_apply z)
  have eChart : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ H.fromSpec = affineChart R := by
    rw [← spec_sections_away (coordDeg R 1), ← Category.assoc, ← Spec.map_comp]
    change Spec.map _ ≫ _ = Spec.map _ ≫ _
    congr 2
    exact CommRingCat.hom_ext (RingHom.ext ec)
  let := openScalars (structureMap R) U
  have eBase : CommRingCat.ofHom (algebraMap R Γ(Proj (grading R),U)) ≫ CommRingCat.ofHom e.toRingHom =
      CommRingCat.ofHom (algebraMap R R[X]) := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← fromSpec_over_base (structureMap R) H, ← Category.assoc, eChart,
      affineChart_structureMap]
  let E : Γ(Proj (grading R),U) ≃ₐ[R] R[X] :=
    AlgEquiv.ofRingEquiv (f := e) (fun r ↦ congrArg (fun u : CommRingCat.of R ⟶ _ ↦ u r) eBase)
  let a := ratioSection (coordDeg R 1) (coordDeg R 0)
  have hX : E a = Polynomial.X := (ec _).trans affineEquiv_parameter
  apply RingHom.Finite.of_surjective
  intro y
  refine ⟨E y, E.injective ?_⟩
  change E (Polynomial.aeval a (E y)) = E y
  rw [← Polynomial.aeval_algHom_apply E a, hX, Polynomial.aeval_X_left_apply]
private theorem coordinate_open_cover :
    Proj.basicOpen (grading R) (coordinate R) ⊔ Proj.basicOpen (grading R) (MvPolynomial.X 0) = ⊤ := by
  let X := MvPolynomial.X (R := R) (σ := Fin 2)
  have hgen : Algebra.adjoin (grading R 0) (Set.range X) = ⊤ := by
    apply top_unique
    intro z hz
    clear hz
    induction z using MvPolynomial.induction_on with
    | C r => exact Subalgebra.algebraMap_mem _ (algebraMap R (grading R 0) r)
    | add f g hf hg => exact add_mem hf hg
    | mul_X f i hf => exact mul_mem hf (Algebra.subset_adjoin ⟨i, rfl⟩)
  have hc := Proj.iSup_basicOpen_eq_top' (grading R) X (fun i ↦ ⟨1, coordDeg R i⟩) hgen
  apply top_unique
  intro z _
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (hc.ge (Set.mem_univ z))
  fin_cases i
  · exact Or.inr hi
  · exact Or.inl hi
/-- A finite cover of the projective line whose global functions come from the
base has preconnected fibers over principal maximal ideals. -/
theorem preconnected_fiber_finite_projective_line [IsNoetherianRing R] {X : Scheme}
    (m : X ⟶ Proj (grading R)) [IsFinite m] [IsIso (m ≫ structureMap R).appTop]
    (π : R) [(Ideal.span {π}).IsMaximal] {K : Type u} [CommRing K]
    (q : R →+* K) (hq : Function.Surjective q) (hker : RingHom.ker q = Ideal.span {π}) :
    PreconnectedSpace ↥(Limits.pullback (m ≫ structureMap R) (Spec.map (CommRingCat.ofHom q))) := by
  let hf := coordDeg R 1
  let hg := coordDeg R 0
  apply preconnected_fiber_of_finite_cover_of_parameters (structureMap R) m
    (Proj.isAffineOpen_basicOpen _ _ hf zero_lt_one) (Proj.isAffineOpen_basicOpen _ _ hg zero_lt_one)
    coordinate_open_cover (ratioSection hf hg) (ratioSection hg hf) (basicOpen_ratioSection hf hg)
    _ (reciprocal_ratioSections hf hg) finite_polynomial_chart π q hq hker
  rw [inf_comm, basicOpen_ratioSection]
/-- A section supplies a point on the closed fiber. A principal maximal ideal
therefore suffices for connectedness over any Noetherian local base. -/
theorem connected_closed_fiber_of_pointed_cover [IsNoetherianRing R] [IsLocalRing R]
    [(IsLocalRing.maximalIdeal R).IsPrincipal] {X : Scheme} (m : X ⟶ Proj (grading R))
    [IsFinite m] [IsIso (m ≫ structureMap R).appTop]
    (s : Spec (.of R) ⟶ X) (hs : s ≫ (m ≫ structureMap R) = 𝟙 _) :
    ConnectedSpace ↥(Limits.pullback (m ≫ structureMap R)
      (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))) := by
  obtain ⟨π,hπ⟩ := (Submodule.IsPrincipal.principal (IsLocalRing.maximalIdeal R))
  change IsLocalRing.maximalIdeal R = Ideal.span {π} at hπ
  have : (Ideal.span {π}).IsMaximal := hπ ▸ IsLocalRing.maximalIdeal.isMaximal R
  have := preconnected_fiber_finite_projective_line m π (IsLocalRing.residue R)
    IsLocalRing.residue_surjective (IsLocalRing.ker_residue.trans hπ)
  let q := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  let t := Limits.pullback.lift (q ≫ s) (𝟙 _) (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp])
  exact ⟨⟨t (IsLocalRing.closedPoint (IsLocalRing.ResidueField R))⟩⟩
end
end Submission.Lib.FiniteProjectiveLineFiber
