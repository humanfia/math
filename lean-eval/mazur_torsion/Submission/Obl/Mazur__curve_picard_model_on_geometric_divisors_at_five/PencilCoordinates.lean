import Submission.Obl.Mazur__normalized_finite_j_open_smooth.ProjectiveCoordinates
import Submission.Lib.FiniteProjectiveLineFiber.ReciprocalCover
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.EtalePencil
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace PencilCoordinates
open AlgebraicGeometry CategoryTheory HomogeneousLocalization Polynomial
open Submission.Lib.PrimeChartCompactification.ProjectiveLine
open Submission.Lib.FiniteProjectiveLineFiber
open Mazur__normalized_finite_j_open_smooth
open scoped Polynomial
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (R : Type u) [CommRing R]
abbrev L₁ := coordOpen R 1
abbrev L₀ := coordOpen R 0
abbrev t₁ := coordSection R 1 0
abbrev t₀ := coordSection R 0 1
theorem cover : L₁ R ⊔ L₀ R = ⊤ := by
  let vars := MvPolynomial.X (R := R) (σ := Fin 2)
  have : IsScalarTower R (grading R 0) (MvPolynomial (Fin 2) R) :=
    IsScalarTower.of_algebraMap_eq (R := R) (S := grading R 0) (A := MvPolynomial (Fin 2) R) fun _ ↦ rfl
  have h : Algebra.adjoin (grading R 0) (Set.range vars) = ⊤ := by
    apply top_unique
    intro x _
    have hmem : x ∈ Algebra.adjoin R (Set.range vars) := by simp [vars]
    exact (Algebra.adjoin_le (S := (Algebra.adjoin (grading R 0) (Set.range vars)).restrictScalars R)
      (fun _ h ↦ Algebra.subset_adjoin h)) hmem
  have hh := Proj.iSup_basicOpen_eq_top' (grading R) vars (fun i ↦ ⟨1,coordMem R i⟩) h
  apply top_unique
  intro x _
  obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (hh.ge (Set.mem_univ x))
  fin_cases i
  · exact Or.inr hi
  · exact Or.inl hi
abbrev sections₁ := coordSectionsEquiv R (affineEquiv R)
theorem sections₁_t : sections₁ R (t₁ R) = Polynomial.X :=
  (coordSectionsEquiv_apply R _ _).trans (reciprocalLineEquiv_ratio R)
theorem sections₁_chart :
    Spec.map (CommRingCat.ofHom (sections₁ R).toRingHom) ≫ (coordAffine R 1).fromSpec =
      affineChart R := coordSectionsEquiv_fromSpec R _
def algSections₁ : letI := openScalars (structureMap R) (L₁ R)
    Γ(Proj (grading R), L₁ R) ≃ₐ[R] R[X] := by
  let := openScalars (structureMap R) (L₁ R)
  apply AlgEquiv.ofRingEquiv (f := sections₁ R)
  have h : (CommRingCat.ofHom (algebraMap R Γ(Proj (grading R), L₁ R))) ≫
      CommRingCat.ofHom (sections₁ R).toRingHom = CommRingCat.ofHom (algebraMap R R[X]) := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← fromSpec_over_base (structureMap R) (coordAffine R 1),
      ← Category.assoc, sections₁_chart, affineChart_structureMap]
  exact fun r ↦ congr($(h) r)
theorem range_chart : Set.range (affineChart R) = (L₁ R : Set _) := by
  rw [← sections₁_chart]
  have : IsIso (CommRingCat.ofHom (sections₁ R).toRingHom) :=
    (sections₁ R).toCommRingCatIso.isIso_hom
  rw [← (coordAffine R 1).range_fromSpec]
  change Set.range ((coordAffine R 1).fromSpec ∘ (Spec.map _)) = _
  exact Function.Surjective.range_comp (Spec.map _).surjective _
theorem preimage_other_chart :
    affineChart R ⁻¹ᵁ L₀ R = PrimeSpectrum.basicOpen (Polynomial.X : R[X]) := by
  rw [affineChart, Scheme.Hom.comp_preimage,
    Proj.awayι_preimage_basicOpen _ (coordMem R 1) zero_lt_one (coordMem R 0) zero_lt_one]
  change PrimeSpectrum.basicOpen ((affineEquiv R) (tRatio R)) = _
  rw [reciprocalLineEquiv_ratio]
theorem zero_not_other (x : Spec (.of R)) :
    (EtalePencil.zeroSection R ≫ affineChart R) x ∉ L₀ R := by
  change EtalePencil.zeroSection R x ∉ affineChart R ⁻¹ᵁ L₀ R
  rw [preimage_other_chart]
  change ¬ Polynomial.eval (0 : R) Polynomial.X ∉ x.asIdeal
  simp
variable {R} {Y : Scheme.{u}} (q : Y ⟶ Proj (grading R))
abbrev U := q ⁻¹ᵁ L₁ R
abbrev V := q ⁻¹ᵁ L₀ R
abbrev t := q.app (L₁ R) (t₁ R)
abbrev v := q.app (L₀ R) (t₀ R)
abbrev structMap := q ≫ structureMap R
theorem cover_pull : U q ⊔ V q = ⊤ := by rw [U,V,← q.preimage_sup,cover,q.preimage_top]
theorem overlap_t : U q ⊓ V q = Y.basicOpen (t q) := by
  rw [U,V,← q.preimage_inf, basicOpen_ratioSection (coordMem R 1) (coordMem R 0), Scheme.preimage_basicOpen]
theorem overlap_v : U q ⊓ V q = Y.basicOpen (v q) := by
  rw [inf_comm, U,V,← q.preimage_inf, basicOpen_ratioSection (coordMem R 0) (coordMem R 1), Scheme.preimage_basicOpen]
theorem restrict_t_v :
    Y.presheaf.map (homOfLE (inf_le_left : U q ⊓ V q ≤ U q)).op (t q) *
    Y.presheaf.map (homOfLE (inf_le_right : U q ⊓ V q ≤ V q)).op (v q) = 1 := by
  have h := reciprocal_ratioSections (coordMem R 1) (coordMem R 0)
  have h' := congrArg (q.app (L₁ R ⊓ L₀ R)) h
  rw [map_mul, map_one] at h'
  refine Eq.trans ?_ h'
  exact congrArg₂ (· * ·)
    (congr($(q.naturality (homOfLE (inf_le_left : L₁ R ⊓ L₀ R ≤ L₁ R)).op) (t₁ R))).symm
    (congr($(q.naturality (homOfLE (inf_le_right : L₁ R ⊓ L₀ R ≤ L₀ R)).op) (t₀ R))).symm
theorem aeval_eq_sectionPull :
    let := openScalars (structureMap R) (L₁ R)
    let := openScalars (structMap q) (U q)
    aeval (R := R) (t q) = (sectionPull (structureMap R) q (L₁ R)).comp (algSections₁ R).symm.toAlgHom := by
  let := openScalars (structureMap R) (L₁ R)
  let := openScalars (structMap q) (U q)
  apply Polynomial.algHom_ext
  rw [aeval_X]
  change q.app _ (t₁ R) = q.app _ ((algSections₁ R).symm Polynomial.X)
  exact congrArg _ ((algSections₁ R).symm_apply_eq.mpr (sections₁_t R).symm).symm
theorem spec_parameter [IsAffineHom q] :
    let := openScalars (structMap q) (U q)
    Spec.map (CommRingCat.ofHom (aeval (R := R) (t q)).toRingHom) ≫ affineChart R =
      ((coordAffine R 1).preimage q).fromSpec ≫ q := by
  let := openScalars (structureMap R) (L₁ R)
  let := openScalars (structMap q) (U q)
  change Spec.map (CommRingCat.ofHom (aeval (R := R) (t q)).toRingHom) ≫ affineChart R = _
  rw [← sections₁_chart, ← Category.assoc, ← Spec.map_comp]
  have he : CommRingCat.ofHom (sections₁ R).toRingHom ≫
      CommRingCat.ofHom (aeval (R := R) (t q)).toRingHom = q.app (L₁ R) := by
    apply CommRingCat.hom_ext
    ext a
    change aeval (t q) ((algSections₁ R) a) = q.app _ a
    rw [aeval_eq_sectionPull]
    simp [sectionPull]
  rw [he]
  simpa [Scheme.Hom.appLE] using IsAffineOpen.SpecMap_appLE_fromSpec q (coordAffine R 1) ((coordAffine R 1).preimage q) le_rfl
theorem finite_parameter [IsFinite q] :
    let := openScalars (structMap q) (U q)
    (aeval (R := R) (t q)).toRingHom.Finite := by
  let := openScalars (structureMap R) (L₁ R)
  let := openScalars (structMap q) (U q)
  change (aeval (R := R) (t q)).toRingHom.Finite
  rw [aeval_eq_sectionPull]
  exact (IsFinite.finite_app q _ (coordAffine R 1)).comp
    (RingHom.Finite.of_surjective _ (algSections₁ R).symm.surjective)
theorem noetherian_overlap [IsNoetherianRing R] [IsFinite q] :
    noetherianOverlap (structMap q) (U q) (V q) := by
  let := openScalars (structMap q) (U q)
  let := openScalars (structMap q) (V q)
  let := openScalars (structMap q) (U q ⊓ V q)
  let f := restrictOver (structMap q) (inf_le_left : U q ⊓ V q ≤ U q)
  let g := restrictOver (structMap q) (inf_le_right : U q ⊓ V q ≤ V q)
  let := (Y.presheaf.map (homOfLE (inf_le_left : U q ⊓ V q ≤ U q)).op).hom.toAlgebra
  let := (Y.presheaf.map (homOfLE (inf_le_right : U q ⊓ V q ≤ V q)).op).hom.toAlgebra
  have := ((coordAffine R 1).preimage q).isLocalization_of_eq_basicOpen (t q)
    (homOfLE inf_le_left) (overlap_t q)
  have := ((coordAffine R 0).preimage q).isLocalization_of_eq_basicOpen (v q)
    (homOfLE inf_le_right) (overlap_v q)
  have := finite_quotient_of_reciprocal_parameters f g (t q) (v q) (restrict_t_v q) (finite_parameter q)
    (IsLocalization.Away.surj _) (IsLocalization.Away.surj _)
  exact inferInstanceAs (IsNoetherian R (Γ(Y,U q ⊓ V q) ⧸ (f.toLinearMap.range ⊔ g.toLinearMap.range)))
end
end PencilCoordinates
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
