import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.EtaleChart
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.MarkedPencil
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.DivisorOpenChart
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.EtaleChart.Chart
open AlgebraicGeometry CategoryTheory Limits FrameSections HilbertChart
open scoped Polynomial
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {C : Over (Spec (.of R))} (H : Chart C.hom)
abbrev Ring := Γ(H.W,⊤)
def affineIso : Spec H.Ring ≅ H.W :=
  letI := H.finite
  letI := isAffine_of_isAffineHom H.q
  H.W.isoSpec.symm
def parameterHom : CommRingCat.of R[X] ⟶ H.Ring :=
  Spec.preimage (H.affineIso.hom ≫ H.q ≫ lineInclusion H.h)
abbrev scalars : Algebra R H.Ring := (H.parameterHom.hom.comp (algebraMap R R[X])).toAlgebra
attribute [local instance] scalars
def coordinate : H.Ring := H.parameterHom.hom Polynomial.X
theorem coord_hom : (Polynomial.aeval (R := R) H.coordinate).toRingHom = H.parameterHom.hom := by
  apply Polynomial.ringHom_ext
  · intro r
    exact Polynomial.aeval_C _ _
  · exact Polynomial.aeval_X _
theorem coord_map : Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := R) H.coordinate).toRingHom) =
    H.affineIso.hom ≫ H.q ≫ lineInclusion H.h := by
  rw [H.coord_hom]
  exact Spec.map_preimage _
def affineOpen : AffineOpen C H.Ring where
  j := H.affineIso.hom ≫ H.i
  openImmersion := letI := H.openImmersion; inferInstance
  over_base := by
    rw [Category.assoc,H.comm]
    change _ = Spec.map (CommRingCat.ofHom (H.parameterHom.hom.comp (algebraMap R R[X])))
    rw [show CommRingCat.ofHom (H.parameterHom.hom.comp (algebraMap R R[X])) =
      CommRingCat.ofHom (algebraMap R R[X]) ≫ H.parameterHom from rfl,Spec.map_comp]
    change _ = Spec.map H.parameterHom ≫ EtalePencil.polyBase R
    rw [show Spec.map H.parameterHom = _ from Spec.map_preimage _]
    simp only [Category.assoc]
theorem coord_etale : (Polynomial.aeval (R := R) H.coordinate).toRingHom.Etale := by
  have := H.etale
  have : IsOpenImmersion (lineInclusion H.h) := IsOpenImmersion.of_isLocalization H.h
  apply (HasRingHomProperty.Spec_iff (P := @Etale) (φ := CommRingCat.ofHom (Polynomial.aeval (R := R) H.coordinate).toRingHom)).mp
  rw [H.coord_map]
  infer_instance
theorem coord_unramified : (Polynomial.aeval (R := R) H.coordinate).toRingHom.FormallyUnramified :=
  H.coord_etale.formallyUnramified
theorem coord_flat : (Polynomial.aeval (R := R) H.coordinate).toRingHom.Flat := by
  have := H.etale
  have : IsOpenImmersion (lineInclusion H.h) := IsOpenImmersion.of_isLocalization H.h
  apply (HasRingHomProperty.Spec_iff (P := @Flat) (φ := CommRingCat.ofHom (Polynomial.aeval (R := R) H.coordinate).toRingHom)).mp
  rw [H.coord_map]
  infer_instance
theorem finiteType [LocallyOfFiniteType C.hom] : Algebra.FiniteType R H.Ring := by
  have := H.affineOpen.openImmersion
  have h : LocallyOfFiniteType (affineTest R H.Ring).hom :=
    H.affineOpen.over_base ▸ (inferInstance : LocallyOfFiniteType (H.affineOpen.j ≫ C.hom))
  exact RingHom.finiteType_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp h)
theorem range_affineOpen : Set.range H.affineOpen.j = Set.range H.i := by
  change Set.range (H.i ∘ H.affineIso.hom) = _
  rw [Set.range_comp,H.affineIso.hom.surjective.range_eq,Set.image_univ]
open Submission.Lib.ModularCuspChart in
theorem exists_at_five (C : Over base) [SmoothOfRelativeDimension 1 C.hom] [IsProper C.hom]
    [GeometricallyIntegral C.hom] (c : Section C) :
    letI := Submission.Lib.PrimeChartNormalization.baseRing_isDiscreteValuationRing
    ∃ (P : PencilCover C.hom) (H : Chart C.hom),
      H.affineOpen.AvoidsMark c ∧ Set.range H.affineOpen.j ⊆ (P.l.U : Set C.left) := by
  let := Submission.Lib.PrimeChartNormalization.baseRing_isDiscreteValuationRing
  obtain ⟨q,_,_,hq,hU⟩ := FlatPencil.at_five C c
  obtain ⟨P,he⟩ := exists_cover_with_left q hq
  obtain ⟨H,hH⟩ := within_pencil C.hom c.left c.w q hq hU
  have hr := H.range_affineOpen
  refine ⟨P,H,fun x => (hU _).mp (hH (hr ▸ Set.mem_range_self x)),?_⟩
  rw [hr,he]
  exact hH
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.EtaleChart.Chart
