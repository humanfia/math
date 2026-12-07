import Mathlib
import ChallengeDeps
import Submission.Lib.CellAttachment
import Submission.Lib.DiscreteChainTransport

set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace Submission.Obl.dsol_m_singular_cell_attachment_excision

open CategoryTheory CategoryTheory.Limits

/-- Quasi-isomorphisms on the two terms give a quasi-isomorphism of cones. -/
lemma quasiIso_mappingCone_map {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
    {A B A' B' : CochainComplex C ℤ} (f : A ⟶ B) (f' : A' ⟶ B')
    (a : A ⟶ A') (b : B ⟶ B') (w : f ≫ b = a ≫ f')
    [QuasiIso a] [QuasiIso b] : QuasiIso (CochainComplex.mappingCone.map f f' a b w) := by
  apply (DerivedCategory.isIso_Q_map_iff_quasiIso C _).mp
  exact CategoryTheory.Pretriangulated.isIso₃_of_isIso₁₂
    (DerivedCategory.Q.mapTriangle.map (CochainComplex.mappingCone.triangleMap f f' a b w))
    (DerivedCategory.mappingCone_triangle_distinguished f)
    (DerivedCategory.mappingCone_triangle_distinguished f')
    (by change IsIso (DerivedCategory.Q.map a); infer_instance)
    (by change IsIso (DerivedCategory.Q.map b); infer_instance)

/-- A componentwise quasi-isomorphism of short complexes preserves the canonical
cone-to-third-term quasi-isomorphism. -/
lemma quasiIso_desc_of_map {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
    {S T : ShortComplex (CochainComplex C ℤ)} (φ : S ⟶ T)
    [QuasiIso φ.τ₁] [QuasiIso φ.τ₂] [QuasiIso φ.τ₃]
    [QuasiIso (CochainComplex.mappingCone.descShortComplex S)] :
    QuasiIso (CochainComplex.mappingCone.descShortComplex T) := by
  haveI := quasiIso_mappingCone_map S.f T.f φ.τ₁ φ.τ₂ φ.comm₁₂.symm
  haveI : QuasiIso (CochainComplex.mappingCone.map S.f T.f φ.τ₁ φ.τ₂ φ.comm₁₂.symm ≫
      CochainComplex.mappingCone.descShortComplex T) := by
    rw [CochainComplex.mappingCone.map_descShortComplex]
    infer_instance
  exact quasiIso_of_comp_left
    (CochainComplex.mappingCone.map S.f T.f φ.τ₁ φ.τ₂ φ.comm₁₂.symm) _

/-- Finite direct sums preserve quasi-isomorphisms. -/
lemma quasiIso_biprod_map {C : Type*} [Category C] [Abelian C]
    {ι : Type*} {c : ComplexShape ι}
    {A B A' B' : HomologicalComplex C c} (a : A ⟶ A') (b : B ⟶ B')
    [QuasiIso a] [QuasiIso b] : QuasiIso (biprod.map a b) := by
  constructor
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let H := HomologicalComplex.homologyFunctor C c i
  letI : H.Additive := inferInstanceAs (HomologicalComplex.homologyFunctor C c i).Additive
  letI : PreservesBinaryBiproducts H :=
    preservesBinaryBiproducts_of_preservesBinaryProducts H
  have w : H.map (biprod.map a b) ≫ (H.mapBiprod A' B').hom =
      (H.mapBiprod A B).hom ≫ biprod.map (H.map a) (H.map b) := by
    apply biprod.hom_ext <;>
      simp only [Functor.mapBiprod_hom, Category.assoc, biprod.lift_fst, biprod.lift_snd,
        biprod.map_fst, biprod.map_snd, biprod.lift_fst_assoc, biprod.lift_snd_assoc,
        ← H.map_comp]
  haveI : IsIso (H.map a) := by
    change IsIso (HomologicalComplex.homologyMap a i)
    infer_instance
  haveI : IsIso (H.map b) := by
    change IsIso (HomologicalComplex.homologyMap b i)
    infer_instance
  haveI : IsIso (biprod.map (H.map a) (H.map b)) := by
    change IsIso (biprod.mapIso (asIso (H.map a)) (asIso (H.map b))).hom
    infer_instance
  have : IsIso (H.map (biprod.map a b) ≫ (H.mapBiprod A' B').hom) := by
    rw [w]
    infer_instance
  change IsIso (H.map (biprod.map a b))
  exact IsIso.of_isIso_comp_right _ (H.mapBiprod A' B').hom

end Submission.Obl.dsol_m_singular_cell_attachment_excision
