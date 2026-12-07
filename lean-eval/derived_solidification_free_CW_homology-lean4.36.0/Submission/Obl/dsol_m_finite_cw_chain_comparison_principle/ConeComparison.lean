import Submission.Lib.CellAttachment

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.dsol_m_finite_cw_chain_comparison_principle

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.CellAttachment

variable {C : Type*} [Category* C] [Abelian C]

/-- A natural chain comparison gives a morphism of the actual attachment short complexes. -/
def attachmentComparison {F G : TopCat ⥤ CochainComplex C ℤ}
    (b : F ⟶ G) (s : Square) : shortComplex F s ⟶ shortComplex G s where
  τ₁ := b.app (boundary s.dim)
  τ₂ := biprod.map (b.app s.base) (b.app (disk s.dim))
  τ₃ := b.app s.space
  comm₁₂ := by
    apply biprod.hom_ext <;> simp [shortComplex, b.naturality]
  comm₂₃ := by
    apply biprod.hom_ext' <;> simp [shortComplex, b.naturality]

/-- The strictly natural cone map of a square of quasi-isomorphisms is a quasi-isomorphism. -/
lemma quasiIso_coneMap [HasDerivedCategory C] {A B A' B' : CochainComplex C ℤ}
    (f : A ⟶ B) (g : A' ⟶ B') (a : A ⟶ A') (b : B ⟶ B')
    (h : f ≫ b = a ≫ g) [QuasiIso a] [QuasiIso b] :
    QuasiIso (CochainComplex.mappingCone.map f g a b h) := by
  apply (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp
  exact isIso₃_of_isIso₁₂
    (DerivedCategory.Q.mapTriangle.map (CochainComplex.mappingCone.triangleMap f g a b h))
    (DerivedCategory.mappingCone_triangle_distinguished f)
    (DerivedCategory.mappingCone_triangle_distinguished g)
    (by change IsIso (DerivedCategory.Q.map a); infer_instance)
    (by change IsIso (DerivedCategory.Q.map b); infer_instance)

/-- Binary sums preserve quasi-isomorphisms. -/
lemma quasiIso_biprodMap {A B A' B' : CochainComplex C ℤ}
    (a : A ⟶ A') (b : B ⟶ B') [QuasiIso a] [QuasiIso b] :
    QuasiIso (biprod.map a b) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let H := HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n
  letI : H.Additive := by dsimp [H]; infer_instance
  letI : PreservesBinaryBiproducts H := preservesBinaryBiproducts_of_preservesBinaryProducts H
  have ha : IsIso (H.map a) := by
    change IsIso (HomologicalComplex.homologyMap a n)
    infer_instance
  have hb : IsIso (H.map b) := by
    change IsIso (HomologicalComplex.homologyMap b n)
    infer_instance
  have hm : IsIso (biprod.map (H.map a) (H.map b)) :=
    (biprod.mapIso (asIso (H.map a)) (asIso (H.map b))).isIso_hom
  change IsIso (H.map (biprod.map a b))
  have h : H.map (biprod.map a b) = (H.mapBiprod A B).hom ≫
      biprod.map (H.map a) (H.map b) ≫ (H.mapBiprod A' B').inv := by
    apply (cancel_mono (H.mapBiprod A' B').hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply biprod.hom_ext <;> simp [Functor.mapBiprod_hom, ← Functor.map_comp]
  rw [h]
  infer_instance

/-- Excision and three already known comparisons give the comparison on the attached space. -/
lemma quasiIso_attachment {F G : TopCat ⥤ CochainComplex LightCondAb ℤ}
    (b : F ⟶ G) (hF : Excisive F) (hG : Excisive G) (s : Square)
    (hboundary : QuasiIso (b.app (boundary s.dim)))
    (hbase : QuasiIso (b.app s.base)) (hdisk : QuasiIso (b.app (disk s.dim))) :
    QuasiIso (b.app s.space) := by
  let t := attachmentComparison b s
  have : QuasiIso t.τ₁ := hboundary
  have : QuasiIso t.τ₂ := quasiIso_biprodMap _ _
  have := quasiIso_coneMap _ _ t.τ₁ t.τ₂ t.comm₁₂.symm
  have := hF s
  have := hG s
  have h : QuasiIso (CochainComplex.mappingCone.descShortComplex (shortComplex F s) ≫
      b.app s.space) := by
    change QuasiIso (CochainComplex.mappingCone.descShortComplex (shortComplex F s) ≫ t.τ₃)
    rw [← CochainComplex.mappingCone.descShortComplex_naturality t]
    infer_instance
  exact quasiIso_of_comp_left
    (CochainComplex.mappingCone.descShortComplex (shortComplex F s)) (b.app s.space)

end Submission.Obl.dsol_m_finite_cw_chain_comparison_principle
