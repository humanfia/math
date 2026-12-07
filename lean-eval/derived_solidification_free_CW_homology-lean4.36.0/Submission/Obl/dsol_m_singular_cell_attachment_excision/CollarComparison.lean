import Submission.Obl.dsol_m_singular_cell_attachment_excision.CoverExcision

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
noncomputable section

namespace Submission.Obl.dsol_m_singular_cell_attachment_excision

open CategoryTheory CategoryTheory.Limits Submission.Lib.CellAttachment
open scoped ContinuousMap

/-- A strict comparison from an interior cover to the attaching square. Each
of its four maps is supplied with a homotopy inverse. -/
structure ExcisionData (s : Square) where
  U : Set s.space
  V : Set s.space
  cover : interior U ∪ interior V = Set.univ
  boundaryEquiv : (U ∩ V : Set s.space) ≃ₕ boundary s.dim
  baseEquiv : U ≃ₕ s.base
  diskEquiv : V ≃ₕ disk s.dim
  spaceEquiv : s.space ≃ₕ s.space
  attaching_comm :
    DifferentialGeometry.Homology.subspaceInclusion s.space
      (Set.inter_subset_left : U ∩ V ⊆ U) ≫ TopCat.ofHom baseEquiv.toFun =
    TopCat.ofHom boundaryEquiv.toFun ≫ s.attaching
  boundary_comm :
    DifferentialGeometry.Homology.subspaceInclusion s.space
      (Set.inter_subset_right : U ∩ V ⊆ V) ≫ TopCat.ofHom diskEquiv.toFun =
    TopCat.ofHom boundaryEquiv.toFun ≫ boundaryInclusion s.dim
  inclusion_comm :
    DifferentialGeometry.Topology.SingularPair.incl s.space U ≫ TopCat.ofHom spaceEquiv.toFun =
    TopCat.ofHom baseEquiv.toFun ≫ s.inclusion
  characteristic_comm :
    DifferentialGeometry.Topology.SingularPair.incl s.space V ≫ TopCat.ofHom spaceEquiv.toFun =
    TopCat.ofHom diskEquiv.toFun ≫ s.characteristic

lemma quasiIso_singular_map_of_homotopyEquiv {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₕ Y) :
    QuasiIso (singularCochains.map (TopCat.ofHom e.toFun)) := by
  haveI : QuasiIso (integralChains.map (TopCat.ofHom e.toFun)) :=
    (DifferentialGeometry.Topology.SingularPair.chainHomotopyEquiv (ModuleCat.of ℤ ℤ) e).quasiIso_hom
  exact Submission.Lib.DiscreteChainTransport.discreteCochain_map_quasiIso _

/-- The strict collar square induces a morphism of the actual short complexes. -/
def ExcisionData.comparison {s : Square} (d : ExcisionData s)
    (K : TopCat ⥤ CochainComplex LightCondAb ℤ) :
    coverShortComplex K s.space d.U d.V ⟶ shortComplex K s where
  τ₁ := K.map (TopCat.ofHom d.boundaryEquiv.toFun)
  τ₂ := biprod.map (K.map (TopCat.ofHom d.baseEquiv.toFun))
    (K.map (TopCat.ofHom d.diskEquiv.toFun))
  τ₃ := K.map (TopCat.ofHom d.spaceEquiv.toFun)
  comm₁₂ := by
    dsimp only [coverShortComplex, shortComplex]
    apply biprod.hom_ext
    · conv_lhs => rw [Category.assoc, biprod.lift_fst]
      conv_rhs => rw [Category.assoc, biprod.map_fst, ← Category.assoc, biprod.lift_fst]
      rw [← K.map_comp, ← K.map_comp, d.attaching_comm]
    · conv_lhs => rw [Category.assoc, biprod.lift_snd, Preadditive.comp_neg]
      conv_rhs => rw [Category.assoc, biprod.map_snd, ← Category.assoc,
        biprod.lift_snd, Preadditive.neg_comp]
      rw [← K.map_comp, ← K.map_comp, d.boundary_comm]
  comm₂₃ := by
    dsimp only [coverShortComplex, shortComplex]
    apply biprod.hom_ext'
    · rw [biprod.inl_map_assoc, biprod.inl_desc, biprod.inl_desc_assoc,
        ← K.map_comp, ← K.map_comp, d.inclusion_comm]
    · rw [biprod.inr_map_assoc, biprod.inr_desc, biprod.inr_desc_assoc,
        ← K.map_comp, ← K.map_comp, d.characteristic_comm]

lemma quasiIso_attachment_of_excisionData {s : Square} (d : ExcisionData s) :
    QuasiIso (CochainComplex.mappingCone.descShortComplex (shortComplex singularCochains s)) := by
  haveI := quasiIso_cover_desc s.space d.U d.V d.cover
  haveI : QuasiIso (d.comparison singularCochains).τ₁ :=
    quasiIso_singular_map_of_homotopyEquiv d.boundaryEquiv
  haveI : QuasiIso (d.comparison singularCochains).τ₂ := by
    haveI := quasiIso_singular_map_of_homotopyEquiv d.baseEquiv
    haveI := quasiIso_singular_map_of_homotopyEquiv d.diskEquiv
    exact quasiIso_biprod_map _ _
  haveI : QuasiIso (d.comparison singularCochains).τ₃ :=
    quasiIso_singular_map_of_homotopyEquiv d.spaceEquiv
  exact quasiIso_desc_of_map (d.comparison singularCochains)

lemma excisive_of_excisionData (h : ∀ s : Square, Nonempty (ExcisionData s)) :
    Excisive singularCochains := by
  intro s
  exact quasiIso_attachment_of_excisionData (h s).some

end Submission.Obl.dsol_m_singular_cell_attachment_excision
