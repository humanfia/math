import Submission.Lib.CellAttachment
import Submission.Obl.dsol_m_acyclic_models_chain_comparison.ModelLift
import Submission.Obl.dsol_m_acyclic_models_chain_comparison.ComplexRepresentation
import Submission.Obl.dsol_m_acyclic_models_chain_comparison.CoefficientChains
import Submission.Obl.dsol_m_acyclic_models_chain_comparison.Point

/-! Assemble the strict natural acyclic-model comparison. -/

noncomputable section
open CategoryTheory Limits
open scoped Simplicial

namespace Submission.Obl.dsol_m_acyclic_models_chain_comparison

local instance : HasCoproducts.{0} LightCondAb := by
  intro I
  exact CategoryTheory.Sheaf.instHasColimitsOfShape
    (J := coherentTopology LightProfinite.{0}) (D := ModuleCat.{0} ℤ) (K := Discrete I)

def projectionToPoint (K : TopCat ⥤ CochainComplex LightCondAb ℤ) :
    K ⟶ (Functor.const TopCat).obj (K.obj point) where
  app X := K.map (projection X)
  naturality X Y f := by
    change K.map f ≫ K.map (projection Y) = K.map (projection X) ≫ 𝟙 _
    rw [Category.comp_id, ← K.map_comp, comp_projection]

theorem projectionToPoint_app_point (K : TopCat ⥤ CochainComplex LightCondAb ℤ) :
    (projectionToPoint K).app point = 𝟙 _ := by
  change K.map (projection point) = 𝟙 _
  rw [show projection point = 𝟙 point from by ext, K.map_id]

set_option backward.isDefEq.respectTransparency false in
theorem acyclic_models_chain_comparison
    (K : TopCat ⥤ CochainComplex LightCondAb ℤ)
    (hCube : Submission.Lib.CellAttachment.CubeInvariant K)
    (e : DerivedCategory.Q.obj (K.obj point) ≅
      (DerivedCategory.singleFunctor LightCondAb 0).obj
        (LightCondensed.Solid.freeLightCondAbOfTop point)) :
    ∃ b : LightCondensed.Solid.singularChainsLightCondAbComplexFunctor ⟶ K,
      QuasiIso (b.app point) := by
  have : Projective integerCondensed :=
    LightCondensed.Solid.ProjectiveGeneratorProof.tensorUnit_projective
  let e' : DerivedCategory.Q.obj (K.obj point) ≅
      (DerivedCategory.singleFunctor LightCondAb 0).obj integerCondensed :=
    e ≪≫ (DerivedCategory.singleFunctor LightCondAb 0).mapIso freePointIsoInteger
  obtain ⟨p, hp⟩ := exists_quasiIso_from_projective_single integerCondensed (K.obj point) 0 e'
  let f : LightCondensed.Solid.singularChainsLightCondAbComplexFunctor ⟶
      (Functor.const TopCat).obj (K.obj point) :=
    singularComplexAugmentation ≫ (Functor.const TopCat).map p
  let q := projectionToPoint K
  have hq : ∀ n : ℕ, QuasiIso (q.app (SimplexCategory.toTop.obj ⦋n⦌)) := by
    intro n
    have hmodel : ∀ k : ℕ, IsIso ((K ⋙ DerivedCategory.Q).map (projection (cube k))) := by
      intro k
      have : QuasiIso (K.map (projection (cube k))) := hCube k
      change IsIso (DerivedCategory.Q.map (K.map (projection (cube k))))
      infer_instance
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso LightCondAb _).mp
      (isIso_map_simplex_projection (K ⋙ DerivedCategory.Q) hmodel n)
  obtain ⟨g, hg⟩ := natural_singular_lift_model_quasiIso integerCondensed q hq
    (singularDiscreteCoefficientIso.inv ≫ f)
  let b := singularDiscreteCoefficientIso.hom ≫ g
  refine ⟨b, (DerivedCategory.isIso_Q_map_iff_quasiIso LightCondAb _).mp ?_⟩
  have h := DerivedCategory.Q_map_eq_of_homotopy LightCondAb (Classical.choice (hg point))
  have hqpt : q.app point = 𝟙 _ := projectionToPoint_app_point K
  have heq : DerivedCategory.Q.map (b.app point) = DerivedCategory.Q.map (f.app point) := by
    change DerivedCategory.Q.map (singularDiscreteCoefficientIso.hom.app point ≫ g.app point) = _
    calc
      _ = DerivedCategory.Q.map (singularDiscreteCoefficientIso.hom.app point) ≫
          DerivedCategory.Q.map (g.app point ≫ q.app point) := by
        rw [hqpt, Category.comp_id, Functor.map_comp]
      _ = DerivedCategory.Q.map (singularDiscreteCoefficientIso.hom.app point) ≫
          DerivedCategory.Q.map (singularDiscreteCoefficientIso.inv.app point ≫ f.app point) :=
        congrArg (fun z ↦ DerivedCategory.Q.map (singularDiscreteCoefficientIso.hom.app point) ≫ z) h
      _ = DerivedCategory.Q.map (f.app point) := by
        rw [← Functor.map_comp, ← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]
  rw [heq]
  have := singularComplexAugmentation_quasiIso point
  change IsIso (DerivedCategory.Q.map (singularComplexAugmentation.app point ≫ p))
  rw [Functor.map_comp]
  infer_instance

end Submission.Obl.dsol_m_acyclic_models_chain_comparison
