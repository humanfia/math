import Submission.Obl.dsol_m_singular_cell_attachment_excision.ExcisionAlgebra
import Submission.Seed.dglib.Topology.Homology.SmallChains.Union
import Submission.Seed.dglib.Topology.Homology.Relative.SingularExcision

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
noncomputable section
namespace Submission.Obl.dsol_m_singular_cell_attachment_excision

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.DiscreteChainTransport

attribute [-instance] CategoryTheory.Functor.hasBinaryBiproduct_of_preserves

local instance : (LightCondensed.discrete (ModuleCat.{0} ℤ)).Additive :=
  Submission.Lib.DiscreteChainTransport.discrete_additive

local instance : PreservesBinaryBiproducts discreteCochainFunctor :=
  preservesBinaryBiproducts_of_preservesBinaryProducts _

abbrev integralChains : TopCat ⥤ ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)

abbrev singularCochains : TopCat ⥤ CochainComplex LightCondAb ℤ :=
  LightCondensed.Solid.singularChainsLightCondAbComplexFunctor

/-- The square complex of the inclusions in a two-set cover. -/
def coverShortComplex {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C]
    (K : TopCat ⥤ C) (X : TopCat) (U V : Set X) : ShortComplex C :=
  ShortComplex.mk
    (biprod.lift
      (K.map (DifferentialGeometry.Homology.subspaceInclusion X
        (Set.inter_subset_left : U ∩ V ⊆ U)))
      (-K.map (DifferentialGeometry.Homology.subspaceInclusion X
        (Set.inter_subset_right : U ∩ V ⊆ V))))
    (biprod.desc (K.map (DifferentialGeometry.Topology.SingularPair.incl X U))
      (K.map (DifferentialGeometry.Topology.SingularPair.incl X V))) (by
        rw [biprod.lift_desc, Preadditive.neg_comp, ← K.map_comp, ← K.map_comp]
        exact add_neg_cancel _)

/-- The two definitions of small singular simplices in the seed agree. -/
lemma smallSingularSimplices_eq_small (X : TopCat) {ι : Type*} (U : ι → Set X) :
    DifferentialGeometry.Homology.smallSingularSimplices X U =
      DifferentialGeometry.Topology.SingularPair.small X U := by
  ext n σ
  exact (DifferentialGeometry.Topology.SingularPair.mem_small_iff U σ).symm

lemma quasiIso_twoSetSmallChainMap (X : TopCat) (U V : Set X)
    (h : interior U ∪ interior V = Set.univ) :
    QuasiIso (DifferentialGeometry.Homology.smallChainMap X
      (DifferentialGeometry.Homology.twoSetFamily X U V) (ModuleCat.of ℤ ℤ)) := by
  change QuasiIso (SSet.chainComplexMap
    (DifferentialGeometry.Homology.smallSingularSimplices X
      (DifferentialGeometry.Homology.twoSetFamily X U V)).ι (ModuleCat.of ℤ ℤ))
  rw [smallSingularSimplices_eq_small]
  apply DifferentialGeometry.Topology.SingularPair.quasiIso_smallChainMap
  have heq : DifferentialGeometry.Homology.twoSetFamily X U V =
      DifferentialGeometry.Topology.SingularPair.coverFam X U V := by
    funext b
    cases b <;> rfl
  rw [heq]
  exact DifferentialGeometry.Topology.SingularPair.iUnion_interior_coverFam_of_union h

/-- Map the exact small-chain cover sequence to all singular chains, after
exact discretization and the change from chain degrees to cochain degrees. -/
def coverComparison (X : TopCat) (U V : Set X) :
    (DifferentialGeometry.Homology.subspaceSmallShortComplex X U V (ModuleCat.of ℤ ℤ)).map
      discreteCochainFunctor ⟶ coverShortComplex singularCochains X U V where
  τ₁ := 𝟙 _
  τ₂ := (discreteCochainFunctor.mapBiprod
    (integralChains.obj (TopCat.of U)) (integralChains.obj (TopCat.of V))).hom
  τ₃ := discreteCochainFunctor.map
    (DifferentialGeometry.Homology.smallChainMap X
      (DifferentialGeometry.Homology.twoSetFamily X U V) (ModuleCat.of ℤ ℤ))
  comm₁₂ := by
    symm
    have ht := biprod.map_lift_mapBiprod discreteCochainFunctor
      (integralChains.obj (TopCat.of U)) (integralChains.obj (TopCat.of V))
      (integralChains.map (DifferentialGeometry.Homology.subspaceInclusion X
        (Set.inter_subset_left : U ∩ V ⊆ U)))
      (-integralChains.map (DifferentialGeometry.Homology.subspaceInclusion X
        (Set.inter_subset_right : U ∩ V ⊆ V)))
    rw [Functor.map_neg] at ht
    convert ht using 1 <;> rfl
  comm₂₃ := by
    symm
    have hc : (DifferentialGeometry.Homology.subspaceSmallShortComplex X U V
        (ModuleCat.of ℤ ℤ)).g ≫
        DifferentialGeometry.Homology.smallChainMap X
          (DifferentialGeometry.Homology.twoSetFamily X U V) (ModuleCat.of ℤ ℤ) =
        biprod.desc (integralChains.map (DifferentialGeometry.Topology.SingularPair.incl X U))
          (integralChains.map (DifferentialGeometry.Topology.SingularPair.incl X V)) := by
      apply biprod.hom_ext'
      · change biprod.inl ≫ biprod.desc _ _ ≫ _ = _
        simp only [biprod.inl_desc_assoc, biprod.inl_desc]
        change SSet.chainComplexMap _ _ ≫ SSet.chainComplexMap _ _ = SSet.chainComplexMap _ _
        rw [← ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).map_comp]
        exact congrArg (fun f => SSet.chainComplexMap f (ModuleCat.of ℤ ℤ))
          (DifferentialGeometry.Homology.firstSubspaceToSmall_ι X U V)
      · change biprod.inr ≫ biprod.desc _ _ ≫ _ = _
        simp only [biprod.inr_desc_assoc, biprod.inr_desc]
        change SSet.chainComplexMap _ _ ≫ SSet.chainComplexMap _ _ = SSet.chainComplexMap _ _
        rw [← ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).map_comp]
        exact congrArg (fun f => SSet.chainComplexMap f (ModuleCat.of ℤ ℤ))
          (DifferentialGeometry.Homology.secondSubspaceToSmall_ι X U V)
    calc
      _ = discreteCochainFunctor.map
          ((DifferentialGeometry.Homology.subspaceSmallShortComplex X U V
            (ModuleCat.of ℤ ℤ)).g ≫
            DifferentialGeometry.Homology.smallChainMap X
              (DifferentialGeometry.Homology.twoSetFamily X U V) (ModuleCat.of ℤ ℤ)) :=
        (discreteCochainFunctor.map_comp _ _).symm
      _ = _ := congrArg discreteCochainFunctor.map hc
      _ = _ := (biprod.mapBiprod_hom_desc discreteCochainFunctor
        (integralChains.obj (TopCat.of U)) (integralChains.obj (TopCat.of V))
        (integralChains.map (DifferentialGeometry.Topology.SingularPair.incl X U))
        (integralChains.map (DifferentialGeometry.Topology.SingularPair.incl X V))).symm

/-- Singular cochains satisfy the canonical-cone excision statement for an
interior cover; the nullhomotopy in the cone map is zero. -/
lemma quasiIso_cover_desc (X : TopCat) (U V : Set X)
    (h : interior U ∪ interior V = Set.univ) :
    QuasiIso (CochainComplex.mappingCone.descShortComplex
      (coverShortComplex singularCochains X U V)) := by
  let S := DifferentialGeometry.Homology.subspaceSmallShortComplex X U V (ModuleCat.of ℤ ℤ)
  have hs : S.ShortExact := DifferentialGeometry.Homology.subspaceSmallShortExact X U V _
  have hds := discreteCochain_shortExact S hs
  haveI := CochainComplex.mappingCone.quasiIso_descShortComplex hds
  haveI : QuasiIso (coverComparison X U V).τ₁ := by
    change QuasiIso (𝟙 _)
    infer_instance
  haveI : QuasiIso (coverComparison X U V).τ₂ := by
    change QuasiIso (discreteCochainFunctor.mapBiprod _ _).hom
    infer_instance
  haveI : QuasiIso (coverComparison X U V).τ₃ := by
    haveI := quasiIso_twoSetSmallChainMap X U V h
    exact discreteCochain_map_quasiIso _
  exact quasiIso_desc_of_map (coverComparison X U V)

end Submission.Obl.dsol_m_singular_cell_attachment_excision
