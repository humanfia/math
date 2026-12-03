module

public import Submission.Obl.hs304_odd_em_integral_doldkan_homology_model.Model
public import Submission.Obl.hs304_odd_em_integral_doldkan_homology_model.CocycleMap

@[expose] public section

open CategoryTheory Limits AlgebraicTopology Opposite
open AlgebraicTopology.DoldKan
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_odd_em_integral_doldkan_homology_model

noncomputable section

local instance (A : AddCommGrpCat.{0}) (n : ℕ) :
    IsIso ((inclusionOfMooreComplexMap
      (Abelian.DoldKan.Γ.obj (singleComplex A n))).f n) :=
  model_degree_moore_inclusion_isIso A n

theorem model_projection_eq_inv (n : ℕ) :
    (PInftyToNormalizedMooreComplex
      (Abelian.DoldKan.Γ.obj (singleComplex (AddCommGrpCat.of ℤ) n))).f n =
      inv ((inclusionOfMooreComplexMap
        (Abelian.DoldKan.Γ.obj (singleComplex (AddCommGrpCat.of ℤ) n))).f n) := by
  apply (cancel_epi ((inclusionOfMooreComplexMap
    (Abelian.DoldKan.Γ.obj (singleComplex (AddCommGrpCat.of ℤ) n))).f n)).1
  rw [IsIso.hom_inv_id]
  exact HomologicalComplex.congr_hom
    (splitMonoInclusionOfMooreComplexMap
      (Abelian.DoldKan.Γ.obj (singleComplex (AddCommGrpCat.of ℤ) n))).id n

/-- The alternating boundary into the distinguished model degree vanishes. -/
theorem model_boundary_to_degree_zero (A : AddCommGrpCat.{0}) (n : ℕ) :
    ((alternatingFaceMapComplex AddCommGrpCat).obj
      (Abelian.DoldKan.Γ.obj (singleComplex A n))).d (n + 1) n = 0 := by
  let B := Abelian.DoldKan.Γ.obj (singleComplex A n)
  change (AlternatingFaceMapComplex.obj B).d (n + 1) n = 0
  have hn : (PInfty (X := B)).f n = 𝟙 _ := by
    apply (cancel_epi ((inclusionOfMooreComplexMap B).f n)).1
    dsimp only [AlternatingFaceMapComplex.obj_X]
    erw [Category.comp_id]
    exact HomologicalComplex.congr_hom (inclusionOfMooreComplexMap_comp_PInfty B) n
  have hN : (PInftyToNormalizedMooreComplex B).f (n + 1) = 0 :=
    (moore_obj_isZero A n (n + 1) (by omega)).eq_zero_of_tgt _
  have hP : (PInfty (X := B)).f (n + 1) = 0 := by
    have h := HomologicalComplex.congr_hom
      (PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap B) (n + 1)
    simpa only [HomologicalComplex.comp_f, hN, zero_comp] using h.symm
  have h := (PInfty (X := B)).comm (n + 1) n
  simpa only [hP, hn, zero_comp, Category.comp_id] using h.symm

/-- Every model simplex satisfies the cocycle relation in its critical faces. -/
theorem model_coordinate_boundary (n : ℕ)
    (x : (Abelian.DoldKan.Γ.obj (singleComplex (AddCommGrpCat.of ℤ) n)) _⦋n + 1⦌) :
    (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
      (modelDegreeIso (AddCommGrpCat.of ℤ) n).hom
        ((Abelian.DoldKan.Γ.obj (singleComplex (AddCommGrpCat.of ℤ) n)).δ i x)) = 0 := by
  have h := ConcreteCategory.congr_hom
    (model_boundary_to_degree_zero (AddCommGrpCat.of ℤ) n) x
  have hz : (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
      (Abelian.DoldKan.Γ.obj (singleComplex (AddCommGrpCat.of ℤ) n)).δ i x) = 0 := by
    simp only [alternatingFaceMapComplex_obj_d] at h
    change (AddCommGrpCat.homAddEquiv (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
      (Abelian.DoldKan.Γ.obj (singleComplex (AddCommGrpCat.of ℤ) n)).δ i)) x = 0 at h
    simpa only [map_sum, map_zsmul, AddMonoidHom.finsetSum_apply, AddMonoidHom.zsmul_apply,
      AddCommGrpCat.homAddEquiv_apply] using h
  simpa only [map_sum, map_zsmul, map_zero] using
    congrArg (fun z => (modelDegreeIso (AddCommGrpCat.of ℤ) n).hom z) hz

/-- The degree-n coordinate of the simplicial adjoint is the normalized cocycle. -/
theorem simplicialAbelianCocycleMap_coordinate {X : SSet.{0}} (n : ℕ)
    (c : X.chainComplex (ModuleCat.of ℤ ℤ) ⟶
      (HomologicalComplex.single (ModuleCat ℤ) (.down ℕ) n).obj (ModuleCat.of ℤ ℤ)) :
    (simplicialAbelianCocycleMap n c).app (op ⦋n⦌) ≫
      (modelDegreeIso (AddCommGrpCat.of ℤ) n).hom =
      (PInfty (X := freeAbelianSimplicial X)).f n ≫ (abelianCocycle n c).f n ≫
        (HomologicalComplex.singleObjXSelf (.down ℕ) n (AddCommGrpCat.of ℤ)).hom := by
  have h := PInftyToNormalizedMooreComplex_naturality (simplicialAbelianCocycleMap n c)
  have hc :
      PInftyToNormalizedMooreComplex (freeAbelianSimplicial X) ≫ normalizedCocycle n c =
      (alternatingFaceMapComplex AddCommGrpCat).map (simplicialAbelianCocycleMap n c) ≫
        PInftyToNormalizedMooreComplex
          (Abelian.DoldKan.Γ.obj (singleComplex (AddCommGrpCat.of ℤ) n)) ≫
        (Abelian.DoldKan.equivalence (A := AddCommGrpCat)).counitIso.hom.app
          (singleComplex (AddCommGrpCat.of ℤ) n) := by
    rw [← simplicialAbelianCocycleMap_normalized n c]
    simpa only [Category.assoc, mooreComplexIso, Iso.app_hom,
      normalizedMooreComplex, alternatingFaceMapComplex] using congrArg
      (fun f => f ≫ (mooreComplexIso (AddCommGrpCat.of ℤ) n).hom) h.symm
  have hc' :
      PInfty (X := freeAbelianSimplicial X) ≫ abelianCocycle n c =
      (alternatingFaceMapComplex AddCommGrpCat).map (simplicialAbelianCocycleMap n c) ≫
        PInftyToNormalizedMooreComplex
          (Abelian.DoldKan.Γ.obj (singleComplex (AddCommGrpCat.of ℤ) n)) ≫
        (Abelian.DoldKan.equivalence (A := AddCommGrpCat)).counitIso.hom.app
          (singleComplex (AddCommGrpCat.of ℤ) n) := by
    simpa only [normalizedCocycle, ← Category.assoc,
      PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap] using hc
  have he := HomologicalComplex.congr_hom hc' n
  simp only [HomologicalComplex.comp_f, alternatingFaceMapComplex_map_f,
    model_projection_eq_inv] at he
  have he' := congrArg
    (fun f => f ≫ (HomologicalComplex.singleObjXSelf (.down ℕ) n (AddCommGrpCat.of ℤ)).hom) he
  simpa only [modelDegreeIso, Iso.trans_hom, Iso.symm_hom, asIso_inv,
    mooreComplexIso, Functor.mapIso_hom, HomologicalComplex.eval_map, Iso.app_hom,
    Category.assoc] using he'.symm

/-- Forgetting scalars preserves the coordinate of the original cocycle. -/
theorem abelianCocycle_coordinate {X : SSet.{0}} (n : ℕ)
    (c : X.chainComplex (ModuleCat.of ℤ ℤ) ⟶
      (HomologicalComplex.single (ModuleCat ℤ) (.down ℕ) n).obj (ModuleCat.of ℤ ℤ)) :
    (abelianCocycle n c).f n ≫
      (HomologicalComplex.singleObjXSelf (.down ℕ) n (AddCommGrpCat.of ℤ)).hom =
    (forget₂ (ModuleCat ℤ) AddCommGrpCat).map (c.f n ≫
      (HomologicalComplex.singleObjXSelf (.down ℕ) n (ModuleCat.of ℤ ℤ)).hom) := by
  simp [abelianCocycle, alternatingFaceMapComplexCompMapHomologicalComplexIso,
    Category.assoc]
  rfl

def normalizedFunctionalHom {X : SSet.{0}} (n : ℕ)
    (c : X.chainComplex (ModuleCat.of ℤ ℤ) ⟶
      (HomologicalComplex.single (ModuleCat ℤ) (.down ℕ) n).obj (ModuleCat.of ℤ ℤ)) :
    (freeAbelianSimplicial X) _⦋n⦌ ⟶ AddCommGrpCat.of ℤ :=
  (PInfty (X := freeAbelianSimplicial X)).f n ≫ (abelianCocycle n c).f n ≫
    (HomologicalComplex.singleObjXSelf (.down ℕ) n (AddCommGrpCat.of ℤ)).hom

/-- The free abelian and free integral boundary operators have the same values. -/
theorem freeAbelian_boundary_apply (X : SSet.{0}) (n : ℕ)
    (a : (X.chainComplex (ModuleCat.of ℤ ℤ)).X (n + 1)) :
    (((alternatingFaceMapComplex AddCommGrpCat).obj (freeAbelianSimplicial X)).d
      (n + 1) n) a = ((X.chainComplex (ModuleCat.of ℤ ℤ)).d (n + 1) n) a := by
  have hd : (forget₂ (ModuleCat ℤ) AddCommGrpCat).map
      ((X.chainComplex (ModuleCat.of ℤ ℤ)).d (n + 1) n) =
      ((alternatingFaceMapComplex AddCommGrpCat).obj (freeAbelianSimplicial X)).d
        (n + 1) n := by
    change (forget₂ (ModuleCat ℤ) AddCommGrpCat).map
      (((alternatingFaceMapComplex (ModuleCat ℤ)).obj (freeIntegralSimplicial X)).d (n + 1) n) = _
    have he := (((alternatingFaceMapComplexCompMapHomologicalComplexIso
      (forget₂ (ModuleCat ℤ) AddCommGrpCat)).app (freeIntegralSimplicial X)).hom).comm (n + 1) n
    simpa [alternatingFaceMapComplexCompMapHomologicalComplexIso] using he.symm
  rw [← hd]
  rfl

/-- The normalized integral cochain represented by the simplicial comparison map. -/
def normalizedFunctional {X : SSet.{0}} (n : ℕ)
    (c : X.chainComplex (ModuleCat.of ℤ ℤ) ⟶
      (HomologicalComplex.single (ModuleCat ℤ) (.down ℕ) n).obj (ModuleCat.of ℤ ℤ)) :
    (X.chainComplex (ModuleCat.of ℤ ℤ)).X n →ₗ[ℤ] ℤ :=
  ((forget₂ (ModuleCat ℤ) AddCommGrpCat).preimage
    (X := (X.chainComplex (ModuleCat.of ℤ ℤ)).X n) (Y := ModuleCat.of ℤ ℤ)
    (normalizedFunctionalHom n c)).hom

theorem normalizedFunctional_apply {X : SSet.{0}} (n : ℕ)
    (c : X.chainComplex (ModuleCat.of ℤ ℤ) ⟶
      (HomologicalComplex.single (ModuleCat ℤ) (.down ℕ) n).obj (ModuleCat.of ℤ ℤ))
    (a : (X.chainComplex (ModuleCat.of ℤ ℤ)).X n) :
    normalizedFunctional n c a = (normalizedFunctionalHom n c) a := by
  exact ConcreteCategory.congr_hom
    ((forget₂ (ModuleCat ℤ) AddCommGrpCat).map_preimage
      (X := (X.chainComplex (ModuleCat.of ℤ ℤ)).X n) (Y := ModuleCat.of ℤ ℤ)
      (normalizedFunctionalHom n c)) a

/-- The normalized functional annihilates every boundary. -/
theorem normalizedFunctional_boundary {X : SSet.{0}} (n : ℕ)
    (c : X.chainComplex (ModuleCat.of ℤ ℤ) ⟶
      (HomologicalComplex.single (ModuleCat ℤ) (.down ℕ) n).obj (ModuleCat.of ℤ ℤ))
    (b : (X.chainComplex (ModuleCat.of ℤ ℤ)).X (n + 1)) :
    normalizedFunctional n c (((X.chainComplex (ModuleCat.of ℤ ℤ)).d (n + 1) n) b) = 0 := by
  let f := PInfty (X := freeAbelianSimplicial X) ≫ abelianCocycle n c
  have h : ((alternatingFaceMapComplex AddCommGrpCat).obj (freeAbelianSimplicial X)).d
      (n + 1) n ≫ f.f n = 0 := by
    change (AlternatingFaceMapComplex.obj (freeAbelianSimplicial X)).d
      (n + 1) n ≫ f.f n = 0
    rw [← f.comm (n + 1) n]
    simp
  have hd : (forget₂ (ModuleCat ℤ) AddCommGrpCat).map
      ((X.chainComplex (ModuleCat.of ℤ ℤ)).d (n + 1) n) =
      ((alternatingFaceMapComplex AddCommGrpCat).obj (freeAbelianSimplicial X)).d
        (n + 1) n := by
    change (forget₂ (ModuleCat ℤ) AddCommGrpCat).map
      (((alternatingFaceMapComplex (ModuleCat ℤ)).obj (freeIntegralSimplicial X)).d (n + 1) n) = _
    have he := (((alternatingFaceMapComplexCompMapHomologicalComplexIso
      (forget₂ (ModuleCat ℤ) AddCommGrpCat)).app (freeIntegralSimplicial X)).hom).comm (n + 1) n
    simpa [alternatingFaceMapComplexCompMapHomologicalComplexIso] using he.symm
  let F := forget₂ (ModuleCat ℤ) AddCommGrpCat
  let t : (X.chainComplex (ModuleCat.of ℤ ℤ)).X n ⟶ ModuleCat.of ℤ ℤ :=
    F.preimage (X := (X.chainComplex (ModuleCat.of ℤ ℤ)).X n)
      (Y := ModuleCat.of ℤ ℤ) (normalizedFunctionalHom n c)
  have ht : (X.chainComplex (ModuleCat.of ℤ ℤ)).d (n + 1) n ≫ t = 0 := by
    apply F.map_injective
    rw [F.map_zero, F.map_comp]
    change F.map ((X.chainComplex (ModuleCat.of ℤ ℤ)).d (n + 1) n) ≫
      F.map (F.preimage (X := (X.chainComplex (ModuleCat.of ℤ ℤ)).X n)
      (Y := ModuleCat.of ℤ ℤ) (normalizedFunctionalHom n c)) = 0
    rw [F.map_preimage, hd]
    change (_ ≫ f.f n) ≫
      (HomologicalComplex.singleObjXSelf (.down ℕ) n (AddCommGrpCat.of ℤ)).hom = 0
    rw [h, zero_comp]
  have hb := ConcreteCategory.congr_hom ht b
  simpa [normalizedFunctional, t, F] using hb

/-- Moore normalization does not change a cocycle on a cycle. -/
theorem normalizedFunctional_cycle {X : SSet.{0}} (n : ℕ)
    (c : X.chainComplex (ModuleCat.of ℤ ℤ) ⟶
      (HomologicalComplex.single (ModuleCat ℤ) (.down ℕ) (n + 1)).obj (ModuleCat.of ℤ ℤ))
    (a : (X.chainComplex (ModuleCat.of ℤ ℤ)).X (n + 1))
    (ha : (((alternatingFaceMapComplex AddCommGrpCat).obj
      (freeAbelianSimplicial X)).d (n + 1) n) a = 0) :
    normalizedFunctional (n + 1) c a =
      ((abelianCocycle (n + 1) c).f (n + 1) ≫
        (HomologicalComplex.singleObjXSelf (.down ℕ) (n + 1) (AddCommGrpCat.of ℤ)).hom) a := by
  let H := (homotopyPInftyToId (freeAbelianSimplicial X)).compRightId
    (abelianCocycle (n + 1) c)
  have h := H.comm (n + 1)
  rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex,
    HomologicalComplex.single_obj_d, comp_zero, add_zero] at h
  have he := ConcreteCategory.congr_hom h a
  change ((AlternatingFaceMapComplex.obj (freeAbelianSimplicial X)).d (n + 1) n) a = 0 at ha
  simp only [HomologicalComplex.comp_f, AddCommGrpCat.comp_apply,
    AddCommGrpCat.hom_add, AddMonoidHom.add_apply, ha, map_zero, zero_add] at he
  rw [normalizedFunctional_apply]
  exact congrArg
    (fun z => (HomologicalComplex.singleObjXSelf (.down ℕ) (n + 1) (AddCommGrpCat.of ℤ)).hom z) he

/-- A cycle can be evaluated before Moore normalization and forgetting scalars. -/
theorem normalizedFunctional_cycle_coordinate {X : SSet.{0}} (n : ℕ)
    (c : X.chainComplex (ModuleCat.of ℤ ℤ) ⟶
      (HomologicalComplex.single (ModuleCat ℤ) (.down ℕ) (n + 1)).obj (ModuleCat.of ℤ ℤ))
    (a : (X.chainComplex (ModuleCat.of ℤ ℤ)).X (n + 1))
    (ha : ((X.chainComplex (ModuleCat.of ℤ ℤ)).d (n + 1) n) a = 0) :
    normalizedFunctional (n + 1) c a =
      (HomologicalComplex.singleObjXSelf (.down ℕ) (n + 1) (ModuleCat.of ℤ ℤ)).hom
        ((c.f (n + 1)) a) := by
  rw [normalizedFunctional_cycle n c a (by rw [freeAbelian_boundary_apply]; exact ha),
    abelianCocycle_coordinate]
  rfl

/-- On a singular generator the map has exactly the normalized cocycle value. -/
theorem cocycleMap_coordinate {X : SSet.{0}} (n : ℕ)
    (c : X.chainComplex (ModuleCat.of ℤ ℤ) ⟶
      (HomologicalComplex.single (ModuleCat ℤ) (.down ℕ) n).obj (ModuleCat.of ℤ ℤ))
    (x : X _⦋n⦌) :
    (modelDegreeIso (AddCommGrpCat.of ℤ) n).hom ((cocycleMap n c).app (op ⦋n⦌) x) =
      normalizedFunctional n c ((X.ιChainComplex (R := ModuleCat.of ℤ ℤ) x) 1) := by
  have h := ConcreteCategory.congr_hom (simplicialAbelianCocycleMap_coordinate n c)
    ((X.ιChainComplex (R := ModuleCat.of ℤ ℤ) x) 1)
  rw [normalizedFunctional_apply]
  exact h

end

end Submission.Obl.hs304_odd_em_integral_doldkan_homology_model
