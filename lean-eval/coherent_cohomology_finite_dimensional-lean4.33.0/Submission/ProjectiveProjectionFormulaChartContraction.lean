import Submission.ProjectiveProjectionFormulaChartSections
import Submission.ProjectiveSerreLocal

open CategoryTheory AlgebraicGeometry MonoidalCategory TopologicalSpace Opposite

namespace Submission.ProjectiveProjectionFormula.ChartContraction

noncomputable section

variable (R : Type) [CommRing R] (N : ℕ)
variable {X : Scheme.{0}}
variable (i : X ⟶ Submission.ProjectiveSpace.scheme R N)
variable (M : X.Modules) (d : ℤ) (j : Fin (N + 1))

private abbrev Y := Submission.ProjectiveSpace.scheme R N
private abbrev U := Submission.ProjectiveSpace.standardOpen R N j
private abbrev P := i ⁻¹ᵁ U R N j
private abbrev L : X.Modules :=
  (Scheme.Modules.pullback i).obj (Submission.ProjectiveSpace.twist R N d)

local instance (Z : Scheme.{0}) (V : Z.Opens) :
    CommRing (Z.ringCatSheaf.obj.obj (.op V)) := by
  change CommRing (Z.sheaf.obj.obj (.op V))
  infer_instance

noncomputable local instance (Z : Scheme.{0}) (V : Z.Opens) :
    MonoidalCategoryStruct (ModuleCat (Z.ringCatSheaf.obj.obj (.op V))) :=
  ModuleCat.MonoidalCategory.instMonoidalCategoryStruct

noncomputable local instance (Z : Scheme.{0}) (V : Z.Opens) :
    MonoidalCategory (ModuleCat (Z.ringCatSheaf.obj.obj (.op V))) :=
  ModuleCat.monoidalCategory

private noncomputable def sourceEP :=
  (L R N i d).presheaf.mapIso
    (eqToIso (P R N i j).ι_image_top.symm).op

private noncomputable def sourceE0 :=
  Scheme.Modules.restrictAppIso (P R N i j).ι
    (L R N i d) (⊤ : (P R N i j : Scheme).Opens)

private noncomputable def sourceE1 :=
  Submission.ProjectiveProjectionFormulaLocal.pullbackTwistSectionsIso
    R N i d j (⊤ : (P R N i j : Scheme).Opens)

private noncomputable def sourceE2 :=
  Submission.ProjectiveProjectionFormulaChartSections.freePUnitSectionsIsoUnit
    (P R N i j : Scheme) (⊤ : (P R N i j : Scheme).Opens)

private noncomputable def sourceER :=
  (P R N i j).topIso

private abbrev chartRing :=
  (P R N i j : Scheme).ringCatSheaf.obj.obj
    (.op (⊤ : (P R N i j : Scheme).Opens))

private noncomputable def moduleIsoAddEquiv
    {S : Type} [Ring S] {A B : ModuleCat S} (e : A ≅ B) :
    A ≃+ B :=
  { toFun := e.hom
    invFun := e.inv
    left_inv := e.hom_inv_id_apply
    right_inv := e.inv_hom_id_apply
    map_add' := e.hom.hom.map_add }

private noncomputable def addCommGrpIsoAddEquiv
    {A B : AddCommGrpCat} (e : A ≅ B) : A ≃+ B :=
  { toFun := e.hom
    invFun := e.inv
    left_inv := e.hom_inv_id_apply
    right_inv := e.inv_hom_id_apply
    map_add' := e.hom.hom.map_add }

private noncomputable def ringIsoAddEquiv
    {S T : CommRingCat} (e : S ≅ T) : S ≃+ T :=
  { toFun := e.hom
    invFun := e.inv
    left_inv := e.hom_inv_id_apply
    right_inv := e.inv_hom_id_apply
    map_add' := e.hom.hom.map_add }

private noncomputable def sourceEPAdd :=
  addCommGrpIsoAddEquiv (sourceEP R N i d j)

private noncomputable def sourceE0Add :=
  addCommGrpIsoAddEquiv (sourceE0 R N i d j)

private noncomputable def sourceE1Add :=
  moduleIsoAddEquiv
    (S := chartRing R N i j)
    (sourceE1 R N i d j)

private noncomputable def sourceE2Add :=
  moduleIsoAddEquiv
    (S := chartRing R N i j)
    (sourceE2 R N i j)

private noncomputable def sourceERAdd :=
  ringIsoAddEquiv (sourceER R N i j)

private noncomputable def sourceTwistAddEquiv :
    (L R N i d).val.obj (.op (P R N i j)) ≃+
      X.sheaf.obj.obj (.op (P R N i j)) :=
  (sourceEPAdd R N i d j).symm |>.trans
    ((sourceE0Add R N i d j).symm |>.trans
      ((sourceE1Add R N i d j).symm |>.trans
        ((sourceE2Add R N i j).trans
          (sourceERAdd R N i j))))

private theorem sourceTwistAddEquiv_apply
    (t : (L R N i d).val.obj (.op (P R N i j))) :
    sourceTwistAddEquiv R N i d j t =
      (sourceER R N i j).hom
        ((sourceE2 R N i j).hom
          ((sourceE1 R N i d j).inv
            ((sourceE0 R N i d j).inv
              ((sourceEP R N i d j).inv t)))) := by
  rfl

set_option maxHeartbeats 2000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem sourceTwistAddEquiv_smul
    (r : X.sheaf.obj.obj (.op (P R N i j)))
    (t : (L R N i d).val.obj (.op (P R N i j))) :
    sourceTwistAddEquiv R N i d j (r • t) =
      r • sourceTwistAddEquiv R N i d j t := by
  rw [sourceTwistAddEquiv_apply, sourceTwistAddEquiv_apply]
  let eP := sourceEP R N i d j
  let e0 := sourceE0 R N i d j
  let e1 := sourceE1 R N i d j
  let e2 := sourceE2 R N i j
  let eR := sourceER R N i j
  change
    eR.hom (e2.hom (e1.inv (e0.inv (eP.inv (r • t))))) =
      (show Γ(X, P R N i j) from r) *
        eR.hom (e2.hom (e1.inv (e0.inv (eP.inv t))))
  have hP :
      eP.inv (r • t) =
        X.presheaf.map
            (eqToHom (P R N i j).ι_image_top).op r •
          eP.inv t := by
    have heP :
        eP.inv =
          (L R N i d).presheaf.map
            (eqToHom (P R N i j).ι_image_top).op := by
      rfl
    rw [heP]
    exact (L R N i d).map_smul
      (eqToHom (P R N i j).ι_image_top) r t
  have htop :
      ((P R N i j).ι.appIso (⊤ : (P R N i j : Scheme).Opens)).hom
          (X.presheaf.map
            (eqToHom (P R N i j).ι_image_top).op r) =
        eR.inv r := by
    dsimp [eR]
    rw [Scheme.Opens.ι_appIso]
    rfl
  have h01 :
      e0.inv (eP.inv (r • t)) =
        eR.inv r • e0.inv (eP.inv t) := by
    calc
      e0.inv (eP.inv (r • t)) =
          e0.inv
            (X.presheaf.map
                (eqToHom (P R N i j).ι_image_top).op r •
              eP.inv t) :=
        congrArg (fun x => e0.inv x) hP
      _ =
        ((P R N i j).ι.appIso
            (⊤ : (P R N i j : Scheme).Opens)).hom
              (X.presheaf.map
                (eqToHom (P R N i j).ι_image_top).op r) •
          e0.inv (eP.inv t) := by
            exact Scheme.Modules.smul_restrictAppIso_inv_apply
              (P R N i j).ι (L R N i d)
              (⊤ : (P R N i j : Scheme).Opens) _ _
      _ = eR.inv r • e0.inv (eP.inv t) := by
        rw [htop]
  rw [h01]
  have h1 :
      e1.inv (eR.inv r • e0.inv (eP.inv t)) =
        eR.inv r • e1.inv (e0.inv (eP.inv t)) := by
    exact e1.inv.hom.map_smul _ _
  have h2 :
      e2.hom (eR.inv r • e1.inv (e0.inv (eP.inv t))) =
        eR.inv r • e2.hom (e1.inv (e0.inv (eP.inv t))) := by
    exact e2.hom.hom.map_smul _ _
  calc
    eR.hom (e2.hom (e1.inv
        (eR.inv r • e0.inv (eP.inv t)))) =
      eR.hom (e2.hom
        (eR.inv r • e1.inv (e0.inv (eP.inv t)))) :=
          congrArg (fun x => eR.hom (e2.hom x)) h1
    _ = eR.hom
        (eR.inv r • e2.hom (e1.inv (e0.inv (eP.inv t)))) :=
          congrArg (fun x => eR.hom x) h2
    _ = (show Γ(X, P R N i j) from r) *
        eR.hom (e2.hom (e1.inv (e0.inv (eP.inv t)))) := by
      change eR.hom (eR.inv (show Γ(X, P R N i j) from r) * _) =
        (show Γ(X, P R N i j) from r) * eR.hom _
      rw [map_mul]
      have hr :
          eR.hom (eR.inv (show Γ(X, P R N i j) from r)) =
            (show Γ(X, P R N i j) from r) :=
        eR.inv_hom_id_apply _
      rw [hr]

noncomputable def sourceTwistLinearEquiv :
    (L R N i d).val.obj (.op (P R N i j)) ≃ₗ[
      (X.sheaf.obj.obj (.op (P R N i j)))]
      X.sheaf.obj.obj (.op (P R N i j)) :=
  { sourceTwistAddEquiv R N i d j with
    map_smul' := sourceTwistAddEquiv_smul R N i d j }

set_option maxRecDepth 4000 in
noncomputable def sourceTensorLinearEquiv :
    TensorProduct
        (X.sheaf.obj.obj (.op (P R N i j)))
        (M.val.obj (.op (P R N i j)))
        ((L R N i d).val.obj (.op (P R N i j))) ≃ₗ[
      X.sheaf.obj.obj (.op (P R N i j))]
        M.val.obj (.op (P R N i j)) :=
  (sourceTwistLinearEquiv R N i d j).lTensor
      (M.val.obj (.op (P R N i j))) ≪≫ₗ
    TensorProduct.rid
      (X.sheaf.obj.obj (.op (P R N i j)))
      (M.val.obj (.op (P R N i j)))

set_option maxRecDepth 4000 in
theorem sourceTensorLinearEquiv_tmul
    (m : M.val.obj (.op (P R N i j)))
    (t : (L R N i d).val.obj (.op (P R N i j))) :
    sourceTensorLinearEquiv R N i M d j (m ⊗ₜ t) =
      sourceTwistLinearEquiv R N i d j t • m := by
  rfl

end

end Submission.ProjectiveProjectionFormula.ChartContraction
