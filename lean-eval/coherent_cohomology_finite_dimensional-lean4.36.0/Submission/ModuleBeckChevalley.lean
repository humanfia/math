import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.OpenImmersion

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace Submission.ModuleBeckChevalley

noncomputable section

variable {X Y : Scheme.{0}}

noncomputable def componentAddIso
    (f : X ⟶ Y) (U : Y.Opens) (M : X.Modules)
    (V : (U : Scheme).Opens) :
    (forget₂ (ModuleCat Γ((U : Scheme), V)) Ab).obj
        (((Scheme.Modules.pushforward f ⋙
          Scheme.Modules.restrictFunctor U.ι).obj M).val.obj (.op V)) ≅
      (forget₂ (ModuleCat Γ((U : Scheme), V)) Ab).obj
        (((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι ⋙
          Scheme.Modules.pushforward (f ∣_ U)).obj M).val.obj (.op V)) := by
  let P := f ⁻¹ᵁ U
  let Z := (f ∣_ U) ⁻¹ᵁ V
  let eS := Scheme.Modules.restrictAppIso U.ι
    ((Scheme.Modules.pushforward f).obj M) V
  let eM := M.val.presheaf.mapIso
    (eqToIso (congrArg Opposite.op
      (image_morphismRestrict_preimage f U V).symm))
  let eT := Scheme.Modules.restrictAppIso P.ι M Z
  exact eS ≪≫ eM ≪≫ eT.symm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma componentAddIso_naturality
    (f : X ⟶ Y) (U : Y.Opens) (M : X.Modules)
    {V W : ((U : Scheme).Opens)ᵒᵖ} (k : V ⟶ W) :
    (((Scheme.Modules.pushforward f ⋙
        Scheme.Modules.restrictFunctor U.ι).obj M).val.presheaf.map k) ≫
        (componentAddIso f U M W.unop).hom =
      (componentAddIso f U M V.unop).hom ≫
        (((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι ⋙
          Scheme.Modules.pushforward (f ∣_ U)).obj M).val.presheaf.map k) := by
  let P := f ⁻¹ᵁ U
  let ZV := (f ∣_ U) ⁻¹ᵁ V.unop
  let ZW := (f ∣_ U) ⁻¹ᵁ W.unop
  let kP :=
    ((TopologicalSpace.Opens.map (f ∣_ U).base).map k.unop).op
  let eSV := Scheme.Modules.restrictAppIso U.ι
    ((Scheme.Modules.pushforward f).obj M) V.unop
  let eSW := Scheme.Modules.restrictAppIso U.ι
    ((Scheme.Modules.pushforward f).obj M) W.unop
  let eTV := Scheme.Modules.restrictAppIso P.ι M ZV
  let eTW := Scheme.Modules.restrictAppIso P.ι M ZW
  let aV := eqToHom (congrArg Opposite.op
    (image_morphismRestrict_preimage f U V.unop).symm)
  let aW := eqToHom (congrArg Opposite.op
    (image_morphismRestrict_preimage f U W.unop).symm)
  let sK := Opposite.op (homOfLE <|
    Scheme.Hom.image_mono U.ι (leOfHom k.unop))
  let tK := Opposite.op (homOfLE <|
    Scheme.Hom.image_mono P.ι (leOfHom kP.unop))
  have hS :=
    Scheme.Modules.map_restrictAppIso_hom U.ι
      ((Scheme.Modules.pushforward f).obj M) k
  have hT :=
    Scheme.Modules.restrictAppIso_inv_map P.ι M kP
  have hS' :
      (((Scheme.Modules.restrictFunctor U.ι).obj
        ((Scheme.Modules.pushforward f).obj M)).val.presheaf.map k) ≫
          eSW.hom =
        eSV.hom ≫
          ((Scheme.Modules.pushforward f).obj M).val.presheaf.map sK := by
    exact hS
  have hT' :
      eTV.inv ≫
          (((Scheme.Modules.pushforward (f ∣_ U)).obj
            ((Scheme.Modules.restrictFunctor P.ι).obj M)).val.presheaf.map k) =
        M.val.presheaf.map tK ≫ eTW.inv := by
    exact hT
  have hM :
      ((Scheme.Modules.pushforward f).obj M).val.presheaf.map sK ≫
          M.val.presheaf.map aW =
        M.val.presheaf.map aV ≫ M.val.presheaf.map tK := by
    change
      M.val.presheaf.map ((TopologicalSpace.Opens.map f.base).op.map sK) ≫
          M.val.presheaf.map aW =
        M.val.presheaf.map aV ≫ M.val.presheaf.map tK
    rw [← M.val.presheaf.map_comp, ← M.val.presheaf.map_comp]
    apply congrArg M.val.presheaf.map
    apply Subsingleton.elim
  change
    (((Scheme.Modules.restrictFunctor U.ι).obj
      ((Scheme.Modules.pushforward f).obj M)).val.presheaf.map k) ≫
        eSW.hom ≫ M.val.presheaf.map aW ≫ eTW.inv =
      eSV.hom ≫ M.val.presheaf.map aV ≫ eTV.inv ≫
        (((Scheme.Modules.pushforward (f ∣_ U)).obj
          ((Scheme.Modules.restrictFunctor P.ι).obj M)).val.presheaf.map k)
  calc
    _ = ((((Scheme.Modules.restrictFunctor U.ι).obj
          ((Scheme.Modules.pushforward f).obj M)).val.presheaf.map k) ≫
        eSW.hom) ≫ M.val.presheaf.map aW ≫ eTW.inv := by
          simp only [Category.assoc]
    _ = (eSV.hom ≫
        ((Scheme.Modules.pushforward f).obj M).val.presheaf.map sK) ≫
          M.val.presheaf.map aW ≫ eTW.inv :=
      congrArg (fun q => q ≫ M.val.presheaf.map aW ≫ eTW.inv) hS'
    _ = eSV.hom ≫
        (((Scheme.Modules.pushforward f).obj M).val.presheaf.map sK ≫
          M.val.presheaf.map aW) ≫ eTW.inv := by
            simp only [Category.assoc]
    _ = eSV.hom ≫
        (M.val.presheaf.map aV ≫ M.val.presheaf.map tK) ≫ eTW.inv :=
      congrArg (fun q => eSV.hom ≫ q ≫ eTW.inv) hM
    _ = eSV.hom ≫ M.val.presheaf.map aV ≫
        (M.val.presheaf.map tK ≫ eTW.inv) := by
          simp only [Category.assoc]
    _ = eSV.hom ≫ M.val.presheaf.map aV ≫
        (eTV.inv ≫
          (((Scheme.Modules.pushforward (f ∣_ U)).obj
            ((Scheme.Modules.restrictFunctor P.ι).obj M)).val.presheaf.map k)) :=
      congrArg (fun q => eSV.hom ≫ M.val.presheaf.map aV ≫ q) hT'.symm
    _ = _ := rfl

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma componentAddIso_map_naturality
    (f : X ⟶ Y) (U : Y.Opens) {M N : X.Modules} (g : M ⟶ N)
    (V : (U : Scheme).Opens) :
    (forget₂ (ModuleCat Γ((U : Scheme), V)) Ab).map
        (((Scheme.Modules.pushforward f ⋙
          Scheme.Modules.restrictFunctor U.ι).map g).val.app (.op V)) ≫
        (componentAddIso f U N V).hom =
      (componentAddIso f U M V).hom ≫
        (forget₂ (ModuleCat Γ((U : Scheme), V)) Ab).map
          (((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι ⋙
            Scheme.Modules.pushforward (f ∣_ U)).map g).val.app (.op V)) := by
  let a := eqToHom (congrArg Opposite.op
    (image_morphismRestrict_preimage f U V).symm)
  dsimp [componentAddIso, Scheme.Modules.restrictAppIso]
  change
    (forget₂
        (ModuleCat Γ(X, f ⁻¹ᵁ (U.ι ''ᵁ V))) Ab).map
          (g.val.app (.op (f ⁻¹ᵁ (U.ι ''ᵁ V)))) ≫
        N.val.presheaf.map a =
      M.val.presheaf.map a ≫
        (forget₂
          (ModuleCat Γ(X,
            (f ⁻¹ᵁ U).ι ''ᵁ ((f ∣_ U) ⁻¹ᵁ V))) Ab).map
            (g.val.app
              (.op ((f ⁻¹ᵁ U).ι ''ᵁ ((f ∣_ U) ⁻¹ᵁ V))))
  change
    g.app (f ⁻¹ᵁ (U.ι ''ᵁ V)) ≫ N.presheaf.map a =
      M.presheaf.map a ≫
        g.app ((f ⁻¹ᵁ U).ι ''ᵁ ((f ∣_ U) ⁻¹ᵁ V))
  exact (g.mapPresheaf.naturality a).symm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable def pushforwardRestrictIso
    (f : X ⟶ Y) (U : Y.Opens) :
    Scheme.Modules.pushforward f ⋙ Scheme.Modules.restrictFunctor U.ι ≅
      Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι ⋙
        Scheme.Modules.pushforward (f ∣_ U) :=
  NatIso.ofComponents (fun M =>
    (SheafOfModules.fullyFaithfulForget _).preimageIso <|
      PresheafOfModules.isoMk (fun V =>
        ModuleCat.isoMk
          (componentAddIso f U M V.unop) (by
                intro r
                let P := f ⁻¹ᵁ U
                let Z := (f ∣_ U) ⁻¹ᵁ V.unop
                let eS := Scheme.Modules.restrictAppIso U.ι
                  ((Scheme.Modules.pushforward f).obj M) V.unop
                let eM := M.val.presheaf.mapIso
                  (eqToIso (congrArg Opposite.op
                    (image_morphismRestrict_preimage
                      f U V.unop).symm))
                let eT := Scheme.Modules.restrictAppIso P.ι M Z
                let sY : Γ(Y, U.ι ''ᵁ V.unop) :=
                  (U.ι.appIso V.unop).inv r
                let sX : Γ(X, f ⁻¹ᵁ (U.ι ''ᵁ V.unop)) :=
                  f.app (U.ι ''ᵁ V.unop) sY
                let tP : Γ((P : Scheme), Z) :=
                  (f ∣_ U).app V.unop r
                let tX : Γ(X, P.ι ''ᵁ Z) :=
                  (P.ι.appIso Z).inv tP
                have hS :
                    ((((Scheme.Modules.restrictFunctor U.ι).obj
                        ((Scheme.Modules.pushforward f).obj M)).smul r).asHom) ≫
                        eS.hom =
                      eS.hom ≫
                        (((Scheme.Modules.pushforward f).obj M).smul sY).asHom := by
                  simpa [sY] using
                    Scheme.Modules.smul_restrictAppIso_hom U.ι
                      ((Scheme.Modules.pushforward f).obj M) V.unop r
                have hPush :
                    (((Scheme.Modules.pushforward f).obj M).smul sY).asHom =
                      (M.smul sX).asHom := by
                  rfl
                have hT :
                    eT.inv ≫
                        ((((Scheme.Modules.pushforward (f ∣_ U)).obj
                          ((Scheme.Modules.restrictFunctor P.ι).obj M)).smul r).asHom) =
                      (M.smul tX).asHom ≫ eT.inv := by
                  have h₀ :=
                    Scheme.Modules.smul_restrictAppIso_inv P.ι M Z tX
                  have ht : (P.ι.appIso Z).hom tX = tP := by
                    exact (P.ι.appIso Z).inv_hom_id_apply tP
                  calc
                    eT.inv ≫
                          ((((Scheme.Modules.pushforward (f ∣_ U)).obj
                            ((Scheme.Modules.restrictFunctor P.ι).obj M)).smul r).asHom) =
                        eT.inv ≫
                          (((Scheme.Modules.restrictFunctor P.ι).obj M).smul tP).asHom := by
                            rfl
                    _ = eT.inv ≫
                        (((Scheme.Modules.restrictFunctor P.ι).obj M).smul
                          ((P.ι.appIso Z).hom tX)).asHom := by rw [ht]
                    _ = (M.smul tX).asHom ≫ eT.inv := h₀.symm
                have hscalar :
                    X.presheaf.map
                        (eqToHom (image_morphismRestrict_preimage
                          f U V.unop)).op sX =
                      tX := by
                  have h₀ := ConcreteCategory.congr_hom
                    (morphismRestrict_app f U V.unop) r
                  have hsY : sY = r := by
                    dsimp [sY]
                    rw [Scheme.Opens.ι_appIso]
                    rfl
                  have h₁ :
                      (ConcreteCategory.hom
                        (f.app (U.ι ''ᵁ V.unop) ≫
                          X.presheaf.map
                            (eqToHom (image_morphismRestrict_preimage
                              f U V.unop)).op)) sY =
                        tP := by
                    rw [hsY]
                    exact h₀.symm
                  calc
                    _ = (ConcreteCategory.hom
                        (f.app (U.ι ''ᵁ V.unop) ≫
                          X.presheaf.map
                            (eqToHom (image_morphismRestrict_preimage
                              f U V.unop)).op)) sY := by
                          change
                            (ConcreteCategory.hom
                              (X.presheaf.map
                                (eqToHom (image_morphismRestrict_preimage
                                  f U V.unop)).op))
                                ((ConcreteCategory.hom
                                  (f.app (U.ι ''ᵁ V.unop))) sY) =
                              _
                          exact (ConcreteCategory.comp_apply _ _ _).symm
                    _ = tP := h₁
                    _ = tX := by
                      dsimp [tX]
                      rw [Scheme.Opens.ι_appIso]
                      rfl
                have hM :
                    (M.smul sX).asHom ≫ eM.hom =
                      eM.hom ≫ (M.smul tX).asHom := by
                  let k := eqToHom (congrArg Opposite.op
                    (image_morphismRestrict_preimage f U V.unop).symm)
                  have h₀ := M.val.smul_map k sX
                  have hscalar' :
                      (ConcreteCategory.hom
                        (X.ringCatSheaf.obj.map k)) sX =
                        tX := by
                    let l :=
                      (eqToHom (image_morphismRestrict_preimage
                        f U V.unop)).op
                    have hk : k = l :=
                      Subsingleton.elim _ _
                    have hmapAt :
                        (ConcreteCategory.hom
                          (X.ringCatSheaf.obj.map k)) sX =
                          (ConcreteCategory.hom
                            (X.presheaf.map l)) sX := by
                      rw [hk]
                      rfl
                    exact hmapAt.trans (by simpa [l] using hscalar)
                  change
                    ((M.val.obj (.op (f ⁻¹ᵁ (U.ι ''ᵁ V.unop)))).smul sX).asHom ≫
                        M.val.presheaf.map k =
                      M.val.presheaf.map k ≫
                        ((M.val.obj (.op (P.ι ''ᵁ Z))).smul tX).asHom
                  calc
                    _ = M.val.presheaf.map k ≫
                        ((M.val.obj (.op (P.ι ''ᵁ Z))).smul
                          ((ConcreteCategory.hom
                            (X.ringCatSheaf.obj.map k)) sX)).asHom := h₀
                    _ = _ := by rw [hscalar']
                change
                  eS.hom ≫ eM.hom ≫ eT.inv ≫
                        ((((Scheme.Modules.pushforward (f ∣_ U)).obj
                          ((Scheme.Modules.restrictFunctor P.ι).obj M)).smul r).asHom) =
                    ((((Scheme.Modules.restrictFunctor U.ι).obj
                      ((Scheme.Modules.pushforward f).obj M)).smul r).asHom) ≫
                      eS.hom ≫ eM.hom ≫ eT.inv
                calc
                  _ = eS.hom ≫ eM.hom ≫
                      (eT.inv ≫
                        ((((Scheme.Modules.pushforward (f ∣_ U)).obj
                          ((Scheme.Modules.restrictFunctor P.ι).obj M)).smul r).asHom)) := by
                            rfl
                  _ = eS.hom ≫ eM.hom ≫
                      ((M.smul tX).asHom ≫ eT.inv) :=
                        congrArg (fun q => eS.hom ≫ eM.hom ≫ q) hT
                  _ = eS.hom ≫
                      (eM.hom ≫ (M.smul tX).asHom) ≫ eT.inv := by
                        simp only [Category.assoc]
                  _ = eS.hom ≫
                      ((M.smul sX).asHom ≫ eM.hom) ≫ eT.inv :=
                        congrArg (fun q => eS.hom ≫ q ≫ eT.inv) hM.symm
                  _ = eS.hom ≫ (M.smul sX).asHom ≫ eM.hom ≫ eT.inv := by
                        simp only [Category.assoc]
                  _ = eS.hom ≫
                      (((Scheme.Modules.pushforward f).obj M).smul sY).asHom ≫
                        eM.hom ≫ eT.inv := by rw [hPush]
                  _ = (((((Scheme.Modules.restrictFunctor U.ι).obj
                        ((Scheme.Modules.pushforward f).obj M)).smul r).asHom) ≫
                      eS.hom) ≫ eM.hom ≫ eT.inv :=
                        (congrArg
                          (fun q => q ≫ eM.hom ≫ eT.inv) hS).symm
                  _ = _ := by rfl)) (by
        intro V W k
        refine ModuleCat.hom_ext ?_
        apply LinearMap.ext
        intro x
        exact ConcreteCategory.congr_hom
          (componentAddIso_naturality f U M k) x)) (by
  intro M N g
  apply Scheme.Modules.hom_ext
  intro V
  exact componentAddIso_map_naturality f U g V)

set_option maxRecDepth 4000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma pushforwardRestrictIso_hom_app
    (f : X ⟶ Y) (U : Y.Opens) (M : X.Modules)
    (V : (U : Scheme).Opens) :
    (forget₂ (ModuleCat Γ((U : Scheme), V)) Ab).map
        (((pushforwardRestrictIso f U).hom.app M).val.app (.op V)) =
      (componentAddIso f U M V).hom := by
  dsimp [pushforwardRestrictIso]
  change (componentAddIso f U M V).hom =
    (componentAddIso f U M V).hom
  rfl

end

end Submission.ModuleBeckChevalley
