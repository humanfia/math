import Submission.TerminalEvaluation

open CategoryTheory AlgebraicGeometry TopologicalSpace
open CategoryTheory.Limits Opposite

namespace Submission.ProjectiveSpace

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

attribute [local instance] Classical.propDecidable
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] MvPolynomial.algebraMvPolynomial

variable (R : Type) [CommRing R] (N : ℕ)

noncomputable def localizationGlobalSectionsComplexMap
    (r : R) (F : Sheaf (Opens.grothendieckTopology (scheme R N))
      AddCommGrpCat) :
    Submission.Cech.sheafGlobalSectionsComplex (injectiveResolution F) ⟶
      Submission.Cech.sheafGlobalSectionsComplex
        (Probe.ExtLift.mapInjectiveResolution'
          (localizationSheafRestrictionFunctor R N r)
            (injectiveResolution F)) :=
  (NatTrans.mapHomologicalComplex
    (localizationGlobalSectionsNatTrans R N r)
    (ComplexShape.up ℕ)).app (injectiveResolution F).cocomplex

lemma localizationGlobalSectionsComplexMap_f_apply
    (r : R) (F : Sheaf (Opens.grothendieckTopology (scheme R N))
      AddCommGrpCat) (degree : ℕ)
    (p : Submission.Cech.sheafCohomologyUnit (T := scheme R N) ⟶
      (injectiveResolution F).cocomplex.X degree) :
    (localizationGlobalSectionsComplexMap R N r F).f degree p =
      localizationGlobalSectionsExtMap R N r F degree p := by
  rfl

section CrossSite

variable {T S : Type} [TopologicalSpace T] [TopologicalSpace S]
variable {F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat}
variable {G : Sheaf (Opens.grothendieckTopology S) AddCommGrpCat}

noncomputable def crossSiteHomComplexMap
    (I : InjectiveResolution F) (J : InjectiveResolution G)
    (g : Submission.Cech.sheafGlobalSectionsComplex I ⟶
      Submission.Cech.sheafGlobalSectionsComplex J) :
    Submission.Cech.sheafHomComplex I ⟶ Submission.Cech.sheafHomComplex J :=
  (Submission.Cech.globalSectionsComplexIsoHomComplex I).inv ≫
    (Submission.Cech.extendUpNat).map g ≫
    (Submission.Cech.globalSectionsComplexIsoHomComplex J).hom

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma crossSiteHomComplexMap_f_fromSingleMk
    (I : InjectiveResolution F) (J : InjectiveResolution G)
    (g : Submission.Cech.sheafGlobalSectionsComplex I ⟶
      Submission.Cech.sheafGlobalSectionsComplex J)
    (degree : ℕ) (p : Submission.Cech.sheafCohomologyUnit (T := T) ⟶
      I.cocomplex.X degree) :
    (crossSiteHomComplexMap I J g).f (degree : ℤ)
        (CochainComplex.HomComplex.Cochain.fromSingleMk
          (p ≫ (I.cochainComplexXIso (degree : ℤ) degree rfl).inv)
          (show (0 : ℤ) + degree = degree by simp)) =
      CochainComplex.HomComplex.Cochain.fromSingleMk
        (g.f degree p ≫
          (J.cochainComplexXIso (degree : ℤ) degree rfl).inv)
        (show (0 : ℤ) + degree = degree by simp) := by
  let q : ((Submission.Cech.extendUpNat).obj
      (Submission.Cech.sheafGlobalSectionsComplex I)).X (degree : ℤ) :=
    (HomologicalComplex.extendXIso
      (Submission.Cech.sheafGlobalSectionsComplex I)
        ComplexShape.embeddingUpNat (i := degree) rfl).inv p
  have hq :
      (Submission.Cech.globalSectionsComplexIsoHomComplex I).hom.f
          (degree : ℤ) q =
        CochainComplex.HomComplex.Cochain.fromSingleMk
          (p ≫ (I.cochainComplexXIso (degree : ℤ) degree rfl).inv)
          (show (0 : ℤ) + degree = degree by simp) := by
    rw [Submission.Cech.globalSectionsComplexIsoHomComplex_hom_f_apply_nat]
    simp [q]
  rw [← hq]
  have hcancel := HomologicalComplex.congr_hom
    (Submission.Cech.globalSectionsComplexIsoHomComplex I).hom_inv_id
      (degree : ℤ)
  rw [HomologicalComplex.comp_f, HomologicalComplex.id_f] at hcancel
  have hcancelApply := ConcreteCategory.congr_hom hcancel q
  simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at hcancelApply
  simp only [crossSiteHomComplexMap, HomologicalComplex.comp_f,
    ConcreteCategory.comp_apply]
  rw [hcancelApply]
  rw [Submission.Cech.globalSectionsComplexIsoHomComplex_hom_f_apply_nat]
  apply (CochainComplex.HomComplex.Cochain.fromSingleEquiv
    (show (0 : ℤ) + degree = degree by simp)).injective
  simp only [CochainComplex.HomComplex.Cochain.fromSingleEquiv_fromSingleMk]
  have hmap : ((Submission.Cech.extendUpNat).map g).f (degree : ℤ) =
      (HomologicalComplex.extendXIso
        (Submission.Cech.sheafGlobalSectionsComplex I)
          ComplexShape.embeddingUpNat (i := degree) rfl).hom ≫
        g.f degree ≫
        (HomologicalComplex.extendXIso
          (Submission.Cech.sheafGlobalSectionsComplex J)
            ComplexShape.embeddingUpNat (i := degree) rfl).inv :=
    HomologicalComplex.extendMap_f g ComplexShape.embeddingUpNat rfl
  rw [hmap]
  rw [cancel_mono]
  simp only [q, ConcreteCategory.comp_apply]
  let eI := HomologicalComplex.extendXIso
    (Submission.Cech.sheafGlobalSectionsComplex I)
      ComplexShape.embeddingUpNat (i := degree) rfl
  let eJ := HomologicalComplex.extendXIso
    (Submission.Cech.sheafGlobalSectionsComplex J)
      ComplexShape.embeddingUpNat (i := degree) rfl
  change ConcreteCategory.hom eJ.hom
      (ConcreteCategory.hom eJ.inv
        (ConcreteCategory.hom (g.f degree)
          (ConcreteCategory.hom eI.hom
            (ConcreteCategory.hom eI.inv p)))) =
    ConcreteCategory.hom (g.f degree) p
  have hI := ConcreteCategory.congr_hom eI.inv_hom_id p
  simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at hI
  rw [show ConcreteCategory.hom eI.hom
      (ConcreteCategory.hom eI.inv p) = p from hI]
  have hJ := ConcreteCategory.congr_hom eJ.inv_hom_id
    (ConcreteCategory.hom (g.f degree) p)
  simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at hJ
  exact hJ

set_option maxHeartbeats 1000000 in
lemma crossSiteHomologyAddEquiv_naturality
    (I : InjectiveResolution F) (J : InjectiveResolution G)
    (g : Submission.Cech.sheafGlobalSectionsComplex I ⟶
      Submission.Cech.sheafGlobalSectionsComplex J)
    (degree : ℕ)
    (x : (Submission.Cech.sheafHomComplex I).homology (degree : ℤ)) :
    let KI := (CochainComplex.singleFunctor
      (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat) 0).obj
        (Submission.Cech.sheafCohomologyUnit (T := T))
    let KJ := (CochainComplex.singleFunctor
      (Sheaf (Opens.grothendieckTopology S) AddCommGrpCat) 0).obj
        (Submission.Cech.sheafCohomologyUnit (T := S))
    let dI := CochainComplex.HomComplex.leftHomologyData
      KI I.cochainComplex (degree : ℤ)
    let dJ := CochainComplex.HomComplex.leftHomologyData
      KJ J.cochainComplex (degree : ℤ)
    let ψ := crossSiteHomComplexMap I J g
    (CochainComplex.HomComplex.homologyAddEquiv
      KJ J.cochainComplex (degree : ℤ))
        (HomologicalComplex.homologyMap ψ (degree : ℤ) x) =
      (ConcreteCategory.hom (ShortComplex.leftHomologyMap'
        ((HomologicalComplex.shortComplexFunctor AddCommGrpCat
          (ComplexShape.up ℤ) (degree : ℤ)).map ψ) dI dJ))
        ((CochainComplex.HomComplex.homologyAddEquiv
          KI I.cochainComplex (degree : ℤ)) x) := by
  dsimp
  let KI := (CochainComplex.singleFunctor
    (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat) 0).obj
      (Submission.Cech.sheafCohomologyUnit (T := T))
  let KJ := (CochainComplex.singleFunctor
    (Sheaf (Opens.grothendieckTopology S) AddCommGrpCat) 0).obj
      (Submission.Cech.sheafCohomologyUnit (T := S))
  let dI := CochainComplex.HomComplex.leftHomologyData
    KI I.cochainComplex (degree : ℤ)
  let dJ := CochainComplex.HomComplex.leftHomologyData
    KJ J.cochainComplex (degree : ℤ)
  let ψ := crossSiteHomComplexMap I J g
  let ψsc := (HomologicalComplex.shortComplexFunctor AddCommGrpCat
    (ComplexShape.up ℤ) (degree : ℤ)).map ψ
  have hNat := ShortComplex.LeftHomologyData.leftHomologyIso_hom_naturality
    ψsc dI dJ
  change (ConcreteCategory.hom dJ.homologyIso.hom)
      ((ConcreteCategory.hom
        (HomologicalComplex.homologyMap ψ (degree : ℤ))) x) =
    (ConcreteCategory.hom (ShortComplex.leftHomologyMap' ψsc dI dJ))
      ((ConcreteCategory.hom dI.homologyIso.hom) x)
  calc
    _ = (ConcreteCategory.hom
        (HomologicalComplex.homologyMap ψ (degree : ℤ) ≫
          dJ.homologyIso.hom)) x := rfl
    _ = (ConcreteCategory.hom
        (dI.homologyIso.hom ≫
          ShortComplex.leftHomologyMap' ψsc dI dJ)) x :=
      congrArg (fun k => k x) hNat.symm
    _ = _ := rfl

set_option maxHeartbeats 1000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma extMk_comp_ι_zero
    (J : InjectiveResolution G)
    (q : Submission.Cech.sheafCohomologyUnit (T := S) ⟶ G) :
    J.extMk (q ≫ J.ι.f 0) 1 rfl (by
        rw [Category.assoc, J.ι_f_zero_comp_complex_d, comp_zero]) =
      Abelian.Ext.mk₀ q := by
  letI := HasDerivedCategory.standard
    (Sheaf (Opens.grothendieckTopology S) AddCommGrpCat)
  let ι0 : G ⟶ J.cocomplex.X 0 := by simpa using J.ι.f 0
  have hι0_eq : ι0 = J.ι.f 0 := by simp [ι0]
  have hι0 : ι0 ≫ J.cocomplex.d 0 1 = 0 := by
    simp [ι0]
  have hι : J.extMk ι0 1 rfl hι0 =
      Abelian.Ext.mk₀ (𝟙 G) := by
    let z : CochainComplex.HomComplex.Cocycle
        ((CochainComplex.singleFunctor
          (Sheaf (Opens.grothendieckTopology S) AddCommGrpCat) 0).obj G)
        J.cochainComplex 0 :=
      CochainComplex.HomComplex.Cocycle.fromSingleMk
      (ι0 ≫ (J.cochainComplexXIso 0 0 rfl).inv)
      (zero_add 0) 1 rfl (by
        rw [J.cochainComplex_d 0 1 0 1 rfl rfl]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        rw [← Category.assoc, hι0, zero_comp])
    have hz : z = CochainComplex.HomComplex.Cocycle.ofHom J.ι' := by
      apply CochainComplex.HomComplex.Cocycle.ext
      apply (CochainComplex.HomComplex.Cochain.fromSingleEquiv
        (zero_add 0)).injective
      simp only [z, CochainComplex.HomComplex.Cocycle.fromSingleMk_coe,
        CochainComplex.HomComplex.Cocycle.ofHom_coe,
        CochainComplex.HomComplex.Cochain.fromSingleEquiv_fromSingleMk]
      simp [CochainComplex.HomComplex.Cochain.fromSingleEquiv,
        J.ι'_f_zero, hι0_eq]
    change J.extEquivCohomologyClass.symm (.mk z) =
      Abelian.Ext.mk₀ (𝟙 G)
    rw [hz]
    apply Abelian.Ext.ext
    rw [J.extEquivCohomologyClass_symm_mk_hom, Abelian.Ext.mk₀_hom]
    simp only [CochainComplex.HomComplex.Cocycle.equivHomShift_symm_apply]
    have hrs : ((CochainComplex.HomComplex.Cocycle.ofHom J.ι').rightShift
        0 0 (zero_add 0)).homOf =
      ShiftedHom.mk₀ 0 rfl J.ι' := by
      apply HomologicalComplex.Hom.ext
      funext i
      rw [CochainComplex.HomComplex.Cocycle.homOf_f]
      simp [CochainComplex.HomComplex.Cocycle.rightShift_coe,
        CochainComplex.HomComplex.Cochain.rightShift_v,
        CochainComplex.shiftFunctorZero_inv_app_f,
        HomologicalComplex.XIsoOfEq, ShiftedHom.mk₀,
        shiftFunctorZero']
    have hrs' : ((CochainComplex.HomComplex.Cocycle.ofHom J.ι').rightShift
        (↑(0 : ℕ)) 0 (by simp)).homOf =
      ShiftedHom.mk₀ (0 : ℤ) rfl J.ι' := by simpa using hrs
    rw [hrs']
    erw [ShiftedHom.map_mk₀]
    cat_disch
  calc
    _ = (Abelian.Ext.mk₀ q).comp
        (J.extMk ι0 1 rfl hι0)
          (zero_add 0) := by
      symm
      simpa [ι0] using J.mk₀_comp_extMk ι0 1 rfl hι0 q
    _ = _ := by rw [hι, Abelian.Ext.mk₀_comp_mk₀]; simp

lemma extRestrictionMapZero_extMk
    (I : InjectiveResolution F) (J : InjectiveResolution G)
    (e₀ : (Submission.Cech.sheafCohomologyUnit (T := T) ⟶ F) →+
      (Submission.Cech.sheafCohomologyUnit (T := S) ⟶ G))
    (e : (Submission.Cech.sheafCohomologyUnit (T := T) ⟶
        I.cocomplex.X 0) →+
      (Submission.Cech.sheafCohomologyUnit (T := S) ⟶
        J.cocomplex.X 0))
    (hι : ∀ q : Submission.Cech.sheafCohomologyUnit (T := T) ⟶ F,
      e (q ≫ I.ι.f 0) = e₀ q ≫ J.ι.f 0)
    (hd : ∀ (p : Submission.Cech.sheafCohomologyUnit (T := T) ⟶
        I.cocomplex.X 0), p ≫ I.cocomplex.d 0 1 = 0 →
      e p ≫ J.cocomplex.d 0 1 = 0)
    (p : Submission.Cech.sheafCohomologyUnit (T := T) ⟶
      I.cocomplex.X 0)
    (hp : p ≫ I.cocomplex.d 0 1 = 0) :
    Submission.ExtRestriction.mapZero _ _ e₀ (I.extMk p 1 rfl hp) =
      J.extMk (e p) 1 rfl (hd p hp) := by
  let q : Submission.Cech.sheafCohomologyUnit (T := T) ⟶ F :=
    I.exact₀.lift p hp
  have hq : q ≫ I.ι.f 0 = p := I.exact₀.lift_f p hp
  have hsource : I.extMk p 1 rfl hp = Abelian.Ext.mk₀ q := by
    simpa only [hq] using extMk_comp_ι_zero I q
  have htarget : J.extMk (e p) 1 rfl (hd p hp) =
      Abelian.Ext.mk₀ (e₀ q) := by
    have heq : e p = e₀ q ≫ J.ι.f 0 := by rw [← hq, hι]
    simpa only [heq] using extMk_comp_ι_zero J (e₀ q)
  rw [hsource, htarget]
  simp only [Submission.ExtRestriction.mapZero, AddMonoidHom.coe_comp,
    Function.comp_apply, AddEquiv.coe_toAddMonoidHom,
    Probe.ExtLift.addEquivZero_mkZero,
    Probe.ExtLift.addEquivZero_symm_eq_mkZero]

theorem extRestrictionMap_extMk
    (I : InjectiveResolution F) (J : InjectiveResolution G)
    (e₀ : (Submission.Cech.sheafCohomologyUnit (T := T) ⟶ F) →+
      (Submission.Cech.sheafCohomologyUnit (T := S) ⟶ G))
    (e : ∀ degree : ℕ,
      (Submission.Cech.sheafCohomologyUnit (T := T) ⟶
        I.cocomplex.X degree) →+
      (Submission.Cech.sheafCohomologyUnit (T := S) ⟶
        J.cocomplex.X degree))
    (e_naturality : ∀ {i j : ℕ}
      (p : Submission.Cech.sheafCohomologyUnit (T := T) ⟶
        I.cocomplex.X i),
      e i p ≫ J.cocomplex.d i j = e j (p ≫ I.cocomplex.d i j))
    (hzero : ∀ (p : Submission.Cech.sheafCohomologyUnit (T := T) ⟶
        I.cocomplex.X 0)
      (hp : p ≫ I.cocomplex.d 0 1 = 0),
      Submission.ExtRestriction.mapZero _ _ e₀ (I.extMk p 1 rfl hp) =
        J.extMk (e 0 p) 1 rfl (by rw [e_naturality, hp, map_zero]))
    (degree : ℕ)
    (p : Submission.Cech.sheafCohomologyUnit (T := T) ⟶
      I.cocomplex.X degree)
    (hp : p ≫ I.cocomplex.d degree (degree + 1) = 0) :
    Submission.ExtRestriction.map I J _ _ e₀ e e_naturality degree
        (I.extMk p (degree + 1) rfl hp) =
      J.extMk (e degree p) (degree + 1) rfl (by
        rw [e_naturality, hp, map_zero]) := by
  cases degree with
  | zero => simpa [Submission.ExtRestriction.map] using hzero p hp
  | succ k =>
      change Submission.ExtRestriction.positiveMap I J _ _ e e_naturality k
          (I.extMk p (k + 2) rfl hp) = _
      rw [Submission.ExtRestriction.positiveMap_extMk]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem crossSiteExtRestriction
    (I : InjectiveResolution F) (J : InjectiveResolution G)
    (g : Submission.Cech.sheafGlobalSectionsComplex I ⟶
      Submission.Cech.sheafGlobalSectionsComplex J)
    (e₀ : (Submission.Cech.sheafCohomologyUnit (T := T) ⟶ F) →+
      (Submission.Cech.sheafCohomologyUnit (T := S) ⟶ G))
    (e : ∀ degree : ℕ,
      (Submission.Cech.sheafCohomologyUnit (T := T) ⟶
        I.cocomplex.X degree) →+
      (Submission.Cech.sheafCohomologyUnit (T := S) ⟶
        J.cocomplex.X degree))
    (e_naturality : ∀ {i j : ℕ}
      (p : Submission.Cech.sheafCohomologyUnit (T := T) ⟶
        I.cocomplex.X i),
      e i p ≫ J.cocomplex.d i j = e j (p ≫ I.cocomplex.d i j))
    (hg : ∀ (degree : ℕ)
      (p : Submission.Cech.sheafCohomologyUnit (T := T) ⟶
        I.cocomplex.X degree), g.f degree p = e degree p)
    (hzero : ∀ (p : Submission.Cech.sheafCohomologyUnit (T := T) ⟶
        I.cocomplex.X 0)
      (hp : p ≫ I.cocomplex.d 0 1 = 0),
      Submission.ExtRestriction.mapZero _ _ e₀ (I.extMk p 1 rfl hp) =
        J.extMk (e 0 p) 1 rfl (by rw [e_naturality, hp, map_zero]))
    (degree : ℕ)
    (x : (Submission.Cech.sheafHomComplex I).homology (degree : ℤ)) :
    let hI := (CochainComplex.HomComplex.homologyAddEquiv
      ((CochainComplex.singleFunctor
        (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat) 0).obj
          (Submission.Cech.sheafCohomologyUnit (T := T)))
      I.cochainComplex (degree : ℤ)).trans
        I.extAddEquivCohomologyClass.symm
    let hJ := (CochainComplex.HomComplex.homologyAddEquiv
      ((CochainComplex.singleFunctor
        (Sheaf (Opens.grothendieckTopology S) AddCommGrpCat) 0).obj
          (Submission.Cech.sheafCohomologyUnit (T := S)))
      J.cochainComplex (degree : ℤ)).trans
        J.extAddEquivCohomologyClass.symm
    hJ (HomologicalComplex.homologyMap
        (crossSiteHomComplexMap I J g) (degree : ℤ) x) =
      Submission.ExtRestriction.map I J _ _ e₀ e e_naturality degree (hI x) := by
  dsimp
  let KI := (CochainComplex.singleFunctor
    (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat) 0).obj
      (Submission.Cech.sheafCohomologyUnit (T := T))
  let KJ := (CochainComplex.singleFunctor
    (Sheaf (Opens.grothendieckTopology S) AddCommGrpCat) 0).obj
      (Submission.Cech.sheafCohomologyUnit (T := S))
  let hI := CochainComplex.HomComplex.homologyAddEquiv
    KI I.cochainComplex (degree : ℤ)
  let hJ := CochainComplex.HomComplex.homologyAddEquiv
    KJ J.cochainComplex (degree : ℤ)
  let cI := I.extAddEquivCohomologyClass
    (X := Submission.Cech.sheafCohomologyUnit (T := T)) (n := degree)
  let cJ := J.extAddEquivCohomologyClass
    (X := Submission.Cech.sheafCohomologyUnit (T := S)) (n := degree)
  let α := cI.symm (hI x)
  obtain ⟨p, hp, hα⟩ := I.extMk_surjective α (degree + 1) rfl
  have hxClass : hI x = cI (I.extMk p (degree + 1) rfl hp) := by
    rw [hα]
    exact (cI.apply_symm_apply (hI x)).symm
  have hx : x = hI.symm (cI (I.extMk p (degree + 1) rfl hp)) := by
    apply hI.injective
    rw [hI.apply_symm_apply]
    exact hxClass
  rw [hx]
  change cJ.symm (hJ (HomologicalComplex.homologyMap
      (crossSiteHomComplexMap I J g) (degree : ℤ)
      (hI.symm (cI (I.extMk p (degree + 1) rfl hp))))) =
    Submission.ExtRestriction.map I J _ _ e₀ e e_naturality degree
      (cI.symm (hI (hI.symm (cI (I.extMk p (degree + 1) rfl hp)))))
  rw [hI.apply_symm_apply, cI.symm_apply_apply]
  rw [extRestrictionMap_extMk I J e₀ e e_naturality hzero]
  apply cJ.injective
  rw [cJ.apply_symm_apply]
  change _ = J.extEquivCohomologyClass
    (J.extMk (e degree p) (degree + 1) rfl (by
      rw [e_naturality, hp, map_zero]))
  rw [CategoryTheory.InjectiveResolution.extEquivCohomologyClass_extMk]
  rw [show I.extAddEquivCohomologyClass
      (I.extMk p (degree + 1) rfl hp) =
        I.extEquivCohomologyClass
          (I.extMk p (degree + 1) rfl hp) by rfl]
  rw [I.extEquivCohomologyClass_extMk]
  rw [crossSiteHomologyAddEquiv_naturality I J g degree]
  rw [hI.apply_symm_apply]
  let dI := CochainComplex.HomComplex.leftHomologyData
    KI I.cochainComplex (degree : ℤ)
  let dJ := CochainComplex.HomComplex.leftHomologyData
    KJ J.cochainComplex (degree : ℤ)
  let ψ := crossSiteHomComplexMap I J g
  let ψsc := (HomologicalComplex.shortComplexFunctor AddCommGrpCat
    (ComplexShape.up ℤ) (degree : ℤ)).map ψ
  have hzI : (p ≫ (I.cochainComplexXIso
      (degree : ℤ) degree rfl).inv) ≫
      I.cochainComplex.d (degree : ℤ) ((degree : ℤ) + 1) = 0 := by
    rw [I.cochainComplex_d (degree : ℤ) ((degree : ℤ) + 1)
      degree (degree + 1) rfl (by omega)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc, hp, zero_comp]
  have hzI' :
      (p ≫ (I.cochainComplexXIso (degree : ℤ) degree rfl).inv) ≫
        I.cochainComplex.d (degree : ℤ) ((degree : ℤ) + 1) = 0 := by
    rw [Category.assoc]
    exact hzI
  let zI := CochainComplex.HomComplex.Cocycle.fromSingleMk
    (p ≫ (I.cochainComplexXIso (degree : ℤ) degree rfl).inv)
    (zero_add (degree : ℤ)) ((degree : ℤ) + 1) rfl hzI'
  have hzJ : (e degree p ≫ (J.cochainComplexXIso
      (degree : ℤ) degree rfl).inv) ≫
      J.cochainComplex.d (degree : ℤ) ((degree : ℤ) + 1) = 0 := by
    rw [J.cochainComplex_d (degree : ℤ) ((degree : ℤ) + 1)
      degree (degree + 1) rfl (by omega)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc, e_naturality, hp, map_zero, zero_comp]
  have hzJ' :
      (e degree p ≫ (J.cochainComplexXIso
        (degree : ℤ) degree rfl).inv) ≫
        J.cochainComplex.d (degree : ℤ) ((degree : ℤ) + 1) = 0 := by
    rw [Category.assoc]
    exact hzJ
  let zJ := CochainComplex.HomComplex.Cocycle.fromSingleMk
    (e degree p ≫ (J.cochainComplexXIso
      (degree : ℤ) degree rfl).inv)
    (zero_add (degree : ℤ)) ((degree : ℤ) + 1) rfl hzJ'
  have hcycles : (ConcreteCategory.hom
      (ShortComplex.cyclesMap' ψsc dI dJ)) zI = zJ := by
    apply (AddCommGrpCat.mono_iff_injective dJ.i).mp inferInstance
    have hi := ConcreteCategory.congr_hom
      (ShortComplex.cyclesMap'_i ψsc dI dJ) zI
    have hmap : (ConcreteCategory.hom ψsc.τ₂)
        ((ConcreteCategory.hom dI.i) zI) =
        (ConcreteCategory.hom dJ.i) zJ := by
      change ψ.f (degree : ℤ) zI.1 = zJ.1
      change (crossSiteHomComplexMap I J g).f (degree : ℤ)
          (CochainComplex.HomComplex.Cochain.fromSingleMk
            (p ≫ (I.cochainComplexXIso
              (degree : ℤ) degree rfl).inv)
            (zero_add (degree : ℤ))) =
        CochainComplex.HomComplex.Cochain.fromSingleMk
          (e degree p ≫ (J.cochainComplexXIso
            (degree : ℤ) degree rfl).inv)
          (zero_add (degree : ℤ))
      rw [crossSiteHomComplexMap_f_fromSingleMk]
      rw [hg]
    exact hi.trans hmap
  have hπ := ConcreteCategory.congr_hom
    (ShortComplex.leftHomologyπ_naturality' ψsc dI dJ) zI
  calc
    _ = (ConcreteCategory.hom dJ.π)
        ((ConcreteCategory.hom (ShortComplex.cyclesMap' ψsc dI dJ)) zI) := hπ
    _ = (ConcreteCategory.hom dJ.π) zJ :=
      congrArg (ConcreteCategory.hom dJ.π) hcycles
    _ = _ := by rfl

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem crossSiteGlobalSectionsExtRestriction
    (I : InjectiveResolution F) (J : InjectiveResolution G)
    (g : Submission.Cech.sheafGlobalSectionsComplex I ⟶
      Submission.Cech.sheafGlobalSectionsComplex J)
    (e₀ : (Submission.Cech.sheafCohomologyUnit (T := T) ⟶ F) →+
      (Submission.Cech.sheafCohomologyUnit (T := S) ⟶ G))
    (e : ∀ degree : ℕ,
      (Submission.Cech.sheafCohomologyUnit (T := T) ⟶
        I.cocomplex.X degree) →+
      (Submission.Cech.sheafCohomologyUnit (T := S) ⟶
        J.cocomplex.X degree))
    (e_naturality : ∀ {i j : ℕ}
      (p : Submission.Cech.sheafCohomologyUnit (T := T) ⟶
        I.cocomplex.X i),
      e i p ≫ J.cocomplex.d i j = e j (p ≫ I.cocomplex.d i j))
    (hg : ∀ (degree : ℕ)
      (p : Submission.Cech.sheafCohomologyUnit (T := T) ⟶
        I.cocomplex.X degree), g.f degree p = e degree p)
    (hzero : ∀ (p : Submission.Cech.sheafCohomologyUnit (T := T) ⟶
        I.cocomplex.X 0)
      (hp : p ≫ I.cocomplex.d 0 1 = 0),
      Submission.ExtRestriction.mapZero _ _ e₀ (I.extMk p 1 rfl hp) =
        J.extMk (e 0 p) 1 rfl (by rw [e_naturality, hp, map_zero]))
    (degree : ℕ)
    (x : (Submission.Cech.sheafGlobalSectionsComplex I).homology degree) :
    Submission.globalSectionsHomologyAddEquivSheafHOfResolution J degree
        (HomologicalComplex.homologyMap g degree x) =
      Submission.ExtRestriction.map I J _ _ e₀ e e_naturality degree
        (Submission.globalSectionsHomologyAddEquivSheafHOfResolution
          I degree x) := by
  have hExtension :
      Submission.globalSectionsHomologyAddEquivExtendedOfResolution J degree
          (HomologicalComplex.homologyMap g degree x) =
        HomologicalComplex.homologyMap
          ((Submission.Cech.extendUpNat).map g) (degree : ℤ)
            (Submission.globalSectionsHomologyAddEquivExtendedOfResolution
              I degree x) := by
    let eI := Submission.Cech.extendUpNatHomologyIso
      (Submission.Cech.sheafGlobalSectionsComplex I) degree
    let eJ := Submission.Cech.extendUpNatHomologyIso
      (Submission.Cech.sheafGlobalSectionsComplex J) degree
    let sectionsMap := HomologicalComplex.homologyMap g degree
    let extendedMap := HomologicalComplex.homologyMap
      ((Submission.Cech.extendUpNat).map g) (degree : ℤ)
    have hForward : extendedMap ≫ eJ.hom = eI.hom ≫ sectionsMap :=
      Submission.Cech.extendUpNatHomologyIso_naturality g degree
    have hInverse : sectionsMap ≫ eJ.inv = eI.inv ≫ extendedMap := by
      apply eJ.comp_inv_eq.mpr
      calc
        sectionsMap = eI.inv ≫ (extendedMap ≫ eJ.hom) :=
          eI.eq_inv_comp.mpr hForward.symm
        _ = (eI.inv ≫ extendedMap) ≫ eJ.hom :=
          (Category.assoc _ _ _).symm
    change (ConcreteCategory.hom eJ.inv)
        ((ConcreteCategory.hom sectionsMap) x) =
      (ConcreteCategory.hom extendedMap)
        ((ConcreteCategory.hom eI.inv) x)
    calc
      _ = (ConcreteCategory.hom (sectionsMap ≫ eJ.inv)) x := rfl
      _ = (ConcreteCategory.hom (eI.inv ≫ extendedMap)) x :=
        congrArg (fun k => k x) hInverse
      _ = _ := rfl
  let y := Submission.globalSectionsHomologyAddEquivExtendedOfResolution
    I degree x
  have hHomComplex :
      Submission.extendedGlobalSectionsHomologyAddEquivHomComplexOfResolution
          J degree
          (HomologicalComplex.homologyMap
            ((Submission.Cech.extendUpNat).map g) (degree : ℤ) y) =
        HomologicalComplex.homologyMap
          (crossSiteHomComplexMap I J g) (degree : ℤ)
          (Submission.extendedGlobalSectionsHomologyAddEquivHomComplexOfResolution
            I degree y) := by
    let eI := Submission.Cech.globalSectionsComplexIsoHomComplex I
    let eJ := Submission.Cech.globalSectionsComplexIsoHomComplex J
    let extendedMap := HomologicalComplex.homologyMap
      ((Submission.Cech.extendUpNat).map g) (degree : ℤ)
    let homologyHomMap := HomologicalComplex.homologyMap
      (crossSiteHomComplexMap I J g) (degree : ℤ)
    have hChain : (Submission.Cech.extendUpNat).map g ≫ eJ.hom =
        eI.hom ≫ crossSiteHomComplexMap I J g := by
      simp [crossSiteHomComplexMap, eI, eJ]
    have hForward : extendedMap ≫
        HomologicalComplex.homologyMap eJ.hom (degree : ℤ) =
      HomologicalComplex.homologyMap eI.hom (degree : ℤ) ≫
        homologyHomMap := by
      calc
        _ = HomologicalComplex.homologyMap
            ((Submission.Cech.extendUpNat).map g ≫ eJ.hom) (degree : ℤ) :=
          (HomologicalComplex.homologyMap_comp _ _ (degree : ℤ)).symm
        _ = HomologicalComplex.homologyMap
            (eI.hom ≫ crossSiteHomComplexMap I J g) (degree : ℤ) :=
          congrArg (fun k => HomologicalComplex.homologyMap k (degree : ℤ))
            hChain
        _ = _ := HomologicalComplex.homologyMap_comp _ _ (degree : ℤ)
    change (ConcreteCategory.hom
        (HomologicalComplex.homologyMap eJ.hom (degree : ℤ)))
          ((ConcreteCategory.hom extendedMap) y) =
      (ConcreteCategory.hom homologyHomMap)
        ((ConcreteCategory.hom
          (HomologicalComplex.homologyMap eI.hom (degree : ℤ))) y)
    calc
      _ = (ConcreteCategory.hom
          (extendedMap ≫ HomologicalComplex.homologyMap
            eJ.hom (degree : ℤ))) y := rfl
      _ = (ConcreteCategory.hom
          (HomologicalComplex.homologyMap eI.hom (degree : ℤ) ≫
            homologyHomMap)) y := congrArg (fun k => k y) hForward
      _ = _ := rfl
  change Submission.homComplexHomologyAddEquivSheafHOfResolution J degree
      (Submission.extendedGlobalSectionsHomologyAddEquivHomComplexOfResolution
        J degree
        (Submission.globalSectionsHomologyAddEquivExtendedOfResolution J degree
          (HomologicalComplex.homologyMap g degree x))) = _
  rw [hExtension, hHomComplex]
  exact crossSiteExtRestriction I J g e₀ e e_naturality hg hzero degree _

end CrossSite

noncomputable def localizationHomComplexMap
    (r : R) (F : Sheaf (Opens.grothendieckTopology (scheme R N))
      AddCommGrpCat) :
    Submission.Cech.sheafHomComplex (injectiveResolution F) ⟶
      Submission.Cech.sheafHomComplex
        (Probe.ExtLift.mapInjectiveResolution'
          (localizationSheafRestrictionFunctor R N r)
            (injectiveResolution F)) :=
  crossSiteHomComplexMap (injectiveResolution F)
    (Probe.ExtLift.mapInjectiveResolution'
      (localizationSheafRestrictionFunctor R N r) (injectiveResolution F))
    (localizationGlobalSectionsComplexMap R N r F)

lemma localizationGlobalSectionsExtMap_ι
    (r : R) (F : Sheaf (Opens.grothendieckTopology (scheme R N))
      AddCommGrpCat)
    (q : Submission.Cech.sheafCohomologyUnit (T := scheme R N) ⟶ F) :
    localizationGlobalSectionsExtMap R N r F 0
        (q ≫ (injectiveResolution F).ι.f 0) =
      localizationGlobalSectionsExtMapZero R N r F q ≫
        (Probe.ExtLift.mapInjectiveResolution'
          (localizationSheafRestrictionFunctor R N r)
            (injectiveResolution F)).ι.f 0 := by
  have h := ConcreteCategory.congr_hom
    (localizationSheafRestrictionGlobalSectionsMap_naturality R N r
      ((injectiveResolution F).ι.f 0)) q
  exact h.symm

lemma localizationGlobalSectionsExtMap_hzero
    (r : R) (F : Sheaf (Opens.grothendieckTopology (scheme R N))
      AddCommGrpCat)
    (p : Submission.Cech.sheafCohomologyUnit (T := scheme R N) ⟶
      (injectiveResolution F).cocomplex.X 0)
    (hp : p ≫ (injectiveResolution F).cocomplex.d 0 1 = 0) :
    Submission.ExtRestriction.mapZero _ _
        (localizationGlobalSectionsExtMapZero R N r F)
        ((injectiveResolution F).extMk p 1 rfl hp) =
      (Probe.ExtLift.mapInjectiveResolution'
        (localizationSheafRestrictionFunctor R N r)
          (injectiveResolution F)).extMk
        (localizationGlobalSectionsExtMap R N r F 0 p) 1 rfl (by
          rw [localizationGlobalSectionsExtMap_naturality, hp, map_zero]) := by
  let I := injectiveResolution F
  let J := Probe.ExtLift.mapInjectiveResolution'
    (localizationSheafRestrictionFunctor R N r) I
  apply extRestrictionMapZero_extMk I J
    (localizationGlobalSectionsExtMapZero R N r F)
    (localizationGlobalSectionsExtMap R N r F 0)
  · exact localizationGlobalSectionsExtMap_ι R N r F

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem localizationGlobalSectionsExtMap_eq_homology
    (r : R) (F : Sheaf (Opens.grothendieckTopology (scheme R N))
      AddCommGrpCat) (degree : ℕ)
    (x : (Submission.Cech.sheafGlobalSectionsComplex
      (injectiveResolution F)).homology degree) :
    Submission.globalSectionsHomologyAddEquivSheafHOfResolution
        (Probe.ExtLift.mapInjectiveResolution'
          (localizationSheafRestrictionFunctor R N r)
            (injectiveResolution F)) degree
        (HomologicalComplex.homologyMap
          (localizationGlobalSectionsComplexMap R N r F) degree x) =
      Submission.ExtRestriction.map (injectiveResolution F)
        (Probe.ExtLift.mapInjectiveResolution'
          (localizationSheafRestrictionFunctor R N r)
            (injectiveResolution F)) _ _
        (localizationGlobalSectionsExtMapZero R N r F)
        (localizationGlobalSectionsExtMap R N r F)
        (localizationGlobalSectionsExtMap_naturality R N r F) degree
        (Submission.globalSectionsHomologyAddEquivSheafHOfResolution
          (injectiveResolution F) degree x) := by
  exact crossSiteGlobalSectionsExtRestriction (injectiveResolution F)
    (Probe.ExtLift.mapInjectiveResolution'
      (localizationSheafRestrictionFunctor R N r) (injectiveResolution F))
    (localizationGlobalSectionsComplexMap R N r F)
    (localizationGlobalSectionsExtMapZero R N r F)
    (localizationGlobalSectionsExtMap R N r F)
    (localizationGlobalSectionsExtMap_naturality R N r F)
    (localizationGlobalSectionsComplexMap_f_apply R N r F)
    (localizationGlobalSectionsExtMap_hzero R N r F) degree x

theorem localizationGlobalSectionsExtAddHom_eq_homology
    (r : R) (F : Sheaf (Opens.grothendieckTopology (scheme R N))
      AddCommGrpCat) (degree : ℕ)
    (x : (Submission.Cech.sheafGlobalSectionsComplex
      (injectiveResolution F)).homology degree) :
    Submission.globalSectionsHomologyAddEquivSheafHOfResolution
        (Probe.ExtLift.mapInjectiveResolution'
          (localizationSheafRestrictionFunctor R N r)
            (injectiveResolution F)) degree
        (HomologicalComplex.homologyMap
          (localizationGlobalSectionsComplexMap R N r F) degree x) =
      localizationGlobalSectionsExtAddHom R N r F degree
        (Submission.globalSectionsHomologyAddEquivSheafHOfResolution
          (injectiveResolution F) degree x) := by
  exact localizationGlobalSectionsExtMap_eq_homology R N r F degree x

lemma globalSectionsHomologyAddEquivSheafH_eq_ofResolution
    {X : Scheme.{0}} (M : X.Modules) (degree : ℕ) :
    globalSectionsHomologyAddEquivSheafH M degree =
      Submission.globalSectionsHomologyAddEquivSheafHOfResolution
        (injectiveResolution M.sheaf) degree := by
  rfl

lemma localizationTwistSourceResolution_eq
    (d : ℤ) :
    localizationTwistSourceResolution R N d =
      injectiveResolution (twist R N d).sheaf := by
  rfl

lemma localizationTwistRestrictedGlobalSectionsComplexMap_eq
    (r : R) (d : ℤ) :
    localizationTwistRestrictedGlobalSectionsComplexMap R N r d =
      localizationGlobalSectionsComplexMap R N r (twist R N d).sheaf := by
  rfl

lemma localizationTwistMappedResolution_eq
    (r : R) (d : ℤ) :
    localizationTwistMappedResolution R N r d =
      Probe.ExtLift.mapInjectiveResolution'
        (localizationSheafRestrictionFunctor R N r)
          (injectiveResolution (twist R N d).sheaf) := by
  rfl

lemma localizationTwistRestrictionViaGlobalSectionsAddHom_apply_raw
    (r : R) (d : ℤ) (degree : ℕ)
    (x : (twist R N d).sheaf.H degree) :
    localizationTwistRestrictionViaGlobalSectionsAddHom R N r d degree x =
      Submission.globalSectionsHomologyAddEquivSheafHOfResolution
        (localizationTwistMappedResolution R N r d) degree
        (HomologicalComplex.homologyMap
          (localizationTwistRestrictedGlobalSectionsComplexMap R N r d)
          degree
          ((globalSectionsHomologyAddEquivSheafH
            (twist R N d) degree).symm x)) := by
  rfl

lemma localizationTwistGlobalSectionsExtMap_hzero
    (r : R) (d : ℤ)
    (p : Submission.Cech.sheafCohomologyUnit (T := scheme R N) ⟶
      (localizationTwistSourceResolution R N d).cocomplex.X 0)
    (hp : p ≫ (localizationTwistSourceResolution R N d).cocomplex.d 0 1 = 0) :
    Submission.ExtRestriction.mapZero _ _
        (localizationGlobalSectionsExtMapZero R N r (twist R N d).sheaf)
        ((localizationTwistSourceResolution R N d).extMk p 1 rfl hp) =
      (localizationTwistMappedResolution R N r d).extMk
        (localizationGlobalSectionsExtMap R N r
          (twist R N d).sheaf 0 p) 1 rfl (by
            have hp' : p ≫ (injectiveResolution
                (twist R N d).sheaf).cocomplex.d 0 1 = 0 := hp
            have h : localizationGlobalSectionsExtMap R N r
                (twist R N d).sheaf 0 p ≫
                (Probe.ExtLift.mapInjectiveResolution'
                  (localizationSheafRestrictionFunctor R N r)
                    (injectiveResolution
                      (twist R N d).sheaf)).cocomplex.d 0 1 = 0 := by
              calc
                _ = localizationGlobalSectionsExtMap R N r
                    (twist R N d).sheaf 1
                    (p ≫ (injectiveResolution
                      (twist R N d).sheaf).cocomplex.d 0 1) :=
                  localizationGlobalSectionsExtMap_naturality R N r
                    (twist R N d).sheaf p
                _ = localizationGlobalSectionsExtMap R N r
                    (twist R N d).sheaf 1 0 :=
                  congrArg (localizationGlobalSectionsExtMap R N r
                    (twist R N d).sheaf 1) hp'
                _ = 0 := map_zero _
            exact h) := by
  exact localizationGlobalSectionsExtMap_hzero R N r
    (twist R N d).sheaf p hp

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem localizationTwistGlobalSectionsExtMap_eq_homology
    (r : R) (d : ℤ) (degree : ℕ)
    (x : (Submission.Cech.sheafGlobalSectionsComplex
      (localizationTwistSourceResolution R N d)).homology degree) :
    Submission.globalSectionsHomologyAddEquivSheafHOfResolution
        (localizationTwistMappedResolution R N r d) degree
        (HomologicalComplex.homologyMap
          (localizationTwistRestrictedGlobalSectionsComplexMap R N r d)
          degree x) =
      Submission.ExtRestriction.map
        (localizationTwistSourceResolution R N d)
        (localizationTwistMappedResolution R N r d) _ _
        (localizationGlobalSectionsExtMapZero R N r (twist R N d).sheaf)
        (localizationGlobalSectionsExtMap R N r (twist R N d).sheaf)
        (localizationGlobalSectionsExtMap_naturality R N r
          (twist R N d).sheaf) degree
        (Submission.globalSectionsHomologyAddEquivSheafHOfResolution
          (localizationTwistSourceResolution R N d) degree x) := by
  exact crossSiteGlobalSectionsExtRestriction
    (localizationTwistSourceResolution R N d)
    (localizationTwistMappedResolution R N r d)
    (localizationTwistRestrictedGlobalSectionsComplexMap R N r d)
    (localizationGlobalSectionsExtMapZero R N r (twist R N d).sheaf)
    (localizationGlobalSectionsExtMap R N r (twist R N d).sheaf)
    (localizationGlobalSectionsExtMap_naturality R N r (twist R N d).sheaf)
    (fun _ _ => rfl)
    (localizationTwistGlobalSectionsExtMap_hzero R N r d) degree x

lemma globalSectionsHomologyAddEquivSheafH_eq_twistSource
    (d : ℤ) (degree : ℕ) :
    globalSectionsHomologyAddEquivSheafH (twist R N d) degree =
      Submission.globalSectionsHomologyAddEquivSheafHOfResolution
        (localizationTwistSourceResolution R N d) degree := by
  rfl

lemma localizationTwistExtMap_eq
    (r : R) (d : ℤ) (degree : ℕ)
    (x : (twist R N d).sheaf.H degree) :
    Submission.ExtRestriction.map
        (localizationTwistSourceResolution R N d)
        (localizationTwistMappedResolution R N r d) _ _
        (localizationGlobalSectionsExtMapZero R N r (twist R N d).sheaf)
        (localizationGlobalSectionsExtMap R N r (twist R N d).sheaf)
        (localizationGlobalSectionsExtMap_naturality R N r
          (twist R N d).sheaf) degree x =
      localizationGlobalSectionsExtAddHom R N r
        (twist R N d).sheaf degree x := by
  rfl

theorem localizationTwistGlobalSectionsExtAddHom_eq_homology
    (r : R) (d : ℤ) (degree : ℕ)
    (x : (Submission.Cech.sheafGlobalSectionsComplex
      (localizationTwistSourceResolution R N d)).homology degree) :
    Submission.globalSectionsHomologyAddEquivSheafHOfResolution
        (localizationTwistMappedResolution R N r d) degree
        (HomologicalComplex.homologyMap
          (localizationTwistRestrictedGlobalSectionsComplexMap R N r d)
          degree x) =
      localizationGlobalSectionsExtAddHom R N r
        (twist R N d).sheaf degree
        (globalSectionsHomologyAddEquivSheafH
          (twist R N d) degree x) := by
  rw [globalSectionsHomologyAddEquivSheafH_eq_twistSource]
  rw [← localizationTwistExtMap_eq]
  exact localizationTwistGlobalSectionsExtMap_eq_homology R N r d degree x

theorem localizationTwistRestrictionViaGlobalSectionsAddHom_eq_ext
    (r : R) (d : ℤ) (degree : ℕ) :
    localizationTwistRestrictionViaGlobalSectionsAddHom R N r d degree =
      localizationGlobalSectionsExtAddHom R N r
        (twist R N d).sheaf degree := by
  ext x
  rw [localizationTwistRestrictionViaGlobalSectionsAddHom_apply_raw]
  simpa only [AddEquiv.apply_symm_apply] using
    localizationTwistGlobalSectionsExtAddHom_eq_homology R N r d degree
      ((globalSectionsHomologyAddEquivSheafH
        (twist R N d) degree).symm x)

lemma topSheafHomAddEquiv_eval
    {X Y : TopCat.{0}} (H : X ≅ Y)
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat)
    (a : (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat).obj
      (AddCommGrpCat.of (ULift.{0} ℤ)) ⟶ F) :
    Probe.constantAddEquivEval (Opens.grothendieckTopology Y)
        ((Submission.AffineAcyclicity.topSheafEquiv H).functor.obj F)
        isTerminalTop
        (Submission.AffineAcyclicity.topSheafHomAddEquiv H F a) =
      Submission.AffineAcyclicity.topSheafValueAddEquiv H F
        (Probe.constantAddEquivEval (Opens.grothendieckTopology X)
          F isTerminalTop a) := by
  dsimp [Submission.AffineAcyclicity.topSheafHomAddEquiv]
  exact (Probe.constantAddEquivEval (Opens.grothendieckTopology Y)
    ((Submission.AffineAcyclicity.topSheafEquiv H).functor.obj F)
      isTerminalTop).apply_symm_apply _

lemma openImmersionHomAddEquiv_eval
    {T : Type} [TopologicalSpace T] (U : Opens T)
    (F : Sheaf ((Opens.grothendieckTopology T).over U) AddCommGrpCat)
    (a : (constantSheaf ((Opens.grothendieckTopology T).over U)
      AddCommGrpCat).obj (AddCommGrpCat.of (ULift.{0} ℤ)) ⟶ F) :
    Probe.constantAddEquivEval (Opens.grothendieckTopology U)
        (U.sheafEquivOver.functor.obj F)
        (Submission.AffineAcyclicity.openImmersionImageTerminalIsTerminal U)
        (Submission.AffineAcyclicity.openImmersionHomAddEquiv U F a) =
      Submission.AffineAcyclicity.openImmersionValueAddEquiv U F
        (Probe.constantAddEquivEval
          ((Opens.grothendieckTopology T).over U) F
          (Submission.AffineAcyclicity.openImmersionTerminalIsTerminal U) a) := by
  dsimp [Submission.AffineAcyclicity.openImmersionHomAddEquiv]
  exact (Probe.constantAddEquivEval (Opens.grothendieckTopology U)
    (U.sheafEquivOver.functor.obj F)
      (Submission.AffineAcyclicity.openImmersionImageTerminalIsTerminal U)
        ).apply_symm_apply _

lemma topSheafHomAddEquiv_symm_eval
    {X Y : TopCat.{0}} (H : X ≅ Y)
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat)
    (b : (constantSheaf (Opens.grothendieckTopology Y) AddCommGrpCat).obj
      (AddCommGrpCat.of (ULift.{0} ℤ)) ⟶
        (Submission.AffineAcyclicity.topSheafEquiv H).functor.obj F) :
    Probe.constantAddEquivEval (Opens.grothendieckTopology X) F
        isTerminalTop
        ((Submission.AffineAcyclicity.topSheafHomAddEquiv H F).symm b) =
      (Submission.AffineAcyclicity.topSheafValueAddEquiv H F).symm
        (Probe.constantAddEquivEval (Opens.grothendieckTopology Y)
          ((Submission.AffineAcyclicity.topSheafEquiv H).functor.obj F)
          isTerminalTop b) := by
  dsimp [Submission.AffineAcyclicity.topSheafHomAddEquiv]
  exact (Probe.constantAddEquivEval (Opens.grothendieckTopology X)
    F isTerminalTop).apply_symm_apply _

lemma openImmersionHomAddEquiv_symm_eval
    {T : Type} [TopologicalSpace T] (U : Opens T)
    (F : Sheaf ((Opens.grothendieckTopology T).over U) AddCommGrpCat)
    (b : (constantSheaf (Opens.grothendieckTopology U) AddCommGrpCat).obj
      (AddCommGrpCat.of (ULift.{0} ℤ)) ⟶
        U.sheafEquivOver.functor.obj F) :
    Probe.constantAddEquivEval
        ((Opens.grothendieckTopology T).over U) F
        (Submission.AffineAcyclicity.openImmersionTerminalIsTerminal U)
        ((Submission.AffineAcyclicity.openImmersionHomAddEquiv U F).symm b) =
      (Submission.AffineAcyclicity.openImmersionValueAddEquiv U F).symm
        (Probe.constantAddEquivEval (Opens.grothendieckTopology U)
          (U.sheafEquivOver.functor.obj F)
          (Submission.AffineAcyclicity.openImmersionImageTerminalIsTerminal U)
          b) := by
  dsimp [Submission.AffineAcyclicity.openImmersionHomAddEquiv]
  exact (Probe.constantAddEquivEval
    ((Opens.grothendieckTopology T).over U) F
      (Submission.AffineAcyclicity.openImmersionTerminalIsTerminal U)
        ).apply_symm_apply _

lemma openImmersionHomAddEquiv_symm_eval_mkId
    {T : Type} [TopologicalSpace T] (U : Opens T)
    (F : Sheaf ((Opens.grothendieckTopology T).over U) AddCommGrpCat)
    (b : (constantSheaf (Opens.grothendieckTopology U) AddCommGrpCat).obj
      (AddCommGrpCat.of (ULift.{0} ℤ)) ⟶
        U.sheafEquivOver.functor.obj F) :
    Probe.constantAddEquivEval
        ((Opens.grothendieckTopology T).over U) F
        (Over.mkIdTerminal (X := U))
        ((Submission.AffineAcyclicity.openImmersionHomAddEquiv U F).symm b) =
      (Submission.AffineAcyclicity.openImmersionValueAddEquiv U F).symm
        (Probe.constantAddEquivEval (Opens.grothendieckTopology U)
          (U.sheafEquivOver.functor.obj F)
          (Submission.AffineAcyclicity.openImmersionImageTerminalIsTerminal U)
          b) := by
  change Probe.constantAddEquivEval
      ((Opens.grothendieckTopology T).over U) F
      (Submission.AffineAcyclicity.openImmersionTerminalIsTerminal U)
      ((Submission.AffineAcyclicity.openImmersionHomAddEquiv U F).symm b) = _
  exact openImmersionHomAddEquiv_symm_eval U F b

lemma openImmersionImageTerminal_eq_top
    {T : Type} [TopologicalSpace T] (U : Opens T) :
    Submission.AffineAcyclicity.openImmersionImageTerminal U = ⊤ := by
  apply Opens.ext
  ext x
  simp [Submission.AffineAcyclicity.openImmersionImageTerminal,
    Submission.AffineAcyclicity.openImmersionTerminal,
    Opens.overEquivalence]

set_option backward.isDefEq.respectTransparency false in
lemma terminalTopOverHom_eval
    (Y : Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat)
    (p : Submission.Cech.sheafCohomologyUnit (T := scheme R N) ⟶ Y) :
    Probe.constantAddEquivEval
        ((Opens.grothendieckTopology (scheme R N)).over ⊤) (Y.over ⊤)
        (Over.mkIdTerminal (X := (⊤ : (scheme R N).Opens)))
        (Probe.hPrimeHomAddEquivOver
          (Opens.grothendieckTopology (scheme R N)) Y ⊤
          ((Submission.SheafCohomology.terminalFreeSheafIso
            (Opens.grothendieckTopology (scheme R N))
              isTerminalTop).hom ≫ p)) =
      Submission.Cech.homEquivSections Y p := by
  calc
    _ = Probe.sheafifiedFreeYonedaAddEquiv
        (Opens.grothendieckTopology (scheme R N)) Y ⊤
        ((Submission.SheafCohomology.terminalFreeSheafIso
          (Opens.grothendieckTopology (scheme R N))
            isTerminalTop).hom ≫ p) := by
      exact (Probe.constantAddEquivEval
        ((Opens.grothendieckTopology (scheme R N)).over ⊤) (Y.over ⊤)
        (Over.mkIdTerminal (X := (⊤ : (scheme R N).Opens)))).apply_symm_apply _
    _ = _ := by
      let J := Opens.grothendieckTopology (scheme R N)
      let A := yoneda.obj (⊤ : (scheme R N).Opens) ⋙ AddCommGrpCat.free
      let B := (Functor.const ((scheme R N).Opens)ᵒᵖ).obj
        (AddCommGrpCat.of (ULift ℤ))
      let e := Submission.SheafCohomology.terminalFreePresheafIso
        (C := (scheme R N).Opens) isTerminalTop
      let q := ((sheafificationAdjunction J AddCommGrpCat).homAddEquiv
        B Y) p
      change Probe.freeYonedaAddEquiv Y.obj ⊤
          (((sheafificationAdjunction J AddCommGrpCat).homAddEquiv A Y)
            ((presheafToSheaf J AddCommGrpCat).map e.hom ≫ p)) = _
      rw [show ((sheafificationAdjunction J AddCommGrpCat).homAddEquiv A Y)
            ((presheafToSheaf J AddCommGrpCat).map e.hom ≫ p) =
          e.hom ≫ q by
        exact (sheafificationAdjunction J AddCommGrpCat
          ).homEquiv_naturality_left e.hom p]
      change Probe.freeYonedaAddEquiv Y.obj ⊤ (e.hom ≫ q) =
        AddCommGrpCat.uliftZMultiplesAddEquiv _
          (((constantPresheafAdj AddCommGrpCat isTerminalTop).homAddEquiv
            (AddCommGrpCat.of (ULift ℤ)) Y.obj) q)
      dsimp [Probe.freeYonedaAddEquiv, e,
        Submission.SheafCohomology.terminalFreePresheafIso,
        Submission.SheafCohomology.freeUniqueAddEquiv,
        constantPresheafAdj, AddCommGrpCat.uliftZMultiplesAddEquiv]
      change q.app (.op ⊤)
          ((Submission.SheafCohomology.terminalFreePresheafIso
            (C := (scheme R N).Opens) isTerminalTop).hom.app (.op ⊤)
              (FreeAbelianGroup.of (𝟙 ⊤))) =
        q.app (.op ⊤) ⟨1⟩
      congr 1
      apply ULift.ext
      simp [Submission.SheafCohomology.terminalFreePresheafIso,
        Submission.SheafCohomology.freeUniqueAddEquiv,
        FreeAbelianGroup.equivFinsupp,
        Subsingleton.elim (default : (⊤ : (scheme R N).Opens) ⟶ ⊤) (𝟙 ⊤)]
      rfl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma localizationGlobalSectionsExtMap_transport_eq_restriction
    (r : R)
    (Y : Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat)
    (p : Submission.Cech.sheafCohomologyUnit (T := scheme R N) ⟶ Y) :
    (Submission.AffineAcyclicity.openImmersionHomAddEquiv
      (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)
      (Y.over (toSpec R N ⁻¹ᵁ basePrincipalOpen R r))).symm
      ((Submission.AffineAcyclicity.topSheafHomAddEquiv
        (Scheme.forgetToTop.mapIso
          (localizationProjIsoPrincipalOpen R N r).symm)
        ((toSpec R N ⁻¹ᵁ basePrincipalOpen R r).sheafRestrict.obj Y)).symm
          (localizationGlobalSectionsExtMapZero R N r Y p)) =
      Submission.CohomologyRestriction.restrictionHomAddHom
        (homOfLE le_top) Y
        (Probe.hPrimeHomAddEquivOver
          (Opens.grothendieckTopology (scheme R N)) Y ⊤
          ((Submission.SheafCohomology.terminalFreeSheafIso
            (Opens.grothendieckTopology (scheme R N))
              isTerminalTop).hom ≫ p)) := by
  let U := toSpec R N ⁻¹ᵁ basePrincipalOpen R r
  let e := localizationProjIsoPrincipalOpen R N r
  let H := Scheme.forgetToTop.mapIso e.symm
  apply (Probe.constantAddEquivEval
    ((Opens.grothendieckTopology (scheme R N)).over U) (Y.over U)
    (Over.mkIdTerminal (X := U))).injective
  rw [Submission.CohomologyRestriction.restrictionHomAddHom_eval]
  rw [openImmersionHomAddEquiv_symm_eval_mkId]
  rw [Submission.Probe.constantAddEquivEval_terminal_change
    (J := _) (F := _)
    (hT := isTerminalTop)
    (hT' := Submission.AffineAcyclicity.openImmersionImageTerminalIsTerminal U)]
  rw [localizationTopSheafHomAddEquiv_symm_eval]
  rw [terminalTopOverHom_eval]
  have hleft := ConcreteCategory.congr_hom
    (localizationSheafRestrictionGlobalSectionsMap_comp_homEquivSections
      R N r Y) p
  change Probe.constantAddEquivEval
      (Opens.grothendieckTopology (scheme (Localization.Away r) N))
      ((localizationSheafRestrictionFunctor R N r).obj Y) isTerminalTop
      (localizationSheafRestrictionGlobalSectionsMap R N r Y p) = _ at hleft
  have hzero : localizationGlobalSectionsExtMapZero R N r Y p =
      localizationSheafRestrictionGlobalSectionsMap R N r Y p := rfl
  rw [hzero, hleft]
  let x := Submission.Cech.homEquivSections Y p
  let topMap := ((toSpec R N ⁻¹ᵁ basePrincipalOpen R r).sheafRestrict.obj Y).obj.map
    (eqToHom (Opens.map_top
      (Scheme.forgetToTop.mapIso
        (localizationProjIsoPrincipalOpen R N r).symm).hom)).op
  let openMap := (Y.over U).obj.map
    ((Opens.overEquivalence U).unitIso.app
      (Submission.AffineAcyclicity.openImmersionTerminal U)).inv.op
  change ConcreteCategory.hom
      (Y.obj.map (homOfLE (show localizationProjMap R N r ''ᵁ
        (⊤ : (scheme (Localization.Away r) N).Opens) ≤ ⊤ from le_top)).op ≫
        (localizationSheafRestrictionSectionsIso R N r Y ⊤).inv ≫
        (asIso topMap).inv ≫
        ((U.sheafEquivOver.functor.obj (Y.over U)).obj.map
          (isTerminalTop.from
            (Submission.AffineAcyclicity.openImmersionImageTerminal U)).op) ≫
        (asIso openMap).inv) x =
      ConcreteCategory.hom (Y.obj.map (homOfLE le_top).op) x
  rw [localizationSheafRestrictionSectionsIso_inv_eq]
  dsimp only [topMap, openMap]
  rw [asIso_inv, ← Functor.map_inv]
  rw [asIso_inv, ← Functor.map_inv]
  simp only [Functor.mapIso_inv]
  erw [TopologicalSpace.Opens.sheafRestrict_obj_obj_map]
  rw [show ((U.sheafEquivOver.functor.obj (Y.over U)).obj.map
      (isTerminalTop.from
        (Submission.AffineAcyclicity.openImmersionImageTerminal U)).op) =
    ((U.sheafRestrict.obj Y).obj.map
      (isTerminalTop.from
        (Submission.AffineAcyclicity.openImmersionImageTerminal U)).op) from rfl]
  rw [TopologicalSpace.Opens.sheafRestrict_obj_obj_map U Y
    (isTerminalTop.from
      (Submission.AffineAcyclicity.openImmersionImageTerminal U)).op]
  rw [show (Y.over U).obj.map
      (inv ((Opens.overEquivalence U).unitIso.app
        (Submission.AffineAcyclicity.openImmersionTerminal U)).inv.op) =
    Y.obj.map ((Over.forget U).map
      (inv ((Opens.overEquivalence U).unitIso.app
        (Submission.AffineAcyclicity.openImmersionTerminal U)).inv.op).unop).op from rfl]
  apply ConcreteCategory.congr_hom
  simp only [← Functor.map_comp]
  congr 1

end

end Submission.ProjectiveSpace
