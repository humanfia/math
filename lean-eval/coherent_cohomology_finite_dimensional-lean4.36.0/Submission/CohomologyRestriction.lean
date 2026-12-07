import Submission.ExtRestriction
import Submission.OpenRestriction
import Submission.SheafCohomologyComparisons

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open CategoryTheory.Abelian

namespace Submission.CohomologyRestriction

set_option backward.isDefEq.respectTransparency.types false

universe u

noncomputable section

set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

variable {T : Type u} [TopologicalSpace T]

abbrev J := Opens.grothendieckTopology T

noncomputable def sourceHom {U V : Opens T} (k : V ⟶ U) :
    (presheafToSheaf J AddCommGrpCat.{u}).obj
        (yoneda.obj V ⋙ AddCommGrpCat.free.{u}) ⟶
      (presheafToSheaf J AddCommGrpCat.{u}).obj
        (yoneda.obj U ⋙ AddCommGrpCat.free.{u}) :=
  (yoneda ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free.{u} ⋙
    presheafToSheaf J AddCommGrpCat.{u}).map k

theorem freeYonedaAddEquiv_sourceHom {U V : Opens T} (k : V ⟶ U)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u})
    (a : yoneda.obj U ⋙ AddCommGrpCat.free.{u} ⟶ P) :
    Probe.freeYonedaAddEquiv P V
        (Functor.whiskerRight (yoneda.map k) AddCommGrpCat.free.{u} ≫ a) =
      P.map k.op (Probe.freeYonedaAddEquiv P U a) := by
  let adj := (AddCommGrpCat.adj).whiskerRight (Opens T)ᵒᵖ
  change yonedaEquiv (adj.homEquiv (yoneda.obj V) P
      (Functor.whiskerRight (yoneda.map k) AddCommGrpCat.free.{u} ≫ a)) = _
  rw [show adj.homEquiv (yoneda.obj V) P
      (Functor.whiskerRight (yoneda.map k) AddCommGrpCat.free.{u} ≫ a) =
        yoneda.map k ≫ adj.homEquiv (yoneda.obj U) P a by
    exact adj.homEquiv_naturality_left (yoneda.map k) a]
  exact (yonedaEquiv_naturality _ _).symm

theorem sheafifiedFreeYonedaAddEquiv_sourceHom {U V : Opens T} (k : V ⟶ U)
    (F : Sheaf J AddCommGrpCat.{u})
    (a : (presheafToSheaf J AddCommGrpCat.{u}).obj
      (yoneda.obj U ⋙ AddCommGrpCat.free.{u}) ⟶ F) :
    Probe.sheafifiedFreeYonedaAddEquiv J F V (sourceHom k ≫ a) =
      F.obj.map k.op (Probe.sheafifiedFreeYonedaAddEquiv J F U a) := by
  let f : (yoneda.obj V ⋙ AddCommGrpCat.free.{u}) ⟶
      (yoneda.obj U ⋙ AddCommGrpCat.free.{u}) :=
    Functor.whiskerRight (yoneda.map k) AddCommGrpCat.free.{u}
  let adj := sheafificationAdjunction (Opens.grothendieckTopology T) AddCommGrpCat.{u}
  change Probe.freeYonedaAddEquiv F.obj V
      (adj.homAddEquiv _ F ((presheafToSheaf J AddCommGrpCat.{u}).map f ≫ a)) = _
  rw [show adj.homAddEquiv _ F
      ((presheafToSheaf J AddCommGrpCat.{u}).map f ≫ a) =
        f ≫ adj.homAddEquiv _ F a by
    exact adj.homEquiv_naturality_left f a]
  exact freeYonedaAddEquiv_sourceHom k F.obj (adj.homAddEquiv _ F a)

theorem cohomologyPresheaf_map_eq {U V : Opens T} (k : V ⟶ U)
    (F : Sheaf J AddCommGrpCat.{u}) (n : ℕ) (x : F.H' n U) :
    (F.cohomologyPresheaf n).map k.op x =
      (Ext.mk₀ (sourceHom k)).comp x (zero_add n) := by
  rfl

noncomputable def restrictionHomAddHom {U V : Opens T} (k : V ⟶ U)
    (F : Sheaf J AddCommGrpCat.{u}) :
    (((constantSheaf (J.over U) AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift.{u} ℤ))) ⟶ F.over U) →+
      (((constantSheaf (J.over V) AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift.{u} ℤ))) ⟶ F.over V) where
  toFun p := Probe.hPrimeHomAddEquivOver J F V
    (sourceHom k ≫ (Probe.hPrimeHomAddEquivOver J F U).symm p)
  map_zero' := by simp
  map_add' p q := by simp

theorem restrictionHomAddHom_eval {U V : Opens T} (k : V ⟶ U)
    (F : Sheaf J AddCommGrpCat.{u})
    (p : (constantSheaf (J.over U) AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶ F.over U) :
    Probe.constantAddEquivEval (J.over V) (F.over V)
        (Over.mkIdTerminal (X := V)) (restrictionHomAddHom k F p) =
      F.obj.map k.op
        (Probe.constantAddEquivEval (J.over U) (F.over U)
          (Over.mkIdTerminal (X := U)) p) := by
  let evU := Probe.constantAddEquivEval (J.over U) (F.over U)
    (Over.mkIdTerminal (X := U))
  let evV := Probe.constantAddEquivEval (J.over V) (F.over V)
    (Over.mkIdTerminal (X := V))
  let shU := Probe.sheafifiedFreeYonedaAddEquiv J F U
  let shV := Probe.sheafifiedFreeYonedaAddEquiv J F V
  change evV (restrictionHomAddHom k F p) = F.obj.map k.op (evU p)
  rw [show evV (restrictionHomAddHom k F p) =
      shV (sourceHom k ≫ (Probe.hPrimeHomAddEquivOver J F U).symm p) by
    exact evV.apply_symm_apply _]
  rw [sheafifiedFreeYonedaAddEquiv_sourceHom]
  rw [show shU ((Probe.hPrimeHomAddEquivOver J F U).symm p) = evU p by
    exact shU.apply_symm_apply _]

theorem restrictionHomAddHom_naturality {U V : Opens T} (k : V ⟶ U)
    {F G : Sheaf J AddCommGrpCat.{u}} (p :
      (constantSheaf (J.over U) AddCommGrpCat.{u}).obj
          (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶ F.over U)
    (g : F ⟶ G) :
    restrictionHomAddHom k G
        (p ≫ (J.overPullback AddCommGrpCat.{u} U).map g) =
      restrictionHomAddHom k F p ≫
        (J.overPullback AddCommGrpCat.{u} V).map g := by
  let RU := J.overPullback AddCommGrpCat.{u} U
  let RV := J.overPullback AddCommGrpCat.{u} V
  letI : RU.Additive := RU.additive_of_preserves_binary_products
  letI : RV.Additive := RV.additive_of_preserves_binary_products
  dsimp [restrictionHomAddHom]
  have hu : (Probe.hPrimeHomAddEquivOver J G U).symm
        (p ≫ (J.overPullback AddCommGrpCat.{u} U).map g) =
      (Probe.hPrimeHomAddEquivOver J F U).symm p ≫ g := by
    apply (Probe.hPrimeHomAddEquivOver J G U).injective
    rw [Probe.hPrimeHomAddEquivOver_naturality,
      AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  rw [hu]
  exact Probe.hPrimeHomAddEquivOver_naturality J g V
    (sourceHom k ≫ (Probe.hPrimeHomAddEquivOver J F U).symm p)

theorem restrictionHomAddHom_comp {U V : Opens T} (k : V ⟶ U)
    {F G : Sheaf J AddCommGrpCat.{u}}
    (gU : F.over U ⟶ G.over U) (gV : F.over V ⟶ G.over V)
    (hg : (J.overMapPullback AddCommGrpCat.{u} k).map gU ≫
        (Sheaf.pushforwardOverMapIso G k).hom =
      (Sheaf.pushforwardOverMapIso F k).hom ≫ gV)
    (p : (constantSheaf (J.over U) AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶ F.over U) :
    restrictionHomAddHom k G (p ≫ gU) =
      restrictionHomAddHom k F p ≫ gV := by
  let ev := Probe.constantAddEquivEval (J.over V) (G.over V)
    (Over.mkIdTerminal (X := V))
  apply ev.injective
  rw [restrictionHomAddHom_eval]
  rw [Probe.constantAddEquivEval_naturality]
  rw [Probe.constantAddEquivEval_naturality]
  rw [restrictionHomAddHom_eval]
  let W : Over U := Over.mk k
  let q : W ⟶ Over.mk (𝟙 U) := Over.homMk k
  have hnat := gU.hom.naturality q.op
  change F.obj.map k.op ≫ gU.hom.app (.op W) =
    gU.hom.app (.op (Over.mk (𝟙 U))) ≫ G.obj.map k.op at hnat
  have hg_app := congrArg
    (fun h => h.hom.app (.op (Over.mk (𝟙 V)))) hg
  change gU.hom.app (.op W) = gV.hom.app (.op (Over.mk (𝟙 V))) at hg_app
  let s := Probe.constantAddEquivEval (J.over U) (F.over U)
    (Over.mkIdTerminal (X := U)) p
  change (gU.hom.app (.op (Over.mk (𝟙 U))) ≫ G.obj.map k.op) s =
    (F.obj.map k.op ≫ gV.hom.app (.op (Over.mk (𝟙 V)))) s
  exact ConcreteCategory.congr_hom
    (hnat.symm.trans (by rw [hg_app]; rfl)) s

noncomputable def restrictionHomAddHomResolution {U V : Opens T} (k : V ⟶ U)
    {F : Sheaf J AddCommGrpCat.{u}} (I : InjectiveResolution F) (n : ℕ) :
    (((constantSheaf (J.over U) AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift.{u} ℤ))) ⟶
      (Probe.ExtLift.mapInjectiveResolution'
        (J.overPullback AddCommGrpCat.{u} U) I).cocomplex.X n) →+
    (((constantSheaf (J.over V) AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift.{u} ℤ))) ⟶
      (Probe.ExtLift.mapInjectiveResolution'
        (J.overPullback AddCommGrpCat.{u} V) I).cocomplex.X n) := by
  let RU := J.overPullback AddCommGrpCat.{u} U
  let RV := J.overPullback AddCommGrpCat.{u} V
  letI : RU.Additive := RU.additive_of_preserves_binary_products
  letI : RV.Additive := RV.additive_of_preserves_binary_products
  change (((constantSheaf (J.over U) AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} ℤ))) ⟶ (I.cocomplex.X n).over U) →+
    (((constantSheaf (J.over V) AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} ℤ))) ⟶ (I.cocomplex.X n).over V)
  exact restrictionHomAddHom k (I.cocomplex.X n)

theorem restrictionHomAddHomResolution_naturality {U V : Opens T} (k : V ⟶ U)
    {F : Sheaf J AddCommGrpCat.{u}} (I : InjectiveResolution F)
    {i j : ℕ} (p :
      (constantSheaf (J.over U) AddCommGrpCat.{u}).obj
          (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶
        (Probe.ExtLift.mapInjectiveResolution'
          (J.overPullback AddCommGrpCat.{u} U) I).cocomplex.X i) :
    restrictionHomAddHomResolution k I i p ≫
        (Probe.ExtLift.mapInjectiveResolution'
          (J.overPullback AddCommGrpCat.{u} V) I).cocomplex.d i j =
      restrictionHomAddHomResolution k I j
        (p ≫ (Probe.ExtLift.mapInjectiveResolution'
          (J.overPullback AddCommGrpCat.{u} U) I).cocomplex.d i j) := by
  let RU := J.overPullback AddCommGrpCat.{u} U
  let RV := J.overPullback AddCommGrpCat.{u} V
  letI : RU.Additive := RU.additive_of_preserves_binary_products
  letI : RV.Additive := RV.additive_of_preserves_binary_products
  change restrictionHomAddHom k (I.cocomplex.X i) p ≫
      RV.map (I.cocomplex.d i j) =
    restrictionHomAddHom k (I.cocomplex.X j)
      (p ≫ RU.map (I.cocomplex.d i j))
  exact (restrictionHomAddHom_naturality k p (I.cocomplex.d i j)).symm

noncomputable def restrictionAddHom {U V : Opens T} (k : V ⟶ U)
    (F : Sheaf J AddCommGrpCat.{u}) (n : ℕ) :
    (F.over U).H n →+ (F.over V).H n :=
  let RU := J.overPullback AddCommGrpCat.{u} U
  let RV := J.overPullback AddCommGrpCat.{u} V
  letI : RU.Additive := RU.additive_of_preserves_binary_products
  letI : RV.Additive := RV.additive_of_preserves_binary_products
  let I := injectiveResolution F
  let IU := Probe.ExtLift.mapInjectiveResolution' RU I
  let IV := Probe.ExtLift.mapInjectiveResolution' RV I
  ExtRestriction.map IU IV
    ((constantSheaf (J.over U) AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} ℤ)))
    ((constantSheaf (J.over V) AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} ℤ)))
    (restrictionHomAddHom k F)
    (restrictionHomAddHomResolution k I)
    (restrictionHomAddHomResolution_naturality k I) n

theorem hPrimeAddEquivOver_restrict {U V : Opens T} (k : V ⟶ U)
    (F : Sheaf J AddCommGrpCat.{u}) (n : ℕ) (x : F.H' n U) :
    SheafCohomology.hPrimeAddEquivOver J F n V
        ((F.cohomologyPresheaf n).map k.op x) =
      restrictionAddHom k F n
        (SheafCohomology.hPrimeAddEquivOver J F n U x) := by
  cases n with
  | zero =>
      change Probe.ExtLift.extAddEquivZero
          (J.overPullback AddCommGrpCat.{u} V) _ _
          (fun Y => Probe.hPrimeHomAddEquivOver J Y V) _
          ((Ext.mk₀ (sourceHom k)).comp x (zero_add 0)) =
        ExtRestriction.mapZero _ _ (restrictionHomAddHom k F)
          (Probe.ExtLift.extAddEquivZero
            (J.overPullback AddCommGrpCat.{u} U) _ _
            (fun Y => Probe.hPrimeHomAddEquivOver J Y U) _ x)
      apply Ext.addEquiv₀.injective
      simpa [Probe.ExtLift.extAddEquivZero, ExtRestriction.mapZero,
        restrictionHomAddHom, Probe.ExtLift.addEquivZero_mkZero] using
        ExtRestriction.addEquivZero_precomp (sourceHom k) x
  | succ m =>
      let I := injectiveResolution F
      let p := Probe.ExtLift.positiveRepresentative
        ((presheafToSheaf J AddCommGrpCat.{u}).obj
          (yoneda.obj U ⋙ AddCommGrpCat.free.{u})) I m x
      rw [cohomologyPresheaf_map_eq]
      rw [← p.extMk_eq]
      rw [I.mk₀_comp_extMk p.f (m + 2) rfl p.cocycle (sourceHom k)]
      change Probe.ExtLift.positiveForward
          (J.overPullback AddCommGrpCat.{u} V) _ _
          (fun Y => Probe.hPrimeHomAddEquivOver J Y V)
          (fun a g => Probe.hPrimeHomAddEquivOver_naturality J g V a) I m
          (I.extMk (sourceHom k ≫ p.f) (m + 2) rfl _) =
        ExtRestriction.positiveMap _ _ _ _
          (restrictionHomAddHomResolution k I)
          (restrictionHomAddHomResolution_naturality k I) m
          (Probe.ExtLift.positiveForward
            (J.overPullback AddCommGrpCat.{u} U) _ _
            (fun Y => Probe.hPrimeHomAddEquivOver J Y U)
            (fun a g => Probe.hPrimeHomAddEquivOver_naturality J g U a) I m
            (I.extMk p.f (m + 2) rfl _))
      rw [Probe.ExtLift.positiveForward_extMk,
        Probe.ExtLift.positiveForward_extMk,
        ExtRestriction.positiveMap_extMk]
      congr 1
      dsimp [restrictionHomAddHomResolution, restrictionHomAddHom]
      change (Probe.hPrimeHomAddEquivOver J (I.cocomplex.X (m + 1)) V)
          (sourceHom k ≫ p.f) =
        (Probe.hPrimeHomAddEquivOver J (I.cocomplex.X (m + 1)) V)
          (sourceHom k ≫
            (Probe.hPrimeHomAddEquivOver J (I.cocomplex.X (m + 1)) U).symm
              (Probe.hPrimeHomAddEquivOver J (I.cocomplex.X (m + 1)) U p.f))
      rw [AddEquiv.symm_apply_apply]

theorem restrictionAddHom_trans {U V W : Opens T}
    (k : V ⟶ U) (l : W ⟶ V)
    (F : Sheaf J AddCommGrpCat.{u}) (n : ℕ) (x : (F.over U).H n) :
    restrictionAddHom l F n (restrictionAddHom k F n x) =
      restrictionAddHom (l ≫ k) F n x := by
  let EU := SheafCohomology.hPrimeAddEquivOver J F n U
  let EV := SheafCohomology.hPrimeAddEquivOver J F n V
  let EW := SheafCohomology.hPrimeAddEquivOver J F n W
  let y := EU.symm x
  have hk :
      restrictionAddHom k F n x =
        EV ((F.cohomologyPresheaf n).map k.op y) := by
    rw [show x = EU y by exact (EU.apply_symm_apply x).symm]
    exact (hPrimeAddEquivOver_restrict k F n y).symm
  have hl :
      restrictionAddHom l F n
          (EV ((F.cohomologyPresheaf n).map k.op y)) =
        EW ((F.cohomologyPresheaf n).map l.op
          ((F.cohomologyPresheaf n).map k.op y)) :=
    (hPrimeAddEquivOver_restrict l F n
      ((F.cohomologyPresheaf n).map k.op y)).symm
  have hlk :
      restrictionAddHom (l ≫ k) F n x =
        EW ((F.cohomologyPresheaf n).map (l ≫ k).op y) := by
    rw [show x = EU y by exact (EU.apply_symm_apply x).symm]
    exact (hPrimeAddEquivOver_restrict (l ≫ k) F n y).symm
  rw [hk, hl, hlk]
  rw [← Functor.map_comp_apply]
  rfl

noncomputable def overPullbackMapIso {U V : Opens T} (k : V ⟶ U) :
    J.overPullback AddCommGrpCat.{u} U ⋙
        J.overMapPullback AddCommGrpCat.{u} k ≅
      J.overPullback AddCommGrpCat.{u} V :=
  NatIso.ofComponents (fun F => Sheaf.pushforwardOverMapIso F k) (by
    intro F G g
    apply Sheaf.hom_ext
    ext W
    rfl)

@[reassoc]
theorem overPullbackMapIso_naturality {U V : Opens T} (k : V ⟶ U)
    {F G : Sheaf J AddCommGrpCat.{u}} (g : F ⟶ G) :
    (J.overMapPullback AddCommGrpCat.{u} k).map
          ((J.overPullback AddCommGrpCat.{u} U).map g) ≫
        (Sheaf.pushforwardOverMapIso G k).hom =
      (Sheaf.pushforwardOverMapIso F k).hom ≫
        (J.overPullback AddCommGrpCat.{u} V).map g :=
  by
    apply Sheaf.hom_ext
    ext W
    rfl

@[reassoc]
theorem pushforwardOverMapIso_inv_naturality {U V : Opens T} (k : V ⟶ U)
    {F G : Sheaf J AddCommGrpCat.{u}} (g : F ⟶ G) :
    (J.overPullback AddCommGrpCat.{u} V).map g ≫
        (Sheaf.pushforwardOverMapIso G k).inv =
      (Sheaf.pushforwardOverMapIso F k).inv ≫
      (J.overMapPullback AddCommGrpCat.{u} k).map
          ((J.overPullback AddCommGrpCat.{u} U).map g) :=
  by
    apply Sheaf.hom_ext
    ext W
    rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable def restrictResolutionHom {U V : Opens T} (k : V ⟶ U)
    {F : Sheaf J AddCommGrpCat.{u}} (I : InjectiveResolution F)
    (gU : F.over U ⟶ F.over U) (gV : F.over V ⟶ F.over V)
    (hg : (J.overMapPullback AddCommGrpCat.{u} k).map gU ≫
        (Sheaf.pushforwardOverMapIso F k).hom =
      (Sheaf.pushforwardOverMapIso F k).hom ≫ gV) :
    InjectiveResolution.Hom
      (Probe.ExtLift.mapInjectiveResolution'
        (J.overPullback AddCommGrpCat.{u} V) I)
      (Probe.ExtLift.mapInjectiveResolution'
        (J.overPullback AddCommGrpCat.{u} V) I) gV := by
  let RU := J.overPullback AddCommGrpCat.{u} U
  let RV := J.overPullback AddCommGrpCat.{u} V
  let S := J.overMapPullback AddCommGrpCat.{u} k
  let IU := Probe.ExtLift.mapInjectiveResolution' RU I
  let IV := Probe.ExtLift.mapInjectiveResolution' RV I
  let φU := Probe.ExtLift.descHom IU IU gU
  let φUf : ∀ n, RU.obj (I.cocomplex.X n) ⟶ RU.obj (I.cocomplex.X n) :=
    fun n => by
      change IU.cocomplex.X n ⟶ IU.cocomplex.X n
      exact φU.hom.f n
  let ι0 : F ⟶ I.cocomplex.X 0 := by
    simpa using I.ι.f 0
  let φV : IV.cocomplex ⟶ IV.cocomplex :=
    { f := fun n => (Sheaf.pushforwardOverMapIso (I.cocomplex.X n) k).inv ≫
          S.map (φUf n) ≫ (Sheaf.pushforwardOverMapIso (I.cocomplex.X n) k).hom
      comm' := by
        intro i j hij
        change (Sheaf.pushforwardOverMapIso (I.cocomplex.X i) k).inv ≫
            S.map (φUf i) ≫ (Sheaf.pushforwardOverMapIso (I.cocomplex.X i) k).hom ≫
              RV.map (I.cocomplex.d i j) =
          RV.map (I.cocomplex.d i j) ≫
            (Sheaf.pushforwardOverMapIso (I.cocomplex.X j) k).inv ≫
              S.map (φUf j) ≫ (Sheaf.pushforwardOverMapIso (I.cocomplex.X j) k).hom
        have hφ : φUf i ≫ RU.map (I.cocomplex.d i j) =
            RU.map (I.cocomplex.d i j) ≫ φUf j := by
          exact φU.hom.comm i j
        slice_lhs 3 4 => rw [← overPullbackMapIso_naturality]
        slice_lhs 2 3 => rw [← S.map_comp, hφ, S.map_comp]
        slice_rhs 1 2 => rw [pushforwardOverMapIso_inv_naturality]
        simp only [Category.assoc]
        rfl }
  exact
    { hom := φV
      ι_f_zero_comp_hom_f_zero := by
        change RV.map ι0 ≫ φV.f 0 = gV ≫ RV.map ι0
        dsimp [φV]
        slice_lhs 1 2 => rw [pushforwardOverMapIso_inv_naturality]
        have hφ := φU.ι_f_zero_comp_hom_f_zero
        change RU.map ι0 ≫ φUf 0 = gU ≫ RU.map ι0 at hφ
        slice_lhs 2 3 => rw [← S.map_comp, hφ, S.map_comp]
        have hginv : (Sheaf.pushforwardOverMapIso F k).inv ≫ S.map gU =
            gV ≫ (Sheaf.pushforwardOverMapIso F k).inv := by
          rw [← cancel_mono (Sheaf.pushforwardOverMapIso F k).hom]
          rw [Category.assoc, hg, ← Category.assoc, Iso.inv_hom_id,
            Category.id_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
        slice_lhs 1 2 => rw [hginv]
        have hι : (Sheaf.pushforwardOverMapIso F k).inv ≫
              S.map (RU.map ι0) ≫
                (Sheaf.pushforwardOverMapIso (I.cocomplex.X 0) k).hom =
            RV.map ι0 := by
          slice_lhs 2 3 => rw [overPullbackMapIso_naturality]
          slice_lhs 1 2 => rw [Iso.inv_hom_id]
          simp
          rfl
        slice_lhs 2 4 => rw [hι] }

theorem restrictResolutionHom_compat {U V : Opens T} (k : V ⟶ U)
    {F : Sheaf J AddCommGrpCat.{u}} (I : InjectiveResolution F)
    (gU : F.over U ⟶ F.over U) (gV : F.over V ⟶ F.over V)
    (hg : (J.overMapPullback AddCommGrpCat.{u} k).map gU ≫
        (Sheaf.pushforwardOverMapIso F k).hom =
      (Sheaf.pushforwardOverMapIso F k).hom ≫ gV) (n : ℕ) :
    let IU := Probe.ExtLift.mapInjectiveResolution'
      (J.overPullback AddCommGrpCat.{u} U) I
    let φU := Probe.ExtLift.descHom IU IU gU
    (J.overMapPullback AddCommGrpCat.{u} k).map (φU.hom.f n) ≫
        (Sheaf.pushforwardOverMapIso (I.cocomplex.X n) k).hom =
      (Sheaf.pushforwardOverMapIso (I.cocomplex.X n) k).hom ≫
        (restrictResolutionHom k I gU gV hg).hom.f n := by
  dsimp [restrictResolutionHom]
  simp
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable def restrictResolutionHomMap {U V : Opens T} (k : V ⟶ U)
    {F G : Sheaf J AddCommGrpCat.{u}}
    (I : InjectiveResolution F) (I' : InjectiveResolution G)
    (gU : F.over U ⟶ G.over U) (gV : F.over V ⟶ G.over V)
    (hg : (J.overMapPullback AddCommGrpCat.{u} k).map gU ≫
        (Sheaf.pushforwardOverMapIso G k).hom =
      (Sheaf.pushforwardOverMapIso F k).hom ≫ gV) :
    InjectiveResolution.Hom
      (Probe.ExtLift.mapInjectiveResolution'
        (J.overPullback AddCommGrpCat.{u} V) I)
      (Probe.ExtLift.mapInjectiveResolution'
        (J.overPullback AddCommGrpCat.{u} V) I') gV := by
  let RU := J.overPullback AddCommGrpCat.{u} U
  let RV := J.overPullback AddCommGrpCat.{u} V
  let S := J.overMapPullback AddCommGrpCat.{u} k
  let IU := Probe.ExtLift.mapInjectiveResolution' RU I
  let IU' := Probe.ExtLift.mapInjectiveResolution' RU I'
  let IV := Probe.ExtLift.mapInjectiveResolution' RV I
  let IV' := Probe.ExtLift.mapInjectiveResolution' RV I'
  let φU := Probe.ExtLift.descHom IU IU' gU
  let φUf : ∀ n, RU.obj (I.cocomplex.X n) ⟶
      RU.obj (I'.cocomplex.X n) :=
    fun n => by
      change IU.cocomplex.X n ⟶ IU'.cocomplex.X n
      exact φU.hom.f n
  let ι0 : F ⟶ I.cocomplex.X 0 := by
    simpa using I.ι.f 0
  let ι0' : G ⟶ I'.cocomplex.X 0 := by
    simpa using I'.ι.f 0
  let φV : IV.cocomplex ⟶ IV'.cocomplex :=
    { f := fun n => (Sheaf.pushforwardOverMapIso (I.cocomplex.X n) k).inv ≫
          S.map (φUf n) ≫
            (Sheaf.pushforwardOverMapIso (I'.cocomplex.X n) k).hom
      comm' := by
        intro i j hij
        change (Sheaf.pushforwardOverMapIso (I.cocomplex.X i) k).inv ≫
            S.map (φUf i) ≫
              (Sheaf.pushforwardOverMapIso (I'.cocomplex.X i) k).hom ≫
                RV.map (I'.cocomplex.d i j) =
          RV.map (I.cocomplex.d i j) ≫
            (Sheaf.pushforwardOverMapIso (I.cocomplex.X j) k).inv ≫
              S.map (φUf j) ≫
                (Sheaf.pushforwardOverMapIso (I'.cocomplex.X j) k).hom
        have hφ : φUf i ≫ RU.map (I'.cocomplex.d i j) =
            RU.map (I.cocomplex.d i j) ≫ φUf j :=
          φU.hom.comm i j
        slice_lhs 3 4 => rw [← overPullbackMapIso_naturality]
        slice_lhs 2 3 => rw [← S.map_comp, hφ, S.map_comp]
        slice_rhs 1 2 => rw [pushforwardOverMapIso_inv_naturality]
        simp only [Category.assoc]
        rfl }
  exact
    { hom := φV
      ι_f_zero_comp_hom_f_zero := by
        change RV.map ι0 ≫ φV.f 0 = gV ≫ RV.map ι0'
        dsimp [φV]
        slice_lhs 1 2 => rw [pushforwardOverMapIso_inv_naturality]
        have hφ := φU.ι_f_zero_comp_hom_f_zero
        change RU.map ι0 ≫ φUf 0 = gU ≫ RU.map ι0' at hφ
        slice_lhs 2 3 => rw [← S.map_comp, hφ, S.map_comp]
        have hginv : (Sheaf.pushforwardOverMapIso F k).inv ≫ S.map gU =
            gV ≫ (Sheaf.pushforwardOverMapIso G k).inv := by
          rw [← cancel_mono (Sheaf.pushforwardOverMapIso G k).hom]
          rw [Category.assoc, hg, ← Category.assoc, Iso.inv_hom_id,
            Category.id_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
        slice_lhs 1 2 => rw [hginv]
        have hι : (Sheaf.pushforwardOverMapIso G k).inv ≫
              S.map (RU.map ι0') ≫
                (Sheaf.pushforwardOverMapIso (I'.cocomplex.X 0) k).hom =
            RV.map ι0' := by
          slice_lhs 2 3 => rw [overPullbackMapIso_naturality]
          slice_lhs 1 2 => rw [Iso.inv_hom_id]
          simp
          rfl
        slice_lhs 2 4 => rw [hι] }

theorem restrictResolutionHomMap_compat {U V : Opens T} (k : V ⟶ U)
    {F G : Sheaf J AddCommGrpCat.{u}}
    (I : InjectiveResolution F) (I' : InjectiveResolution G)
    (gU : F.over U ⟶ G.over U) (gV : F.over V ⟶ G.over V)
    (hg : (J.overMapPullback AddCommGrpCat.{u} k).map gU ≫
        (Sheaf.pushforwardOverMapIso G k).hom =
      (Sheaf.pushforwardOverMapIso F k).hom ≫ gV) (n : ℕ) :
    let IU := Probe.ExtLift.mapInjectiveResolution'
      (J.overPullback AddCommGrpCat.{u} U) I
    let IU' := Probe.ExtLift.mapInjectiveResolution'
      (J.overPullback AddCommGrpCat.{u} U) I'
    let φU := Probe.ExtLift.descHom IU IU' gU
    (J.overMapPullback AddCommGrpCat.{u} k).map (φU.hom.f n) ≫
        (Sheaf.pushforwardOverMapIso (I'.cocomplex.X n) k).hom =
      (Sheaf.pushforwardOverMapIso (I.cocomplex.X n) k).hom ≫
        (restrictResolutionHomMap k I I' gU gV hg).hom.f n := by
  dsimp [restrictResolutionHomMap]
  simp
  rfl

theorem restrictionAddHom_map {U V : Opens T} (k : V ⟶ U)
    {F G : Sheaf J AddCommGrpCat.{u}} (n : ℕ)
    (gU : F.over U ⟶ G.over U) (gV : F.over V ⟶ G.over V)
    (hg : (J.overMapPullback AddCommGrpCat.{u} k).map gU ≫
        (Sheaf.pushforwardOverMapIso G k).hom =
      (Sheaf.pushforwardOverMapIso F k).hom ≫ gV)
    (x : (F.over U).H n) :
    restrictionAddHom k G n (Sheaf.H.map gU n x) =
      Sheaf.H.map gV n (restrictionAddHom k F n x) := by
  let I := injectiveResolution F
  let I' := injectiveResolution G
  let IU := Probe.ExtLift.mapInjectiveResolution'
    (J.overPullback AddCommGrpCat.{u} U) I
  let IU' := Probe.ExtLift.mapInjectiveResolution'
    (J.overPullback AddCommGrpCat.{u} U) I'
  let IV := Probe.ExtLift.mapInjectiveResolution'
    (J.overPullback AddCommGrpCat.{u} V) I
  let IV' := Probe.ExtLift.mapInjectiveResolution'
    (J.overPullback AddCommGrpCat.{u} V) I'
  let φU := Probe.ExtLift.descHom IU IU' gU
  let φV := restrictResolutionHomMap k I I' gU gV hg
  apply ExtRestriction.map_naturality IU IV _ _
    (restrictionHomAddHom k F)
    (restrictionHomAddHomResolution k I)
    (restrictionHomAddHomResolution_naturality k I)
    IU' IV'
    (restrictionHomAddHom k G)
    (restrictionHomAddHomResolution k I')
    (restrictionHomAddHomResolution_naturality k I')
    gU gV φU φV
  · intro a
    exact restrictionHomAddHom_comp k gU gV hg a
  · intro m a
    apply restrictionHomAddHom_comp k (φU.hom.f (m + 1))
      (φV.hom.f (m + 1))
    exact restrictResolutionHomMap_compat
      k I I' gU gV hg (m + 1)

theorem restrictionAddHom_comp {U V : Opens T} (k : V ⟶ U)
    (F : Sheaf J AddCommGrpCat.{u}) (n : ℕ)
    (gU : F.over U ⟶ F.over U) (gV : F.over V ⟶ F.over V)
    (hg : (J.overMapPullback AddCommGrpCat.{u} k).map gU ≫
        (Sheaf.pushforwardOverMapIso F k).hom =
      (Sheaf.pushforwardOverMapIso F k).hom ≫ gV)
    (x : (F.over U).H n) :
    restrictionAddHom k F n (Sheaf.H.map gU n x) =
      Sheaf.H.map gV n (restrictionAddHom k F n x) := by
  let I := injectiveResolution F
  let IU := Probe.ExtLift.mapInjectiveResolution'
    (J.overPullback AddCommGrpCat.{u} U) I
  let IV := Probe.ExtLift.mapInjectiveResolution'
    (J.overPullback AddCommGrpCat.{u} V) I
  let φU := Probe.ExtLift.descHom IU IU gU
  let φV := restrictResolutionHom k I gU gV hg
  apply ExtRestriction.map_naturality IU IV _ _
    (restrictionHomAddHom k F)
    (restrictionHomAddHomResolution k I)
    (restrictionHomAddHomResolution_naturality k I)
    IU IV
    (restrictionHomAddHom k F)
    (restrictionHomAddHomResolution k I)
    (restrictionHomAddHomResolution_naturality k I)
    gU gV φU φV
  · intro a
    exact restrictionHomAddHom_comp k gU gV hg a
  · intro m a
    apply restrictionHomAddHom_comp k (φU.hom.f (m + 1))
      (φV.hom.f (m + 1))
    exact restrictResolutionHom_compat k I gU gV hg (m + 1)

noncomputable def topOverAddEquiv
    (F : Sheaf J AddCommGrpCat.{u}) (n : ℕ) :
    F.H n ≃+ (F.over (⊤ : Opens T)).H n :=
  (SheafCohomology.hPrimeTopAddEquivH F n isTerminalTop).symm.trans
    (SheafCohomology.hPrimeAddEquivOver J F n ⊤)

noncomputable def restrictionFromGlobalAddHom (U : Opens T)
    (F : Sheaf J AddCommGrpCat.{u}) (n : ℕ) :
    F.H n →+ (F.over U).H n :=
  (restrictionAddHom (homOfLE le_top) F n).comp
    (topOverAddEquiv F n).toAddMonoidHom

lemma restrictionFromGlobalAddHom_eq (U : Opens T)
    (F : Sheaf J AddCommGrpCat.{u}) (n : ℕ) (x : F.H n) :
    restrictionFromGlobalAddHom U F n x =
      SheafCohomology.hPrimeAddEquivOver J F n U
        ((F.cohomologyPresheaf n).map (homOfLE le_top).op
          ((SheafCohomology.hPrimeTopAddEquivH F n isTerminalTop).symm x)) := by
  let y := (SheafCohomology.hPrimeTopAddEquivH F n isTerminalTop).symm x
  have h := hPrimeAddEquivOver_restrict
    (homOfLE (show U ≤ (⊤ : Opens T) from le_top)) F n y
  exact h.symm

lemma restrictionFromGlobalAddHom_trans {U V : Opens T} (h : V ≤ U)
    (F : Sheaf J AddCommGrpCat.{u}) (n : ℕ) (x : F.H n) :
    restrictionAddHom (homOfLE h) F n
        (restrictionFromGlobalAddHom U F n x) =
      restrictionFromGlobalAddHom V F n x := by
  rw [restrictionFromGlobalAddHom_eq]
  rw [← hPrimeAddEquivOver_restrict]
  rw [restrictionFromGlobalAddHom_eq]
  rw [← Functor.map_comp_apply]
  rfl

end

end Submission.CohomologyRestriction
