import Submission.AffineAcyclicity

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open CategoryTheory.Limits

namespace Submission

namespace HigherDirectImage

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{0}}

noncomputable def localSectionsRingHom (f : X ⟶ Y) (U : Y.Opens) :
    Γ(Y, U) →+* Γ(X, f ⁻¹ᵁ U) :=
  (f.appLE U (f ⁻¹ᵁ U) le_rfl).hom

noncomputable def globalScalarHom (M : X.Modules)
    (t : Γ(X, ⊤)) : M ⟶ M where
  val :=
    { app := fun U => by
        letI : Module (X.presheaf.obj U) (M.presheaf.obj U) :=
          (M.val.obj U).isModule
        exact ModuleCat.ofHom
          ((LinearMap.lsmul (X.presheaf.obj U) (M.presheaf.obj U))
            (X.presheaf.map
              (homOfLE (show U.unop ≤ ⊤ from le_top)).op t))
      naturality := by
        intro U V f
        ext x
        change ((M.smul (X.presheaf.map
            (homOfLE (show V.unop ≤ ⊤ from le_top)).op t)).asHom).hom
              (M.presheaf.map f x) =
          M.presheaf.map f
            (((M.smul (X.presheaf.map
              (homOfLE (show U.unop ≤ ⊤ from le_top)).op t)).asHom).hom x)
        have hb : X.presheaf.map f
            (X.presheaf.map
              (homOfLE (show U.unop ≤ ⊤ from le_top)).op t) =
            X.presheaf.map
              (homOfLE (show V.unop ≤ ⊤ from le_top)).op t := by
          rw [← X.presheaf.map_comp_apply]
          congr 2
        rw [← hb]
        have h := ConcreteCategory.congr_hom
          (M.map_comp_smul f.unop
            (X.presheaf.map
              (homOfLE (show U.unop ≤ ⊤ from le_top)).op t)) x
        simpa only [CategoryTheory.comp_apply, Opposite.unop_op,
          Opposite.op_unop, Quiver.Hom.unop_op, Quiver.Hom.op_unop] using h.symm }

lemma globalScalarHom_toSheaf (M : X.Modules) (t : Γ(X, ⊤)) :
    (SheafOfModules.toSheaf X.ringCatSheaf).map
        (globalScalarHom M t) =
      (Submission.sheafCohomologyGlobalScalarRingHom M t).asHom := by
  rfl

theorem pushforward_globalScalarHom (f : X ⟶ Y) (M : X.Modules)
    (s : Γ(Y, ⊤)) :
    (Scheme.Modules.pushforward f).map
        (globalScalarHom M (f.appTop s)) =
      globalScalarHom ((Scheme.Modules.pushforward f).obj M) s := by
  ext U x
  let i : Opposite.op (⊤ : Y.Opens) ⟶ Opposite.op U :=
    (homOfLE (show U ≤ (⊤ : Y.Opens) from le_top)).op
  have hs' := ConcreteCategory.congr_hom (f.naturality i) s
  have hi : (Opens.map f.base).map i.unop =
      homOfLE (show f ⁻¹ᵁ U ≤ (⊤ : X.Opens) from le_top) :=
    Subsingleton.elim _ _
  rw [hi] at hs'
  have hs : X.presheaf.map
        (homOfLE (show f ⁻¹ᵁ U ≤ (⊤ : X.Opens) from le_top)).op
        (f.appTop s) =
      f.app U (Y.presheaf.map
        (homOfLE (show U ≤ (⊤ : Y.Opens) from le_top)).op s) :=
    hs'.symm
  change ((M.smul (X.presheaf.map
      (homOfLE (show f ⁻¹ᵁ U ≤ (⊤ : X.Opens) from le_top)).op
        (f.appTop s))).asHom).hom x =
    ((M.smul (f.app U
      (Y.presheaf.map
        (homOfLE (show U ≤ (⊤ : Y.Opens) from le_top)).op s))).asHom).hom x
  rw [hs]

noncomputable def overGlobalScalarRingHom (M : X.Modules) (V : X.Opens) :
    Γ(X, V) →+* CategoryTheory.End (M.sheaf.over V) where
  toFun r := End.of
    { hom :=
        { app := fun W => (M.smul (X.presheaf.map W.unop.hom.op r)).asHom
          naturality := by
            intro W Z g
            change M.presheaf.map g.unop.left.op ≫ (M.smul _).asHom =
              (M.smul _).asHom ≫ M.presheaf.map g.unop.left.op
            rw [M.map_comp_smul]
            congr 3
            rw [← X.presheaf.map_comp_apply]
            congr 2 } }
  map_zero' := by
    apply End.ext
    apply Sheaf.hom_ext
    ext W : 2
    change (M.smul (X.presheaf.map W.unop.hom.op 0)).asHom = 0
    rw [map_zero, map_zero] <;> rfl
  map_one' := by
    apply End.ext
    apply Sheaf.hom_ext
    ext W : 2
    change (M.smul (X.presheaf.map W.unop.hom.op 1)).asHom = 𝟙 _
    rw [map_one, map_one] <;> rfl
  map_add' r s := by
    apply End.ext
    apply Sheaf.hom_ext
    ext W : 2
    change (M.smul (X.presheaf.map W.unop.hom.op (r + s))).asHom =
      (M.smul (X.presheaf.map W.unop.hom.op r) +
        M.smul (X.presheaf.map W.unop.hom.op s)).asHom
    rw [map_add, map_add]
  map_mul' r s := by
    apply End.ext
    apply Sheaf.hom_ext
    ext W : 2
    change (M.smul (X.presheaf.map W.unop.hom.op (r * s))).asHom =
      (M.smul (X.presheaf.map W.unop.hom.op r) *
        M.smul (X.presheaf.map W.unop.hom.op s)).asHom
    rw [map_mul, map_mul]

theorem overGlobalScalarRingHom_restrict (M : X.Modules) {U V : X.Opens}
    (k : V ⟶ U) (r : Γ(X, U)) :
    let R := (Opens.grothendieckTopology X).overMapPullback AddCommGrpCat k
    let e := Sheaf.pushforwardOverMapIso M.sheaf k
    R.map (overGlobalScalarRingHom M U r).asHom ≫ e.hom =
      e.hom ≫ (overGlobalScalarRingHom M V (X.presheaf.map k.op r)).asHom := by
  dsimp
  apply Sheaf.hom_ext
  ext W x
  apply congrArg (fun s : Γ(X, W.unop.left) => (M.smul s).asHom.hom x)
  change X.presheaf.map (W.unop.hom ≫ k).op r =
    X.presheaf.map W.unop.hom.op (X.presheaf.map k.op r)
  rw [op_comp, X.presheaf.map_comp_apply]

noncomputable def localScalarRingHom (f : X ⟶ Y) (M : X.Modules)
    (U : Y.Opens) :
    Γ(Y, U) →+* CategoryTheory.End (M.sheaf.over (f ⁻¹ᵁ U)) :=
  (overGlobalScalarRingHom M (f ⁻¹ᵁ U)).comp
    (localSectionsRingHom f U)

theorem localScalarRingHom_restrict (f : X ⟶ Y) (M : X.Modules)
    {U V : Y.Opens} (h : V ≤ U) (r : Γ(Y, U)) :
    let k : f ⁻¹ᵁ V ⟶ f ⁻¹ᵁ U :=
      (Opens.map f.base).map (homOfLE h)
    let R := (Opens.grothendieckTopology X).overMapPullback AddCommGrpCat k
    let e := Sheaf.pushforwardOverMapIso M.sheaf k
    R.map (localScalarRingHom f M U r).asHom ≫ e.hom =
      e.hom ≫ (localScalarRingHom f M V
        (Y.presheaf.map (homOfLE h).op r)).asHom := by
  dsimp
  apply Sheaf.hom_ext
  ext W x
  let k : f ⁻¹ᵁ V ⟶ f ⁻¹ᵁ U := (Opens.map f.base).map (homOfLE h)
  apply congrArg (fun s : Γ(X, W.unop.left) => (M.smul s).asHom.hom x)
  change X.presheaf.map (W.unop.hom ≫ k).op
      (f.appLE U (f ⁻¹ᵁ U) le_rfl r) =
    X.presheaf.map W.unop.hom.op
      (f.appLE V (f ⁻¹ᵁ V) le_rfl (Y.presheaf.map (homOfLE h).op r))
  rw [op_comp, X.presheaf.map_comp_apply]
  congr 1
  calc
    X.presheaf.map k.op (f.appLE U (f ⁻¹ᵁ U) le_rfl r) =
        f.appLE U (f ⁻¹ᵁ V) k.le r := by
      exact ConcreteCategory.congr_hom
        (Scheme.Hom.appLE_map f le_rfl k.op) r
    _ = f.appLE V (f ⁻¹ᵁ V) le_rfl
        (Y.presheaf.map (homOfLE h).op r) := by
      exact (ConcreteCategory.congr_hom
        (Scheme.Hom.map_appLE f le_rfl (homOfLE h).op) r).symm

noncomputable abbrev localCohomologyModule (f : X ⟶ Y) (M : X.Modules)
    (n : ℕ) (U : Y.Opens) :
    Module Γ(Y, U) ((M.sheaf.over (f ⁻¹ᵁ U)).H n) :=
  SheafCohomology.moduleOfEndomorphisms _ _ n (localScalarRingHom f M U)

theorem localCohomology_smul_eq_map (f : X ⟶ Y) (M : X.Modules)
    (n : ℕ) (U : Y.Opens) (r : Γ(Y, U))
    (x : (M.sheaf.over (f ⁻¹ᵁ U)).H n) :
    letI := localCohomologyModule f M n U
    r • x = Sheaf.H.map (localScalarRingHom f M U r).asHom n x := by
  rfl

noncomputable abbrev cohomologyPresheafModule (f : X ⟶ Y) (M : X.Modules)
    (n : ℕ) (U : Y.Opens) :
    Module Γ(Y, U) (M.sheaf.H' n (f ⁻¹ᵁ U)) := by
  letI := localCohomologyModule f M n U
  exact (SheafCohomology.hPrimeAddEquivOver (Opens.grothendieckTopology X)
    M.sheaf n (f ⁻¹ᵁ U)).module Γ(Y, U)

theorem hPrimeAddEquivOver_smul (f : X ⟶ Y) (M : X.Modules)
    (n : ℕ) (U : Y.Opens) (r : Γ(Y, U)) (x : M.sheaf.H' n (f ⁻¹ᵁ U)) :
    letI := cohomologyPresheafModule f M n U
    letI := localCohomologyModule f M n U
    SheafCohomology.hPrimeAddEquivOver (Opens.grothendieckTopology X)
      M.sheaf n (f ⁻¹ᵁ U) (r • x) =
      r • SheafCohomology.hPrimeAddEquivOver (Opens.grothendieckTopology X)
        M.sheaf n (f ⁻¹ᵁ U) x := by
  letI := cohomologyPresheafModule f M n U
  letI := localCohomologyModule f M n U
  exact ((SheafCohomology.hPrimeAddEquivOver (Opens.grothendieckTopology X)
    M.sheaf n (f ⁻¹ᵁ U)).linearEquiv Γ(Y, U)).map_smul r x

theorem hPrimeAddEquivOver_smul_eq_map (f : X ⟶ Y) (M : X.Modules)
    (n : ℕ) (U : Y.Opens) (r : Γ(Y, U))
    (x : M.sheaf.H' n (f ⁻¹ᵁ U)) :
    letI := cohomologyPresheafModule f M n U
    SheafCohomology.hPrimeAddEquivOver (Opens.grothendieckTopology X)
        M.sheaf n (f ⁻¹ᵁ U) (r • x) =
      Sheaf.H.map (localScalarRingHom f M U r).asHom n
        (SheafCohomology.hPrimeAddEquivOver (Opens.grothendieckTopology X)
          M.sheaf n (f ⁻¹ᵁ U) x) := by
  letI := cohomologyPresheafModule f M n U
  letI := localCohomologyModule f M n U
  rw [hPrimeAddEquivOver_smul]
  rfl

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
theorem cohomologyPresheaf_map_smul (f : X ⟶ Y) (M : X.Modules)
    (n : ℕ) {U V : Y.Opens} (h : V ≤ U) (r : Γ(Y, U))
    (x : M.sheaf.H' n (f ⁻¹ᵁ U)) :
    letI := cohomologyPresheafModule f M n U
    letI := cohomologyPresheafModule f M n V
    ((Opens.map f.base).op ⋙ M.sheaf.cohomologyPresheaf n).map
        (homOfLE h).op (r • x) =
      Y.presheaf.map (homOfLE h).op r •
        ((Opens.map f.base).op ⋙ M.sheaf.cohomologyPresheaf n).map
          (homOfLE h).op x := by
  letI := cohomologyPresheafModule f M n U
  letI := cohomologyPresheafModule f M n V
  let k : f ⁻¹ᵁ V ⟶ f ⁻¹ᵁ U :=
    (Opens.map f.base).map (homOfLE h)
  apply (SheafCohomology.hPrimeAddEquivOver
    (Opens.grothendieckTopology X) M.sheaf n (f ⁻¹ᵁ V)).injective
  change SheafCohomology.hPrimeAddEquivOver
      (Opens.grothendieckTopology X) M.sheaf n (f ⁻¹ᵁ V)
        ((M.sheaf.cohomologyPresheaf n).map k.op (r • x)) =
    SheafCohomology.hPrimeAddEquivOver
      (Opens.grothendieckTopology X) M.sheaf n (f ⁻¹ᵁ V)
        (Y.presheaf.map (homOfLE h).op r •
          (M.sheaf.cohomologyPresheaf n).map k.op x)
  rw [CohomologyRestriction.hPrimeAddEquivOver_restrict]
  rw [hPrimeAddEquivOver_smul_eq_map]
  rw [CohomologyRestriction.restrictionAddHom_comp k M.sheaf n
    (localScalarRingHom f M U r).asHom
    (localScalarRingHom f M V (Y.presheaf.map (homOfLE h).op r)).asHom
    (localScalarRingHom_restrict f M h r)]
  rw [← CohomologyRestriction.hPrimeAddEquivOver_restrict]
  rw [hPrimeAddEquivOver_smul_eq_map]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
noncomputable def cohomologyPresheaf (f : X ⟶ Y) (M : X.Modules)
    (n : ℕ) : Y.PresheafOfModules := by
  letI (U : Y.Opensᵒᵖ) :
      Module ↑(Y.ringCatSheaf.obj.obj U)
        ↑(((Opens.map f.base).op ⋙ M.sheaf.cohomologyPresheaf n).obj U) := by
    change Module Γ(Y, U.unop) (M.sheaf.H' n (f ⁻¹ᵁ U.unop))
    exact cohomologyPresheafModule f M n U.unop
  exact PresheafOfModules.ofPresheaf
    ((Opens.map f.base).op ⋙ M.sheaf.cohomologyPresheaf n)
    (fun _ _ g r x => cohomologyPresheaf_map_smul f M n g.unop.le r x)

noncomputable def cohomologyPresheafIso (f : X ⟶ Y) (M : X.Modules)
    (n : ℕ) :
    (PresheafOfModules.toPresheaf Y.ringCatSheaf.obj).obj
        (cohomologyPresheaf f M n) ≅
      (Opens.map f.base).op ⋙ M.sheaf.cohomologyPresheaf n :=
  Iso.refl _

noncomputable def obj (f : X ⟶ Y) (M : X.Modules) (n : ℕ) : Y.Modules :=
  (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).obj
    (cohomologyPresheaf f M n)

noncomputable def toSheafification (f : X ⟶ Y) (M : X.Modules) (n : ℕ) :
    cohomologyPresheaf f M n ⟶
      (SheafOfModules.forget Y.ringCatSheaf ⋙
        PresheafOfModules.restrictScalars (𝟙 Y.ringCatSheaf.obj)).obj
          (obj f M n) :=
  (PresheafOfModules.sheafificationAdjunction
    (𝟙 Y.ringCatSheaf.obj)).unit.app (cohomologyPresheaf f M n)

noncomputable def rightDerivedPushforward (f : X ⟶ Y) (M : X.Modules)
    (n : ℕ) : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat :=
  (presheafToSheaf (Opens.grothendieckTopology Y) AddCommGrpCat).obj
    ((PresheafOfModules.toPresheaf Y.ringCatSheaf.obj).obj
      (cohomologyPresheaf f M n))

noncomputable def forgetIsoRightDerivedPushforward
    (f : X ⟶ Y) (M : X.Modules) (n : ℕ) :
    (SheafOfModules.toSheaf Y.ringCatSheaf).obj (obj f M n) ≅
      rightDerivedPushforward f M n :=
  (PresheafOfModules.sheafificationCompToSheaf
    (𝟙 Y.ringCatSheaf.obj)).app (cohomologyPresheaf f M n)

theorem localScalarRingHom_naturality (f : X ⟶ Y) {M N : X.Modules}
    (g : M ⟶ N) (U : Y.Opens) (r : Γ(Y, U)) :
    let R := (Opens.grothendieckTopology X).overPullback
      AddCommGrpCat (f ⁻¹ᵁ U)
    (localScalarRingHom f M U r).asHom ≫
        R.map ((SheafOfModules.toSheaf X.ringCatSheaf).map g) =
      R.map ((SheafOfModules.toSheaf X.ringCatSheaf).map g) ≫
        (localScalarRingHom f N U r).asHom := by
  dsimp
  apply Sheaf.hom_ext
  ext W x
  change (g.val.app (.op W.unop.left)).hom
      ((M.smul (X.presheaf.map W.unop.hom.op
        (f.appLE U (f ⁻¹ᵁ U) le_rfl r))).asHom.hom x) =
    (N.smul (X.presheaf.map W.unop.hom.op
      (f.appLE U (f ⁻¹ᵁ U) le_rfl r))).asHom.hom
        ((g.val.app (.op W.unop.left)).hom x)
  exact (g.val.app (.op W.unop.left)).hom.map_smul _ x

set_option maxHeartbeats 1000000 in
theorem cohomologyPresheafMap_smul_coeff
    (f : X ⟶ Y) {M N : X.Modules} (g : M ⟶ N) (n : ℕ)
    (U : Y.Opens) (r : Γ(Y, U))
    (x : M.sheaf.H' n (f ⁻¹ᵁ U)) :
    letI := cohomologyPresheafModule f M n U
    letI := cohomologyPresheafModule f N n U
    (((Sheaf.cohomologyPresheafFunctor
      (Opens.grothendieckTopology X) n).map
        ((SheafOfModules.toSheaf X.ringCatSheaf).map g)).app
          (.op (f ⁻¹ᵁ U))) (r • x) =
      r • (((Sheaf.cohomologyPresheafFunctor
        (Opens.grothendieckTopology X) n).map
          ((SheafOfModules.toSheaf X.ringCatSheaf).map g)).app
            (.op (f ⁻¹ᵁ U))) x := by
  letI := cohomologyPresheafModule f M n U
  letI := cohomologyPresheafModule f N n U
  let g₀ := (SheafOfModules.toSheaf X.ringCatSheaf).map g
  let R := (Opens.grothendieckTopology X).overPullback
    AddCommGrpCat (f ⁻¹ᵁ U)
  let ψ := R.map g₀
  apply (SheafCohomology.hPrimeAddEquivOver
    (Opens.grothendieckTopology X) N.sheaf n (f ⁻¹ᵁ U)).injective
  rw [SheafCohomology.hPrimeAddEquivOver_naturality]
  rw [hPrimeAddEquivOver_smul_eq_map]
  rw [hPrimeAddEquivOver_smul_eq_map]
  rw [SheafCohomology.hPrimeAddEquivOver_naturality]
  rw [← Sheaf.H.map_comp_apply, ← Sheaf.H.map_comp_apply]
  exact congrArg (fun k => Sheaf.H.map k n
    (SheafCohomology.hPrimeAddEquivOver
      (Opens.grothendieckTopology X) M.sheaf n (f ⁻¹ᵁ U) x))
        (localScalarRingHom_naturality f g U r)

noncomputable def cohomologyPresheafMap (f : X ⟶ Y) {M N : X.Modules}
    (g : M ⟶ N) (n : ℕ) :
    cohomologyPresheaf f M n ⟶ cohomologyPresheaf f N n := by
  let g₀ := (SheafOfModules.toSheaf X.ringCatSheaf).map g
  let τ := Functor.whiskerLeft (Opens.map f.base).op
    ((Sheaf.cohomologyPresheafFunctor
      (Opens.grothendieckTopology X) n).map g₀)
  refine PresheafOfModules.homMk
    (M₁ := cohomologyPresheaf f M n)
    (M₂ := cohomologyPresheaf f N n) τ ?_
  intro U r x
  exact cohomologyPresheafMap_smul_coeff f g n U.unop r x

noncomputable def objMap (f : X ⟶ Y) {M N : X.Modules}
    (g : M ⟶ N) (n : ℕ) : obj f M n ⟶ obj f N n :=
  (PresheafOfModules.sheafification
    (𝟙 Y.ringCatSheaf.obj)).map (cohomologyPresheafMap f g n)

theorem toSheafification_naturality (f : X ⟶ Y) {M N : X.Modules}
    (g : M ⟶ N) (n : ℕ) :
    toSheafification f M n ≫
        (SheafOfModules.forget Y.ringCatSheaf ⋙
          PresheafOfModules.restrictScalars
            (𝟙 Y.ringCatSheaf.obj)).map (objMap f g n) =
      cohomologyPresheafMap f g n ≫ toSheafification f N n :=
  ((PresheafOfModules.sheafificationAdjunction
    (𝟙 Y.ringCatSheaf.obj)).unit.naturality
      (cohomologyPresheafMap f g n)).symm

noncomputable def rightDerivedPushforwardMap
    (f : X ⟶ Y) {M N : X.Modules} (g : M ⟶ N) (n : ℕ) :
    rightDerivedPushforward f M n ⟶ rightDerivedPushforward f N n :=
  (presheafToSheaf (Opens.grothendieckTopology Y) AddCommGrpCat).map
    ((PresheafOfModules.toPresheaf Y.ringCatSheaf.obj).map
      (cohomologyPresheafMap f g n))

theorem forgetIsoRightDerivedPushforward_naturality
    (f : X ⟶ Y) {M N : X.Modules} (g : M ⟶ N) (n : ℕ) :
    (SheafOfModules.toSheaf Y.ringCatSheaf).map (objMap f g n) ≫
        (forgetIsoRightDerivedPushforward f N n).hom =
      (forgetIsoRightDerivedPushforward f M n).hom ≫
        rightDerivedPushforwardMap f g n :=
  (PresheafOfModules.sheafificationCompToSheaf
    (𝟙 Y.ringCatSheaf.obj)).hom.naturality (cohomologyPresheafMap f g n)

noncomputable def forgetIsoRightDerivedPushforwardAddEquiv
    (f : X ⟶ Y) (M : X.Modules) (n : ℕ) (U : Y.Opens) :
    (obj f M n).val.obj (.op U) ≃+
      (rightDerivedPushforward f M n).obj.obj (.op U) :=
  (((sheafToPresheaf (Opens.grothendieckTopology Y) AddCommGrpCat).mapIso
    (forgetIsoRightDerivedPushforward f M n)).app
      (.op U)).addCommGroupIsoToAddEquiv

noncomputable abbrev rightDerivedPushforwardModule
    (f : X ⟶ Y) (M : X.Modules) (n : ℕ) (U : Y.Opens) :
    Module Γ(Y, U) ((rightDerivedPushforward f M n).obj.obj (.op U)) :=
  by
    change Module Γ(Y, U) ((obj f M n).val.obj (.op U))
    infer_instance

noncomputable def forgetIsoRightDerivedPushforwardLinearEquiv
    (f : X ⟶ Y) (M : X.Modules) (n : ℕ) (U : Y.Opens) :
    letI := rightDerivedPushforwardModule f M n U
    (obj f M n).val.obj (.op U) ≃ₗ[Γ(Y, U)]
      (rightDerivedPushforward f M n).obj.obj (.op U) := by
  letI := rightDerivedPushforwardModule f M n U
  let e := forgetIsoRightDerivedPushforwardAddEquiv f M n U
  exact
    { e with
      map_smul' := fun r x => by rfl }

theorem forgetIsoRightDerivedPushforward_smul
    (f : X ⟶ Y) (M : X.Modules) (n : ℕ) (U : Y.Opens)
    (r : Γ(Y, U)) (x : (obj f M n).val.obj (.op U)) :
    letI := rightDerivedPushforwardModule f M n U
    forgetIsoRightDerivedPushforwardAddEquiv f M n U (r • x) =
      r • forgetIsoRightDerivedPushforwardAddEquiv f M n U x := by
  letI := rightDerivedPushforwardModule f M n U
  exact (forgetIsoRightDerivedPushforwardLinearEquiv f M n U).map_smul r x

end


end HigherDirectImage

end Submission
