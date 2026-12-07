import Submission.ExtLiftResolutionIndependence

open CategoryTheory AlgebraicGeometry TopologicalSpace
open CategoryTheory.Abelian CategoryTheory.Limits Opposite

namespace Submission.AffineAcyclicity

noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

theorem topSheafCohomologyAddEquiv_extMk_of_resolution
    {X Y : TopCat.{0}} (H : X ≅ Y)
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat)
    (I : InjectiveResolution F) (k : ℕ)
    (f : (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat).obj
        (AddCommGrpCat.of (ULift.{0} ℤ)) ⟶ I.cocomplex.X (k + 1))
    (hf : f ≫ I.cocomplex.d (k + 1) (k + 2) = 0) :
    topSheafCohomologyAddEquiv H F (k + 1)
        (I.extMk f (k + 2) rfl hf) =
      (Submission.Probe.ExtLift.mapInjectiveResolution'
        (topSheafEquiv H).functor I).extMk
          (topSheafHomAddEquiv H (I.cocomplex.X (k + 1)) f)
          (k + 2) rfl (by
            exact Submission.Probe.ExtLift.mapped_cocycle
              (topSheafEquiv H).functor _ _ (topSheafHomAddEquiv H)
              (fun a g => topSheafHomAddEquiv_naturality H a g)
              I k f hf) := by
  change Submission.Probe.ExtLift.extAddEquiv
    (topSheafEquiv H).functor _ _ (topSheafHomAddEquiv H)
    (fun a g => topSheafHomAddEquiv_naturality H a g)
    (injectiveResolution F) (k + 1) (I.extMk f (k + 2) rfl hf) = _
  rw [Submission.Probe.ExtLift.extAddEquiv_resolution_independent
    (topSheafEquiv H).functor _ _ (topSheafHomAddEquiv H)
    (fun a g => topSheafHomAddEquiv_naturality H a g)
    (injectiveResolution F) I]
  rw [Submission.Probe.ExtLift.extAddEquiv_succ_apply]
  rw [Submission.Probe.ExtLift.positiveForward_extMk]

theorem topSheafCohomologyAddEquiv_symm_extMk_of_resolution
    {X Y : TopCat.{0}} (H : X ≅ Y)
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat)
    (I : InjectiveResolution F) (k : ℕ)
    (f : (constantSheaf (Opens.grothendieckTopology Y) AddCommGrpCat).obj
        (AddCommGrpCat.of (ULift.{0} ℤ)) ⟶
      (Submission.Probe.ExtLift.mapInjectiveResolution'
        (topSheafEquiv H).functor I).cocomplex.X (k + 1))
    (hf : f ≫ (Submission.Probe.ExtLift.mapInjectiveResolution'
      (topSheafEquiv H).functor I).cocomplex.d (k + 1) (k + 2) = 0) :
    (topSheafCohomologyAddEquiv H F (k + 1)).symm
        ((Submission.Probe.ExtLift.mapInjectiveResolution'
          (topSheafEquiv H).functor I).extMk f (k + 2) rfl hf) =
      I.extMk ((topSheafHomAddEquiv H (I.cocomplex.X (k + 1))).symm f)
        (k + 2) rfl (by
        exact Submission.Probe.ExtLift.symm_cocycle
          (topSheafEquiv H).functor _ _ (topSheafHomAddEquiv H)
          (fun a g => topSheafHomAddEquiv_naturality H a g) I k f hf) := by
  change (Submission.Probe.ExtLift.extAddEquiv
    (topSheafEquiv H).functor _ _ (topSheafHomAddEquiv H)
    (fun a g => topSheafHomAddEquiv_naturality H a g)
    (injectiveResolution F) (k + 1)).symm _ = _
  rw [Submission.Probe.ExtLift.extAddEquiv_symm_resolution_independent
    (topSheafEquiv H).functor _ _ (topSheafHomAddEquiv H)
    (fun a g => topSheafHomAddEquiv_naturality H a g)
    (injectiveResolution F) I]
  rw [Submission.Probe.ExtLift.extAddEquiv_symm_succ_apply]
  rw [Submission.Probe.ExtLift.positiveBackward_extMk]

universe u

variable {T : Type u} [TopologicalSpace T]

theorem openImmersionPushforwardAddEquiv_extMk_of_resolution
    (U : Opens T)
    (F : Sheaf ((Opens.grothendieckTopology T).over U) AddCommGrpCat.{u})
    (I : InjectiveResolution F) (k : ℕ)
    (f : (constantSheaf ((Opens.grothendieckTopology T).over U)
        AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶
      I.cocomplex.X (k + 1))
    (hf : f ≫ I.cocomplex.d (k + 1) (k + 2) = 0) :
    openImmersionPushforwardAddEquiv U F (k + 1)
        (I.extMk f (k + 2) rfl hf) =
      (Submission.Probe.ExtLift.mapInjectiveResolution'
        U.sheafEquivOver.functor I).extMk
          (openImmersionHomAddEquiv U (I.cocomplex.X (k + 1)) f)
          (k + 2) rfl (by
            exact Submission.Probe.ExtLift.mapped_cocycle
              U.sheafEquivOver.functor _ _ (openImmersionHomAddEquiv U)
              (fun a g => openImmersionHomAddEquiv_naturality U a g)
              I k f hf) := by
  change Submission.Probe.ExtLift.extAddEquiv
    U.sheafEquivOver.functor _ _ (openImmersionHomAddEquiv U)
    (fun a g => openImmersionHomAddEquiv_naturality U a g)
    (injectiveResolution F) (k + 1) (I.extMk f (k + 2) rfl hf) = _
  rw [Submission.Probe.ExtLift.extAddEquiv_resolution_independent
    U.sheafEquivOver.functor _ _ (openImmersionHomAddEquiv U)
    (fun a g => openImmersionHomAddEquiv_naturality U a g)
    (injectiveResolution F) I]
  rw [Submission.Probe.ExtLift.extAddEquiv_succ_apply]
  rw [Submission.Probe.ExtLift.positiveForward_extMk]

theorem openImmersionPushforwardAddEquiv_symm_extMk_of_resolution
    (U : Opens T)
    (F : Sheaf ((Opens.grothendieckTopology T).over U) AddCommGrpCat.{u})
    (I : InjectiveResolution F) (k : ℕ)
    (f : (constantSheaf (Opens.grothendieckTopology U) AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶
      (Submission.Probe.ExtLift.mapInjectiveResolution'
        U.sheafEquivOver.functor I).cocomplex.X (k + 1))
    (hf : f ≫ (Submission.Probe.ExtLift.mapInjectiveResolution'
      U.sheafEquivOver.functor I).cocomplex.d (k + 1) (k + 2) = 0) :
    (openImmersionPushforwardAddEquiv U F (k + 1)).symm
        ((Submission.Probe.ExtLift.mapInjectiveResolution'
          U.sheafEquivOver.functor I).extMk f (k + 2) rfl hf) =
      I.extMk ((openImmersionHomAddEquiv U (I.cocomplex.X (k + 1))).symm f)
        (k + 2) rfl (by
        exact Submission.Probe.ExtLift.symm_cocycle
          U.sheafEquivOver.functor _ _ (openImmersionHomAddEquiv U)
          (fun a g => openImmersionHomAddEquiv_naturality U a g) I k f hf) := by
  change (Submission.Probe.ExtLift.extAddEquiv
    U.sheafEquivOver.functor _ _ (openImmersionHomAddEquiv U)
    (fun a g => openImmersionHomAddEquiv_naturality U a g)
    (injectiveResolution F) (k + 1)).symm _ = _
  rw [Submission.Probe.ExtLift.extAddEquiv_symm_resolution_independent
    U.sheafEquivOver.functor _ _ (openImmersionHomAddEquiv U)
    (fun a g => openImmersionHomAddEquiv_naturality U a g)
    (injectiveResolution F) I]
  rw [Submission.Probe.ExtLift.extAddEquiv_symm_succ_apply]
  rw [Submission.Probe.ExtLift.positiveBackward_extMk]

end

end Submission.AffineAcyclicity

namespace Submission.CohomologyRestriction

noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

variable {T : Type} [TopologicalSpace T]

theorem hPrimeAddEquivOver_extMk_of_resolution
    (F : Sheaf J AddCommGrpCat)
    (I : InjectiveResolution F) (U : Opens T) (k : ℕ)
    (f : (presheafToSheaf J AddCommGrpCat).obj
        (yoneda.obj U ⋙ AddCommGrpCat.free) ⟶
      I.cocomplex.X (k + 1))
    (hf : f ≫ I.cocomplex.d (k + 1) (k + 2) = 0) :
    SheafCohomology.hPrimeAddEquivOver J F (k + 1) U
        (I.extMk f (k + 2) rfl hf) =
      (Submission.Probe.ExtLift.mapInjectiveResolution'
        (J.overPullback AddCommGrpCat U) I).extMk
          (Probe.hPrimeHomAddEquivOver J (I.cocomplex.X (k + 1)) U f)
          (k + 2) rfl (by
            exact Submission.Probe.ExtLift.mapped_cocycle
              (J.overPullback AddCommGrpCat U) _ _
              (fun Y => Probe.hPrimeHomAddEquivOver J Y U)
              (fun a g =>
                Probe.hPrimeHomAddEquivOver_naturality J g U a)
              I k f hf) := by
  let R := J.overPullback AddCommGrpCat U
  let A := (presheafToSheaf J AddCommGrpCat).obj
    (yoneda.obj U ⋙ AddCommGrpCat.free)
  let B := (constantSheaf (J.over U) AddCommGrpCat).obj
    (AddCommGrpCat.of (ULift ℤ))
  let e := fun Y => Probe.hPrimeHomAddEquivOver J Y U
  let e_naturality := fun {Y Z} (a : A ⟶ Y) (g : Y ⟶ Z) =>
    Probe.hPrimeHomAddEquivOver_naturality J g U a
  letI : R.Additive := R.additive_of_preserves_binary_products
  change Submission.Probe.ExtLift.extAddEquiv R A B e e_naturality
    (injectiveResolution F) (k + 1)
      (I.extMk f (k + 2) rfl hf) = _
  rw [Submission.Probe.ExtLift.extAddEquiv_resolution_independent
    R A B e e_naturality (injectiveResolution F) I]
  rw [Submission.Probe.ExtLift.extAddEquiv_succ_apply]
  rw [Submission.Probe.ExtLift.positiveForward_extMk]

theorem topOverAddEquiv_extMk_of_resolution
    (F : Sheaf J AddCommGrpCat)
    (I : InjectiveResolution F) (k : ℕ)
    (f : (constantSheaf J AddCommGrpCat).obj
      (AddCommGrpCat.of (ULift ℤ)) ⟶ I.cocomplex.X (k + 1))
    (hf : f ≫ I.cocomplex.d (k + 1) (k + 2) = 0) :
    topOverAddEquiv F (k + 1) (I.extMk f (k + 2) rfl hf) =
      (Submission.Probe.ExtLift.mapInjectiveResolution'
        (J.overPullback AddCommGrpCat (⊤ : Opens T)) I).extMk
          (Probe.hPrimeHomAddEquivOver J (I.cocomplex.X (k + 1)) ⊤
            ((Submission.SheafCohomology.terminalFreeSheafIso J
              isTerminalTop).hom ≫ f))
          (k + 2) rfl (by
            exact Submission.Probe.ExtLift.mapped_cocycle
              (J.overPullback AddCommGrpCat (⊤ : Opens T)) _ _
              (fun Y => Probe.hPrimeHomAddEquivOver J Y ⊤)
              (fun a g => Probe.hPrimeHomAddEquivOver_naturality J g ⊤ a)
              I k _ (by simp [hf])) := by
  simp only [topOverAddEquiv, AddEquiv.trans_apply]
  have htop :
      (Submission.SheafCohomology.hPrimeTopAddEquivH F (k + 1)
        isTerminalTop).symm (I.extMk f (k + 2) rfl hf) =
        I.extMk
          ((Submission.SheafCohomology.terminalFreeSheafIso J
            isTerminalTop).hom ≫ f)
          (k + 2) rfl (by simp [hf]) := by
    change (Ext.mk₀ (Submission.SheafCohomology.terminalFreeSheafIso J
      isTerminalTop).hom).comp (I.extMk f (k + 2) rfl hf)
        (zero_add (k + 1)) = _
    rw [I.mk₀_comp_extMk]
  rw [htop]
  simp only [Submission.SheafCohomology.hPrimeAddEquivOver]
  let R := J.overPullback AddCommGrpCat (⊤ : Opens T)
  let A := (presheafToSheaf J AddCommGrpCat).obj
    (yoneda.obj (⊤ : Opens T) ⋙ AddCommGrpCat.free)
  let B := (constantSheaf (J.over (⊤ : Opens T)) AddCommGrpCat).obj
    (AddCommGrpCat.of (ULift ℤ))
  let e := fun Y => Probe.hPrimeHomAddEquivOver J Y (⊤ : Opens T)
  let e_naturality := fun {Y Z} (a : A ⟶ Y) (g : Y ⟶ Z) =>
    Probe.hPrimeHomAddEquivOver_naturality J g (⊤ : Opens T) a
  letI : R.Additive := R.additive_of_preserves_binary_products
  change (Submission.Probe.ExtLift.extAddEquiv R A B e e_naturality
    (injectiveResolution F) (k + 1))
      (I.extMk _ (k + 2) rfl _) = _
  rw [Submission.Probe.ExtLift.extAddEquiv_resolution_independent
    R A B e e_naturality (injectiveResolution F) I]
  rw [Submission.Probe.ExtLift.extAddEquiv_succ_apply]
  rw [Submission.Probe.ExtLift.positiveForward_extMk]

end

end Submission.CohomologyRestriction
