import Submission.HigherDirectImageRestrictionCompatibility

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace Submission.HigherDirectImage

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X Y : Scheme.{0}}

theorem overCohomologyRestrictAddEquiv_apply
    (f : X ⟶ Y) (M : X.Modules) (n : ℕ) (U : Y.Opens)
    (V : (U : Scheme).Opens)
    (x : (M.sheaf.over (f ⁻¹ᵁ (U.ι ''ᵁ V))).H n) :
    overCohomologyRestrictAddEquiv f M n U V x =
      (moduleOverCohomologyAddEquiv
        ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).obj M)
        n ((f ∣_ U) ⁻¹ᵁ V)).symm
        (cohomologyRestrictMiddleAddEquiv f M n U V
          (moduleOverCohomologyAddEquiv M n
            (f ⁻¹ᵁ (U.ι ''ᵁ V)) x)) :=
  rfl

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
theorem moduleCohomologyRestrictionAddHom_naturality
    {S : Scheme.{0}} {N P : S.Modules} (g : N ⟶ P) (n : ℕ)
    {A B : S.Opens} (h : B ≤ A)
    (x : ((Scheme.Modules.restrictFunctor A.ι).obj N).sheaf.H n) :
    moduleCohomologyRestrictionAddHom P n h
        (Sheaf.H.map
          ((SheafOfModules.toSheaf (A : Scheme).ringCatSheaf).map
            ((Scheme.Modules.restrictFunctor A.ι).map g)) n x) =
      Sheaf.H.map
        ((SheafOfModules.toSheaf (B : Scheme).ringCatSheaf).map
          ((Scheme.Modules.restrictFunctor B.ι).map g)) n
        (moduleCohomologyRestrictionAddHom N n h x) := by
  let g₀ := (SheafOfModules.toSheaf S.ringCatSheaf).map g
  let gA := ((Opens.grothendieckTopology S).overPullback
    AddCommGrpCat A).map g₀
  let gB := ((Opens.grothendieckTopology S).overPullback
    AddCommGrpCat B).map g₀
  let eNA := moduleOverCohomologyAddEquiv N n A
  let ePA := moduleOverCohomologyAddEquiv P n A
  let eNB := moduleOverCohomologyAddEquiv N n B
  let ePB := moduleOverCohomologyAddEquiv P n B
  let x₀ := eNA.symm x
  have hForwardA :
      ePA (Sheaf.H.map gA n x₀) =
        Sheaf.H.map
          ((SheafOfModules.toSheaf (A : Scheme).ringCatSheaf).map
            ((Scheme.Modules.restrictFunctor A.ι).map g)) n
          (eNA x₀) := by
    dsimp only [ePA, eNA, moduleOverCohomologyAddEquiv,
      AddEquiv.trans_apply]
    rw [Submission.AffineAcyclicity.openImmersionPushforwardAddEquiv_naturality]
    exact Submission.AffineAcyclicity.sheafHCongr_naturality
      (Submission.AffineAcyclicity.overSheafEquivRestrict A N)
      (Submission.AffineAcyclicity.overSheafEquivRestrict A P)
      (A.sheafEquivOver.functor.map gA)
      ((SheafOfModules.toSheaf (A : Scheme).ringCatSheaf).map
        ((Scheme.Modules.restrictFunctor A.ι).map g))
      (overSheafEquivRestrict_naturality g A) n
      (Submission.AffineAcyclicity.openImmersionPushforwardAddEquiv
        A (N.sheaf.over A) n x₀)
  have hA :
      ePA.symm
          (Sheaf.H.map
            ((SheafOfModules.toSheaf (A : Scheme).ringCatSheaf).map
              ((Scheme.Modules.restrictFunctor A.ι).map g)) n x) =
        Sheaf.H.map gA n x₀ := by
    apply ePA.injective
    rw [ePA.apply_symm_apply]
    calc
      Sheaf.H.map
          ((SheafOfModules.toSheaf (A : Scheme).ringCatSheaf).map
            ((Scheme.Modules.restrictFunctor A.ι).map g)) n x =
        Sheaf.H.map
          ((SheafOfModules.toSheaf (A : Scheme).ringCatSheaf).map
            ((Scheme.Modules.restrictFunctor A.ι).map g)) n (eNA x₀) := by
              exact congrArg _ (eNA.apply_symm_apply x).symm
      _ = ePA (Sheaf.H.map gA n x₀) := hForwardA.symm
  have hB (y : (N.sheaf.over B).H n) :
      ePB (Sheaf.H.map gB n y) =
        Sheaf.H.map
          ((SheafOfModules.toSheaf (B : Scheme).ringCatSheaf).map
            ((Scheme.Modules.restrictFunctor B.ι).map g)) n
          (eNB y) := by
    dsimp only [ePB, eNB, moduleOverCohomologyAddEquiv,
      AddEquiv.trans_apply]
    rw [Submission.AffineAcyclicity.openImmersionPushforwardAddEquiv_naturality]
    exact Submission.AffineAcyclicity.sheafHCongr_naturality
      (Submission.AffineAcyclicity.overSheafEquivRestrict B N)
      (Submission.AffineAcyclicity.overSheafEquivRestrict B P)
      (B.sheafEquivOver.functor.map gB)
      ((SheafOfModules.toSheaf (B : Scheme).ringCatSheaf).map
        ((Scheme.Modules.restrictFunctor B.ι).map g))
      (overSheafEquivRestrict_naturality g B) n
      (Submission.AffineAcyclicity.openImmersionPushforwardAddEquiv
        B (N.sheaf.over B) n y)
  have hg :
      ((Opens.grothendieckTopology S).overMapPullback
        AddCommGrpCat (homOfLE h)).map gA ≫
          (P.sheaf.pushforwardOverMapIso (homOfLE h)).hom =
        (N.sheaf.pushforwardOverMapIso (homOfLE h)).hom ≫ gB :=
    Submission.CohomologyRestriction.overPullbackMapIso_naturality
      (homOfLE h) g₀
  change ePB
      (Submission.CohomologyRestriction.restrictionAddHom
        (homOfLE h) P.sheaf n
        (ePA.symm
          (Sheaf.H.map
            ((SheafOfModules.toSheaf (A : Scheme).ringCatSheaf).map
              ((Scheme.Modules.restrictFunctor A.ι).map g)) n x))) =
    Sheaf.H.map
      ((SheafOfModules.toSheaf (B : Scheme).ringCatSheaf).map
        ((Scheme.Modules.restrictFunctor B.ι).map g)) n
      (eNB
        (Submission.CohomologyRestriction.restrictionAddHom
          (homOfLE h) N.sheaf n x₀))
  rw [hA]
  rw [Submission.CohomologyRestriction.restrictionAddHom_map
    (homOfLE h) n gA gB hg x₀]
  exact hB _

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
theorem moduleCohomologyRestrictionAddHom_local_naturality
    {S : Scheme.{0}} {N P : S.Modules} (n : ℕ)
    {A B : S.Opens} (h : B ≤ A)
    (gA :
      (Scheme.Modules.restrictFunctor A.ι).obj N ⟶
        (Scheme.Modules.restrictFunctor A.ι).obj P)
    (gB :
      (Scheme.Modules.restrictFunctor B.ι).obj N ⟶
        (Scheme.Modules.restrictFunctor B.ι).obj P)
    (gU : N.sheaf.over A ⟶ P.sheaf.over A)
    (gV : N.sheaf.over B ⟶ P.sheaf.over B)
    (hA :
      A.sheafEquivOver.functor.map gU ≫
          (Submission.AffineAcyclicity.overSheafEquivRestrict A P).hom =
        (Submission.AffineAcyclicity.overSheafEquivRestrict A N).hom ≫
          (SheafOfModules.toSheaf (A : Scheme).ringCatSheaf).map gA)
    (hB :
      B.sheafEquivOver.functor.map gV ≫
          (Submission.AffineAcyclicity.overSheafEquivRestrict B P).hom =
        (Submission.AffineAcyclicity.overSheafEquivRestrict B N).hom ≫
          (SheafOfModules.toSheaf (B : Scheme).ringCatSheaf).map gB)
    (hrestrict :
      ((Opens.grothendieckTopology S).overMapPullback
          AddCommGrpCat (homOfLE h)).map gU ≫
          (P.sheaf.pushforwardOverMapIso (homOfLE h)).hom =
        (N.sheaf.pushforwardOverMapIso (homOfLE h)).hom ≫ gV)
    (x : ((Scheme.Modules.restrictFunctor A.ι).obj N).sheaf.H n) :
    moduleCohomologyRestrictionAddHom P n h
        (Sheaf.H.map
          ((SheafOfModules.toSheaf (A : Scheme).ringCatSheaf).map gA)
          n x) =
      Sheaf.H.map
        ((SheafOfModules.toSheaf (B : Scheme).ringCatSheaf).map gB)
        n (moduleCohomologyRestrictionAddHom N n h x) := by
  let eNA := moduleOverCohomologyAddEquiv N n A
  let ePA := moduleOverCohomologyAddEquiv P n A
  let eNB := moduleOverCohomologyAddEquiv N n B
  let ePB := moduleOverCohomologyAddEquiv P n B
  let x₀ := eNA.symm x
  have hForwardA :
      ePA (Sheaf.H.map gU n x₀) =
        Sheaf.H.map
          ((SheafOfModules.toSheaf (A : Scheme).ringCatSheaf).map gA)
          n (eNA x₀) := by
    dsimp only [ePA, eNA, moduleOverCohomologyAddEquiv,
      AddEquiv.trans_apply]
    rw [Submission.AffineAcyclicity.openImmersionPushforwardAddEquiv_naturality]
    exact Submission.AffineAcyclicity.sheafHCongr_naturality
      (Submission.AffineAcyclicity.overSheafEquivRestrict A N)
      (Submission.AffineAcyclicity.overSheafEquivRestrict A P)
      (A.sheafEquivOver.functor.map gU)
      ((SheafOfModules.toSheaf (A : Scheme).ringCatSheaf).map gA)
      hA n
      (Submission.AffineAcyclicity.openImmersionPushforwardAddEquiv
        A (N.sheaf.over A) n x₀)
  have hUpper :
      ePA.symm
          (Sheaf.H.map
            ((SheafOfModules.toSheaf (A : Scheme).ringCatSheaf).map gA)
            n x) =
        Sheaf.H.map gU n x₀ := by
    apply ePA.injective
    rw [ePA.apply_symm_apply]
    calc
      Sheaf.H.map
          ((SheafOfModules.toSheaf (A : Scheme).ringCatSheaf).map gA)
          n x =
        Sheaf.H.map
          ((SheafOfModules.toSheaf (A : Scheme).ringCatSheaf).map gA)
          n (eNA x₀) := by
            exact congrArg _ (eNA.apply_symm_apply x).symm
      _ = ePA (Sheaf.H.map gU n x₀) := hForwardA.symm
  have hLower (y : (N.sheaf.over B).H n) :
      ePB (Sheaf.H.map gV n y) =
        Sheaf.H.map
          ((SheafOfModules.toSheaf (B : Scheme).ringCatSheaf).map gB)
          n (eNB y) := by
    dsimp only [ePB, eNB, moduleOverCohomologyAddEquiv,
      AddEquiv.trans_apply]
    rw [Submission.AffineAcyclicity.openImmersionPushforwardAddEquiv_naturality]
    exact Submission.AffineAcyclicity.sheafHCongr_naturality
      (Submission.AffineAcyclicity.overSheafEquivRestrict B N)
      (Submission.AffineAcyclicity.overSheafEquivRestrict B P)
      (B.sheafEquivOver.functor.map gV)
      ((SheafOfModules.toSheaf (B : Scheme).ringCatSheaf).map gB)
      hB n
      (Submission.AffineAcyclicity.openImmersionPushforwardAddEquiv
        B (N.sheaf.over B) n y)
  change ePB
      (Submission.CohomologyRestriction.restrictionAddHom
        (homOfLE h) P.sheaf n
        (ePA.symm
          (Sheaf.H.map
            ((SheafOfModules.toSheaf (A : Scheme).ringCatSheaf).map gA)
            n x))) =
    Sheaf.H.map
      ((SheafOfModules.toSheaf (B : Scheme).ringCatSheaf).map gB)
      n
      (eNB
        (Submission.CohomologyRestriction.restrictionAddHom
          (homOfLE h) N.sheaf n x₀))
  rw [hUpper]
  rw [Submission.CohomologyRestriction.restrictionAddHom_map
    (homOfLE h) n gU gV hrestrict x₀]
  exact hLower _

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem hPrimeRestrictAddEquiv_restrict
    {S : Scheme.{0}} (N : S.Modules) (n : ℕ)
    {A B : S.Opens} (h : B ≤ A) (x : N.sheaf.H' n A) :
    hPrimeRestrictAddEquiv N n B
        (((N.sheaf.cohomologyPresheaf n).map (homOfLE h).op).hom x) =
      moduleCohomologyRestrictionAddHom N n h
        (hPrimeRestrictAddEquiv N n A x) := by
  change moduleOverCohomologyAddEquiv N n B
      (SheafCohomology.hPrimeAddEquivOver
        (Opens.grothendieckTopology S) N.sheaf n B
        (((N.sheaf.cohomologyPresheaf n).map (homOfLE h).op).hom x)) =
    moduleOverCohomologyAddEquiv N n B
      (Submission.CohomologyRestriction.restrictionAddHom
        (homOfLE h) N.sheaf n
        ((moduleOverCohomologyAddEquiv N n A).symm
          (hPrimeRestrictAddEquiv N n A x)))
  rw [Submission.CohomologyRestriction.hPrimeAddEquivOver_restrict]
  have hx :
      (moduleOverCohomologyAddEquiv N n A).symm
          (hPrimeRestrictAddEquiv N n A x) =
        SheafCohomology.hPrimeAddEquivOver
          (Opens.grothendieckTopology S) N.sheaf n A x := by
    exact (moduleOverCohomologyAddEquiv N n A).symm_apply_apply
      (SheafCohomology.hPrimeAddEquivOver
        (Opens.grothendieckTopology S) N.sheaf n A x)
  rw [hx]

theorem moduleOverCohomologyAddEquiv_restrict
    {S : Scheme.{0}} (N : S.Modules) (n : ℕ)
    {A B : S.Opens} (h : B ≤ A) (x : (N.sheaf.over A).H n) :
    moduleOverCohomologyAddEquiv N n B
        (Submission.CohomologyRestriction.restrictionAddHom
          (homOfLE h) N.sheaf n x) =
      moduleCohomologyRestrictionAddHom N n h
        (moduleOverCohomologyAddEquiv N n A x) := by
  change _ =
    moduleOverCohomologyAddEquiv N n B
      (Submission.CohomologyRestriction.restrictionAddHom
        (homOfLE h) N.sheaf n
        ((moduleOverCohomologyAddEquiv N n A).symm
          (moduleOverCohomologyAddEquiv N n A x)))
  rw [(moduleOverCohomologyAddEquiv N n A).symm_apply_apply]

theorem moduleCohomologyRestrictionAddHom_apply
    {S : Scheme.{0}} (N : S.Modules) (n : ℕ)
    {A B : S.Opens} (h : B ≤ A)
    (x : ((Scheme.Modules.restrictFunctor A.ι).obj N).sheaf.H n) :
    moduleCohomologyRestrictionAddHom N n h x =
      moduleOverCohomologyAddEquiv N n B
        (Submission.CohomologyRestriction.restrictionAddHom
          (homOfLE h) N.sheaf n
          ((moduleOverCohomologyAddEquiv N n A).symm x)) :=
  rfl

theorem moduleCohomologyRestrictionAddHom_symm_apply
    {S : Scheme.{0}} (N : S.Modules) (n : ℕ)
    {A B : S.Opens} (h : B ≤ A)
    (x : ((Scheme.Modules.restrictFunctor A.ι).obj N).sheaf.H n) :
    (moduleOverCohomologyAddEquiv N n B).symm
        (moduleCohomologyRestrictionAddHom N n h x) =
      Submission.CohomologyRestriction.restrictionAddHom
        (homOfLE h) N.sheaf n
        ((moduleOverCohomologyAddEquiv N n A).symm x) := by
  apply (moduleOverCohomologyAddEquiv N n B).injective
  rw [(moduleOverCohomologyAddEquiv N n B).apply_symm_apply]
  rfl

end Submission.HigherDirectImage
