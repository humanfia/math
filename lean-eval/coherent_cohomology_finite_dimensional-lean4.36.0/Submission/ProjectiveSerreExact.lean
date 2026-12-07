import Submission.ProjectiveSerreLocal

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  TopologicalSpace Opposite

namespace Submission.ProjectiveSerre.TwistMultiplication

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

variable (R : Type) [CommRing R] (N : ℕ)

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] MvPolynomial.algebraMvPolynomial

noncomputable local instance :
    MonoidalCategory
      (Submission.ProjectiveSpace.scheme R N).PresheafOfModules :=
  PresheafOfModulesOfCommRing.monoidalCategory
    (R := (Submission.ProjectiveSpace.scheme R N).sheaf.obj)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem tensorPresheafHom_chartLocalLift
    {M P : (Submission.ProjectiveSpace.scheme R N).PresheafOfModules}
    (f : M ⟶ P)
    [PresheafOfModules.IsLocallySurjective
      (Opens.grothendieckTopology
        (Submission.ProjectiveSpace.scheme R N)) f]
    (d : ℤ)
    (q : MvPolynomial (Fin (N + 1)) R)
    (hq : q ∈ Submission.ProjectiveSpace.homogeneousPieces R N 1)
    {U : Opens (Submission.ProjectiveSpace.scheme R N)}
    (hU : U ≤ Proj.basicOpen
      (Submission.ProjectiveSpace.homogeneousPieces R N) q)
    (y : (tensorPresheafObj R N P d).obj (op U))
    (x : Submission.ProjectiveSpace.scheme R N) (hx : x ∈ U) :
    ∃ (W : Opens (Submission.ProjectiveSpace.scheme R N)) (g : W ⟶ U),
      (∃ m, f.app (op W) m =
        P.map g.op ((moduleTwistIso R N (P.obj (op U)) d q hq hU).hom y)) ∧
      x ∈ W := by
  let X := Submission.ProjectiveSpace.scheme R N
  let J := Opens.grothendieckTopology X
  let A := PresheafOfModules.toPresheaf X.ringCatSheaf.obj
  let EP := moduleTwistIso R N (P.obj (op U)) d q hq hU
  exact (Presheaf.imageSieve_mem J (A.map f) (EP.hom y)) x hx

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma tensorPresheafHom_chartLift
    {M P : (Submission.ProjectiveSpace.scheme R N).PresheafOfModules}
    (f : M ⟶ P) (d : ℤ)
    (q : MvPolynomial (Fin (N + 1)) R)
    (hq : q ∈ Submission.ProjectiveSpace.homogeneousPieces R N 1)
    {U W : Opens (Submission.ProjectiveSpace.scheme R N)}
    (l : W ⟶ U)
    (hU : U ≤ Proj.basicOpen
      (Submission.ProjectiveSpace.homogeneousPieces R N) q)
    (y : (tensorPresheafObj R N P d).obj (op U))
    (m : M.obj (op W))
    (hm : f.app (op W) m =
      P.map l.op ((moduleTwistIso R N (P.obj (op U)) d q hq hU).hom y)) :
    (tensorPresheafHom R N f d).app (op W)
        ((moduleTwistIso R N (M.obj (op W)) d q hq
          (le_trans (leOfHom l) hU)).inv m) =
      (tensorPresheafObj R N P d).map l.op y := by
  let target := tensorPresheafObj R N P d
  let EW := moduleTwistIso R N (M.obj (op W)) d
    q hq (le_trans (leOfHom l) hU)
  let EWP := moduleTwistIso R N (P.obj (op W)) d
    q hq (le_trans (leOfHom l) hU)
  apply (ConcreteCategory.bijective_of_isIso EWP.hom).injective
  have hnat := moduleTwistIso_naturality R N (f.app (op W)) d
    q hq (le_trans (leOfHom l) hU)
  have hleft := congrArg (fun k => k.hom.toFun (EW.inv m)) hnat
  have hEW :
      (ConcreteCategory.hom EW.hom) ((ConcreteCategory.hom EW.inv) m) = m :=
    EW.inv_hom_id_apply m
  change
    EWP.hom
        ((tensorPresheafHom R N f d).app (op W) (EW.inv m)) =
      f.app (op W) (EW.hom (EW.inv m)) at hleft
  rw [hEW] at hleft
  have hrestrict := moduleTwistIso_restriction R N P d
    q hq l hU (le_trans (leOfHom l) hU) y
  calc
    _ = f.app (op W) m := hleft
    _ = P.map l.op
        ((moduleTwistIso R N (P.obj (op U)) d q hq hU).hom y) := hm
    _ = EWP.hom (target.map l.op y) := hrestrict.symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem tensorPresheafHom_chartLocalPreimage
    {M P : (Submission.ProjectiveSpace.scheme R N).PresheafOfModules}
    (f : M ⟶ P)
    [PresheafOfModules.IsLocallySurjective
      (Opens.grothendieckTopology
        (Submission.ProjectiveSpace.scheme R N)) f]
    (d : ℤ)
    (q : MvPolynomial (Fin (N + 1)) R)
    (hq : q ∈ Submission.ProjectiveSpace.homogeneousPieces R N 1)
    {U : Opens (Submission.ProjectiveSpace.scheme R N)}
    (hU : U ≤ Proj.basicOpen
      (Submission.ProjectiveSpace.homogeneousPieces R N) q)
    (y : (tensorPresheafObj R N P d).obj (op U))
    (x : Submission.ProjectiveSpace.scheme R N) (hx : x ∈ U) :
    ∃ (W : Opens (Submission.ProjectiveSpace.scheme R N)) (g : W ⟶ U),
      (∃ s, (tensorPresheafHom R N f d).app (op W) s =
        (tensorPresheafObj R N P d).map g.op y) ∧
      x ∈ W := by
  obtain ⟨W, l, ⟨m, hm⟩, hxW⟩ :=
    tensorPresheafHom_chartLocalLift R N f d q hq hU y x hx
  let EW := moduleTwistIso R N (M.obj (op W)) d
    q hq (le_trans (leOfHom l) hU)
  exact ⟨W, l, ⟨EW.inv m,
    tensorPresheafHom_chartLift R N f d q hq l hU y m hm⟩, hxW⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem tensorPresheafHom_localPreimage
    {M P : (Submission.ProjectiveSpace.scheme R N).PresheafOfModules}
    (f : M ⟶ P)
    [PresheafOfModules.IsLocallySurjective
      (Opens.grothendieckTopology
        (Submission.ProjectiveSpace.scheme R N)) f]
    (d : ℤ)
    (U : Opens (Submission.ProjectiveSpace.scheme R N))
    (y : (tensorPresheafObj R N P d).obj (op U))
    (x : Submission.ProjectiveSpace.scheme R N) (hx : x ∈ U) :
    ∃ (W : Opens (Submission.ProjectiveSpace.scheme R N)) (g : W ⟶ U),
      (∃ s, (tensorPresheafHom R N f d).app (op W) s =
        (tensorPresheafObj R N P d).map g.op y) ∧
      x ∈ W := by
  let target := tensorPresheafObj R N P d
  have hxTop : x ∈ ⨆ i, Submission.ProjectiveSpace.standardOpen R N i := by
    rw [Submission.ProjectiveSpace.iSup_standardOpen]
    trivial
  obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp hxTop
  let V := U ⊓ Submission.ProjectiveSpace.standardOpen R N i
  let j : V ⟶ U := homOfLE inf_le_left
  have hVstd : V ≤ Submission.ProjectiveSpace.standardOpen R N i :=
    inf_le_right
  have hxV : x ∈ V := ⟨hx, hxi⟩
  let yV := target.map j.op y
  obtain ⟨W, l, ⟨s, hs⟩, hxW⟩ :=
    tensorPresheafHom_chartLocalPreimage R N f d
      (Submission.ProjectiveSpace.coordinate R N i)
      (Submission.ProjectiveSpace.coordinate_mem R N i)
      hVstd yV x hxV
  refine ⟨W, l ≫ j, ⟨s, ?_⟩, hxW⟩
  calc
    _ = target.map l.op yV := hs
    _ = target.map (l ≫ j).op y := by
      change target.map l.op (target.map j.op y) =
        target.map (j.op ≫ l.op) y
      have hcomp :
          target.map (j.op ≫ l.op) y =
            target.map l.op (target.map j.op y) :=
        PresheafOfModules.map_comp_apply target j.op l.op y
      exact hcomp.symm

theorem tensorPresheafHom_isLocallySurjective
    {M P : (Submission.ProjectiveSpace.scheme R N).PresheafOfModules}
    (f : M ⟶ P)
    [PresheafOfModules.IsLocallySurjective
      (Opens.grothendieckTopology
        (Submission.ProjectiveSpace.scheme R N)) f]
    (d : ℤ) :
    PresheafOfModules.IsLocallySurjective
      (Opens.grothendieckTopology
        (Submission.ProjectiveSpace.scheme R N))
      (tensorPresheafHom R N f d) := by
  constructor
  intro U y x hx
  exact tensorPresheafHom_localPreimage R N f d U y x hx

set_option maxHeartbeats 2000000 in
theorem sheafification_map_cokernelComparison_isIso
    {M P : (Submission.ProjectiveSpace.scheme R N).Modules}
    (f : M ⟶ P) :
    let X := Submission.ProjectiveSpace.scheme R N
    let F := Scheme.Modules.toPresheafOfModules X
    let L := PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
    let q := cokernelComparison f F
    IsIso (L.map q) := by
  let X := Submission.ProjectiveSpace.scheme R N
  let F := Scheme.Modules.toPresheafOfModules X
  let L := PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
  let adj :=
    PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
  let q := cokernelComparison f F
  let eM := asIso (adj.counit.app M)
  let eP := asIso (adj.counit.app P)
  have hsq : L.map (F.map f) ≫ eP.hom = eM.hom ≫ f :=
    adj.counit_naturality f
  let ec := PreservesCokernel.iso L (F.map f) ≪≫
    cokernel.mapIso (L.map (F.map f)) f eM eP hsq
  have he : L.map q ≫ adj.counit.app (cokernel f) = ec.hom := by
    rw [← cancel_epi (L.map (cokernel.π (F.map f)))]
    rw [← Category.assoc, ← L.map_comp, π_comp_cokernelComparison]
    have hcounit :
        L.map (F.map (cokernel.π f)) ≫ adj.counit.app (cokernel f) =
          adj.counit.app P ≫ cokernel.π f :=
      adj.counit_naturality (cokernel.π f)
    rw [hcounit]
    dsimp [ec]
    rw [← Category.assoc, PreservesCokernel.π_iso_hom]
    simp only [cokernel.mapIso_hom, cokernel.π_desc]
    rfl
  let hcomp : IsIso (L.map q ≫ adj.counit.app (cokernel f)) := by
    rw [he]
    infer_instance
  let hcounitIso : IsIso (adj.counit.app (cokernel f)) :=
    (asIso (adj.counit.app (cokernel f))).isIso_hom
  exact @IsIso.of_isIso_comp_right _ _ _ _ _
    (L.map q) (adj.counit.app (cokernel f)) hcounitIso hcomp

theorem cokernelComparison_isLocallyInjective
    {M P : (Submission.ProjectiveSpace.scheme R N).Modules}
    (f : M ⟶ P) :
    let X := Submission.ProjectiveSpace.scheme R N
    let F := Scheme.Modules.toPresheafOfModules X
    let J := Opens.grothendieckTopology X
    let q := cokernelComparison f F
    Presheaf.IsLocallyInjective J
      ((PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map q) := by
  let X := Submission.ProjectiveSpace.scheme R N
  let F := Scheme.Modules.toPresheafOfModules X
  let L := PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
  let J := Opens.grothendieckTopology X
  let q := cokernelComparison f F
  let qA := (PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map q
  letI : IsIso (L.map q) :=
    sheafification_map_cokernelComparison_isIso R N f
  apply (Presheaf.isLocallyInjective_presheafToSheaf_map_iff J qA).1
  change Sheaf.IsLocallyInjective
    ((SheafOfModules.toSheaf X.ringCatSheaf).map (L.map q))
  infer_instance

theorem cokernelComparison_isLocallySurjective
    {M P : (Submission.ProjectiveSpace.scheme R N).Modules}
    (f : M ⟶ P) :
    let X := Submission.ProjectiveSpace.scheme R N
    let F := Scheme.Modules.toPresheafOfModules X
    let J := Opens.grothendieckTopology X
    let q := cokernelComparison f F
    Presheaf.IsLocallySurjective J
      ((PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map q) := by
  let X := Submission.ProjectiveSpace.scheme R N
  let F := Scheme.Modules.toPresheafOfModules X
  let L := PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
  let J := Opens.grothendieckTopology X
  let q := cokernelComparison f F
  let qA := (PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map q
  letI : IsIso (L.map q) :=
    sheafification_map_cokernelComparison_isIso R N f
  apply (Presheaf.isLocallySurjective_presheafToSheaf_map_iff J qA).1
  change Sheaf.IsLocallySurjective
    ((SheafOfModules.toSheaf X.ringCatSheaf).map (L.map q))
  infer_instance

set_option maxHeartbeats 2000000 in
theorem sheafification_map_isIso_of_isLocallyBijective
    {M P : (Submission.ProjectiveSpace.scheme R N).PresheafOfModules}
    (f : M ⟶ P)
    [PresheafOfModules.IsLocallyInjective
      (Opens.grothendieckTopology
        (Submission.ProjectiveSpace.scheme R N)) f]
    [PresheafOfModules.IsLocallySurjective
      (Opens.grothendieckTopology
        (Submission.ProjectiveSpace.scheme R N)) f] :
    let X := Submission.ProjectiveSpace.scheme R N
    let L := PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
    IsIso (L.map f) := by
  let X := Submission.ProjectiveSpace.scheme R N
  let L := PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
  let J := Opens.grothendieckTopology X
  let A := PresheafOfModules.toPresheaf X.ringCatSheaf.obj
  let h := (SheafOfModules.toSheaf X.ringCatSheaf).map (L.map f)
  haveI : Sheaf.IsLocallyInjective h := by
    apply (Presheaf.isLocallyInjective_presheafToSheaf_map_iff
      J (A.map f)).2
    infer_instance
  haveI : Sheaf.IsLocallySurjective h := by
    apply (Presheaf.isLocallySurjective_presheafToSheaf_map_iff
      J (A.map f)).2
    infer_instance
  letI : Mono h := Sheaf.mono_of_isLocallyInjective h
  letI : Epi h := Sheaf.epi_of_isLocallySurjective h
  letI : IsIso h := Balanced.isIso_of_mono_of_epi h
  exact isIso_of_reflects_iso (L.map f)
    (SheafOfModules.toSheaf X.ringCatSheaf)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
theorem tensorRight_cokernelComparison_isIso
    {M P : (Submission.ProjectiveSpace.scheme R N).Modules}
    (f : M ⟶ P) (d : ℤ) :
    IsIso (cokernelComparison f
      (Submission.ProjectiveSerre.tensorRight
        (Submission.ProjectiveSpace.twist R N d))) := by
  let X := Submission.ProjectiveSpace.scheme R N
  let F := Scheme.Modules.toPresheafOfModules X
  let L := PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
  let O := (Submission.ProjectiveSpace.twist R N d).val
  letI : MonoidalCategory X.PresheafOfModules :=
    PresheafOfModulesOfCommRing.monoidalCategory (R := X.sheaf.obj)
  let TP := MonoidalCategory.tensorRight O
  letI : PreservesColimitsOfSize.{0, 0} TP := by
    change PreservesColimitsOfSize.{0, 0}
      (MonoidalCategory.tensorRight
        (show PresheafOfModules
          (X.sheaf.obj ⋙ forget₂ CommRingCat RingCat) from O))
    infer_instance
  letI : TP.PreservesZeroMorphisms := inferInstance
  let T := Submission.ProjectiveSerre.tensorRight
    (Submission.ProjectiveSpace.twist R N d)
  let q := cokernelComparison f F
  let tq := TP.map q
  haveI : PresheafOfModules.IsLocallyInjective
      (Opens.grothendieckTopology X) q := by
    change Presheaf.IsLocallyInjective (Opens.grothendieckTopology X)
      ((PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map q)
    exact cokernelComparison_isLocallyInjective R N f
  haveI : PresheafOfModules.IsLocallySurjective
      (Opens.grothendieckTopology X) q := by
    change Presheaf.IsLocallySurjective (Opens.grothendieckTopology X)
      ((PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map q)
    exact cokernelComparison_isLocallySurjective R N f
  haveI : PresheafOfModules.IsLocallyInjective
      (Opens.grothendieckTopology X) tq := by
    change PresheafOfModules.IsLocallyInjective
      (Opens.grothendieckTopology X) (tensorPresheafHom R N q d)
    exact tensorPresheafHom_isLocallyInjective R N q d
  haveI : PresheafOfModules.IsLocallySurjective
      (Opens.grothendieckTopology X) tq := by
    change PresheafOfModules.IsLocallySurjective
      (Opens.grothendieckTopology X) (tensorPresheafHom R N q d)
    exact tensorPresheafHom_isLocallySurjective R N q d
  letI : IsIso (L.map tq) :=
    sheafification_map_isIso_of_isLocallyBijective R N tq
  let raw := TP.map (F.map f)
  letI : PreservesColimit (parallelPair (F.map f) 0) TP := by
    infer_instance
  let eTP := PreservesCokernel.iso TP (F.map f)
  let eL := PreservesCokernel.iso L raw
  let e : T.obj (cokernel f) ≅ cokernel (T.map f) :=
    (asIso (L.map tq)).symm ≪≫ L.mapIso eTP ≪≫ eL
  have hcomp : cokernelComparison f T = e.inv := by
    rw [← cancel_epi (cokernel.π (T.map f))]
    rw [π_comp_cokernelComparison]
    dsimp [e]
    change L.map (TP.map (F.map (cokernel.π f))) =
      cokernel.π (L.map raw) ≫ (eL.inv ≫ L.map eTP.inv) ≫ L.map tq
    have hL :
        cokernel.π (L.map raw) ≫ eL.inv =
          L.map (cokernel.π raw) := by
      rw [← cancel_mono eL.hom, Category.assoc, eL.inv_hom_id,
        Category.comp_id]
      exact (PreservesCokernel.π_iso_hom L raw).symm
    have hTP :
        cokernel.π (TP.map (F.map f)) ≫ eTP.inv =
          TP.map (cokernel.π (F.map f)) := by
      rw [← cancel_mono eTP.hom, Category.assoc, eTP.inv_hom_id,
        Category.comp_id]
      exact (PreservesCokernel.π_iso_hom TP (F.map f)).symm
    have hTPmap :
        L.map (cokernel.π raw ≫ eTP.inv) =
          L.map (TP.map (cokernel.π (F.map f))) :=
      congrArg (fun k => L.map k) hTP
    have hq :
        TP.map (cokernel.π (F.map f)) ≫ TP.map q =
          TP.map (F.map (cokernel.π f)) := by
      rw [← TP.map_comp, π_comp_cokernelComparison]
    have hqmap :
        L.map (TP.map (cokernel.π (F.map f)) ≫ TP.map q) =
          L.map (TP.map (F.map (cokernel.π f))) :=
      congrArg (fun k => L.map k) hq
    symm
    calc
      cokernel.π (L.map raw) ≫ (eL.inv ≫ L.map eTP.inv) ≫ L.map tq =
        (cokernel.π (L.map raw) ≫ eL.inv) ≫
          L.map eTP.inv ≫ L.map tq := by
        simp only [Category.assoc]
      _ = L.map (cokernel.π raw) ≫
          L.map eTP.inv ≫ L.map tq := by rw [hL]
      _ = L.map (cokernel.π raw ≫ eTP.inv) ≫ L.map tq := by
        rw [L.map_comp]
        rfl
      _ = L.map (TP.map (cokernel.π (F.map f))) ≫
          L.map tq := by rw [hTPmap]
      _ = L.map (TP.map (cokernel.π (F.map f)) ≫ TP.map q) := by
        rw [L.map_comp]
      _ = L.map (TP.map (F.map (cokernel.π f))) := hqmap
  rw [hcomp]
  infer_instance

noncomputable instance tensorRight_preservesZeroMorphisms (d : ℤ) :
    (Submission.ProjectiveSerre.tensorRight
      (Submission.ProjectiveSpace.twist R N d)).PreservesZeroMorphisms :=
  Functor.preservesZeroMorphisms_of_additive _

noncomputable instance tensorRight_preservesCokernel (d : ℤ)
    {M P : (Submission.ProjectiveSpace.scheme R N).Modules}
    (f : M ⟶ P) :
    PreservesColimit (parallelPair f 0)
      (Submission.ProjectiveSerre.tensorRight
        (Submission.ProjectiveSpace.twist R N d)) := by
  letI : IsIso (cokernelComparison f
      (Submission.ProjectiveSerre.tensorRight
        (Submission.ProjectiveSpace.twist R N d))) :=
    tensorRight_cokernelComparison_isIso R N f d
  exact PreservesCokernel.of_iso_comparison
    (Submission.ProjectiveSerre.tensorRight
      (Submission.ProjectiveSpace.twist R N d)) f

noncomputable instance tensorRight_preservesHomology (d : ℤ) :
    (Submission.ProjectiveSerre.tensorRight
      (Submission.ProjectiveSpace.twist R N d)).PreservesHomology :=
  Functor.preservesHomology_of_preservesMonos_and_cokernels _

end

end Submission.ProjectiveSerre.TwistMultiplication
