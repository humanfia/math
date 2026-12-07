import Submission.ProjectiveProjectionFormulaLocalTransfer

open CategoryTheory AlgebraicGeometry MonoidalCategory TopologicalSpace Opposite

namespace Submission.ProjectiveProjectionFormula.Global

noncomputable section

variable (R : Type) [CommRing R] (N : ℕ)
variable {X : Scheme.{0}}
variable (i : X ⟶ Submission.ProjectiveSpace.scheme R N)
variable (M : X.Modules) (d : ℤ)

local instance (Z : Scheme.{0}) (U : Z.Opens) :
    CommRing (Z.ringCatSheaf.obj.obj (.op U)) := by
  change CommRing (Z.sheaf.obj.obj (.op U))
  infer_instance

noncomputable local instance (Z : Scheme.{0}) (U : Z.Opens) :
    MonoidalCategoryStruct (ModuleCat (Z.ringCatSheaf.obj.obj (.op U))) :=
  ModuleCat.MonoidalCategory.instMonoidalCategoryStruct

noncomputable local instance (Z : Scheme.{0}) (U : Z.Opens) :
    MonoidalCategory (ModuleCat (Z.ringCatSheaf.obj.obj (.op U))) :=
  ModuleCat.monoidalCategory

noncomputable local instance (Z : Scheme.{0}) :
    MonoidalCategory Z.PresheafOfModules :=
  PresheafOfModulesOfCommRing.monoidalCategory (R := Z.sheaf.obj)

private abbrev Y := Submission.ProjectiveSpace.scheme R N
private abbrev O : (Y R N).Modules :=
  Submission.ProjectiveSpace.twist R N d
private abbrev F : (Y R N).PresheafOfModules :=
  ((Scheme.Modules.pushforward i).obj M).val ⊗ (O R N d).val
private abbrev G : (Y R N).PresheafOfModules :=
  Submission.ProjectiveProjectionFormulaFactors.pushedPullbackTensorPresheaf
    i M (O R N d)
private abbrev A :=
  PresheafOfModules.toPresheaf (Y R N).ringCatSheaf.obj
private abbrev T :
    (A R N).obj (F R N i M d) ⟶ (A R N).obj (G R N i M d) :=
  (A R N).map
    (Submission.ProjectiveProjectionFormulaFactors.tensorFactor
      i M (O R N d))

private lemma chartNeighborhood
    (U : (Y R N).Opens) (x : Y R N) (hx : x ∈ U) :
    ∃ (j : Fin (N + 1))
      (V : (Submission.ProjectiveSpace.standardOpen R N j : Scheme).Opens),
      (Submission.ProjectiveSpace.standardOpen R N j).ι ''ᵁ V ≤ U ∧
      x ∈ (Submission.ProjectiveSpace.standardOpen R N j).ι ''ᵁ V := by
  have hxTop :
      x ∈ ⨆ j, Submission.ProjectiveSpace.standardOpen R N j := by
    rw [Submission.ProjectiveSpace.iSup_standardOpen]
    trivial
  obtain ⟨j, hxj⟩ := Opens.mem_iSup.mp hxTop
  let S := Submission.ProjectiveSpace.standardOpen R N j
  let V : (S : Scheme).Opens := S.ι ⁻¹ᵁ U
  let W : (Y R N).Opens := S.ι ''ᵁ V
  have hW : W = S ⊓ U := by
    simpa [W, V, Scheme.Opens.opensRange_ι] using
      S.ι.image_preimage_eq_opensRange_inf U
  refine ⟨j, V, ?_, ?_⟩
  · change W ≤ U
    rw [hW]
    exact inf_le_right
  · change x ∈ W
    rw [hW]
    exact ⟨hxj, hx⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem tensorFactor_isLocallyInjective :
    PresheafOfModules.IsLocallyInjective
      (Opens.grothendieckTopology (Y R N))
      (Submission.ProjectiveProjectionFormulaFactors.tensorFactor
        i M (O R N d)) := by
  change Presheaf.IsLocallyInjective
    (Opens.grothendieckTopology (Y R N)) (T R N i M d)
  constructor
  intro U s t h x hx
  obtain ⟨j, V, hWU, hxW⟩ :=
    chartNeighborhood R N U.unop x hx
  let W := (Submission.ProjectiveSpace.standardOpen R N j).ι ''ᵁ V
  let k := (homOfLE hWU).op
  refine ⟨W, homOfLE hWU, ?_, hxW⟩
  have hbij :=
    Submission.ProjectiveProjectionFormula.LocalTransfer.tensorFactorApp_bijective_on_chart
      R N i M d j V
  change
    ((A R N).obj (F R N i M d)).map k s =
      ((A R N).obj (F R N i M d)).map k t
  apply hbij.1
  have hs :
      (T R N i M d).app (.op W)
          (((A R N).obj (F R N i M d)).map k s) =
        ((A R N).obj (G R N i M d)).map k
          ((T R N i M d).app U s) :=
    CategoryTheory.congr_fun ((T R N i M d).naturality k) s
  have ht :
      (T R N i M d).app (.op W)
          (((A R N).obj (F R N i M d)).map k t) =
        ((A R N).obj (G R N i M d)).map k
          ((T R N i M d).app U t) :=
    CategoryTheory.congr_fun ((T R N i M d).naturality k) t
  calc
    (T R N i M d).app (.op W)
        (((A R N).obj (F R N i M d)).map k s) =
      ((A R N).obj (G R N i M d)).map k
        ((T R N i M d).app U s) := hs
    _ = ((A R N).obj (G R N i M d)).map k
        ((T R N i M d).app U t) :=
      congrArg (fun z => ((A R N).obj (G R N i M d)).map k z) h
    _ = (T R N i M d).app (.op W)
        (((A R N).obj (F R N i M d)).map k t) := ht.symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem tensorFactor_isLocallySurjective :
    PresheafOfModules.IsLocallySurjective
      (Opens.grothendieckTopology (Y R N))
      (Submission.ProjectiveProjectionFormulaFactors.tensorFactor
        i M (O R N d)) := by
  change TopCat.Presheaf.IsLocallySurjective (T R N i M d)
  rw [TopCat.Presheaf.isLocallySurjective_iff (T R N i M d)]
  intro U t x hx
  obtain ⟨j, V, hWU, hxW⟩ :=
    chartNeighborhood R N U x hx
  let W := (Submission.ProjectiveSpace.standardOpen R N j).ι ''ᵁ V
  let k := (homOfLE hWU).op
  have hbij :=
    Submission.ProjectiveProjectionFormula.LocalTransfer.tensorFactorApp_bijective_on_chart
      R N i M d j V
  obtain ⟨s, hs⟩ :=
    hbij.2 (((A R N).obj (G R N i M d)).map k t)
  refine ⟨W, hWU, ⟨s, ?_⟩, hxW⟩
  exact hs

end

end Submission.ProjectiveProjectionFormula.Global
