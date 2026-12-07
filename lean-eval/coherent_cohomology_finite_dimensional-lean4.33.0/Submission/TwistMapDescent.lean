import Submission.ProjectiveGeneration
import Submission.SheafHomDescent

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

namespace Submission.ProjectiveSpace

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

attribute [local instance] Classical.propDecidable
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] MvPolynomial.algebraMvPolynomial

variable (R : Type) [CommRing R] (N : ℕ)

/-- A section on `U`, regarded as a global section of the sheaf restricted to the over-site of
`U`, by restricting it to every object over `U`. -/
noncomputable def sectionOver
    (M : (scheme R N).Modules) {U : Opens (scheme R N)} (t : Γ(M, U)) :
    (M.over U).sections :=
  PresheafOfModules.sectionsMk
    (fun V => M.presheaf.map V.unop.hom.op t)
    (fun V W f => by
      change ((M.presheaf.map V.unop.hom.op ≫
          M.presheaf.map ((Over.forget U).op.map f)).hom) t =
        (M.presheaf.map W.unop.hom.op).hom t
      rw [← M.presheaf.map_comp]
      congr 2)

/-- Evaluate an over-site global section on the terminal object of the over-site. -/
noncomputable def sectionFromOver
    (M : (scheme R N).Modules) {U : Opens (scheme R N)}
    (t : (M.over U).sections) : Γ(M, U) :=
  t.val (op (Over.mk (𝟙 U)))

@[simp]
theorem sectionOver_sectionFromOver
    (M : (scheme R N).Modules) {U : Opens (scheme R N)}
    (t : (M.over U).sections) :
    sectionOver R N M (sectionFromOver R N M t) = t := by
  apply PresheafOfModules.sections_ext
  intro V
  change M.presheaf.map V.unop.hom.op
    (t.val (op (Over.mk (𝟙 U)))) = t.val V
  exact PresheafOfModules.sections_property t
    (Over.homMk (U := V.unop) (V := Over.mk (𝟙 U)) V.unop.hom).op

/-- Evaluating `sectionOver` at a subopen is ordinary restriction of the original section. -/
@[simp]
theorem sectionOver_eval
    (M : (scheme R N).Modules) {U W : Opens (scheme R N)} (hWU : W ≤ U)
    (t : Γ(M, U)) :
    (sectionOver R N M t).val (op (Over.mk (homOfLE hWU))) =
      M.presheaf.map (homOfLE hWU).op t :=
  rfl

/-- The morphism out of a negative twist on a standard chart determined by a section. -/
noncomputable def chartTwistMap
    (M : (scheme R N).Modules) (D : ℕ) (j : Fin (N + 1))
    (t : Γ(M, standardOpen R N j)) :
    (twist R N (-(D : ℤ))).over (standardOpen R N j) ⟶
      M.over (standardOpen R N j) :=
  (Submission.ProjectiveTwist.trivializeOverIso
      (homogeneousPieces R N) (-(D : ℤ)) (coordinate R N j)
        (coordinate_mem R N j)).hom ≫
    (SheafOfModules.overFunctor (scheme R N).ringCatSheaf
      (standardOpen R N j)).map
        (Submission.ProjectiveTwist.zeroSheafIso
          (homogeneousPieces R N)).hom ≫
    (M.over (standardOpen R N j)).unitHomEquiv.symm
      (sectionOver R N M t)

/-- After the standard trivialization, `chartTwistMap` is the free map determined by `t`. -/
@[reassoc (attr := simp)]
theorem twistLocalFreeIso_hom_chartTwistMap
    (M : (scheme R N).Modules) (D : ℕ) (j : Fin (N + 1))
    (t : Γ(M, standardOpen R N j)) :
    (twistLocalFreeIso R N (-(D : ℤ)) j).hom ≫
        chartTwistMap R N M D j t =
      (M.over (standardOpen R N j)).freeHomEquiv.symm
        (fun _ : PUnit => sectionOver R N M t) := by
  set_option backward.defeqAttrib.useBackward true in
  set_option backward.isDefEq.respectTransparency false in
    let eT := Submission.ProjectiveTwist.trivializeOverIso
      (homogeneousPieces R N) (-(D : ℤ)) (coordinate R N j)
        (coordinate_mem R N j)
    let eZ := (SheafOfModules.overFunctor (scheme R N).ringCatSheaf
      (standardOpen R N j)).mapIso
        (Submission.ProjectiveTwist.zeroSheafIso (homogeneousPieces R N))
    let eU := Limits.coproductUniqueIso
      (fun _ : PUnit => SheafOfModules.unit
        ((scheme R N).ringCatSheaf.over (standardOpen R N j)))
    let q := (M.over (standardOpen R N j)).unitHomEquiv.symm
      (sectionOver R N M t)
    change eU.hom ≫ eZ.inv ≫ eT.inv ≫ eT.hom ≫ eZ.hom ≫ q = _
    rw [Iso.inv_hom_id_assoc]
    rw [Iso.inv_hom_id_assoc]
    apply (M.over (standardOpen R N j)).freeHomEquiv.injective
    funext u
    rw [SheafOfModules.freeHomEquiv_comp_apply, Equiv.apply_symm_apply]
    change (M.over (standardOpen R N j)).unitHomEquiv
      ((SheafOfModules.ιFree u ≫ eU.hom) ≫ q) = sectionOver R N M t
    cases u
    have hu : SheafOfModules.ιFree PUnit.unit ≫ eU.hom = 𝟙 _ := by
      dsimp [SheafOfModules.ιFree, eU]
      simp
    rw [hu, Category.id_comp]
    simp [q]

/-- The distinguished free generator is sent to the section defining `chartTwistMap`. -/
@[simp]
theorem chartTwistMap_generator
    (M : (scheme R N).Modules) (D : ℕ) (j : Fin (N + 1))
    (t : Γ(M, standardOpen R N j)) :
    (M.over (standardOpen R N j)).freeHomEquiv
        ((twistLocalFreeIso R N (-(D : ℤ)) j).hom ≫
          chartTwistMap R N M D j t) PUnit.unit = sectionOver R N M t := by
  simp

/-- On a subopen of the chart, the distinguished generator maps to the restriction of `t`. -/
@[simp]
theorem chartTwistMap_generator_eval
    (M : (scheme R N).Modules) (D : ℕ) (j : Fin (N + 1))
    (t : Γ(M, standardOpen R N j)) {W : Opens (scheme R N)}
    (hWj : W ≤ standardOpen R N j) :
    ((M.over (standardOpen R N j)).freeHomEquiv
        ((twistLocalFreeIso R N (-(D : ℤ)) j).hom ≫
          chartTwistMap R N M D j t) PUnit.unit).val
          (op (Over.mk (homOfLE hWj))) =
      M.presheaf.map (homOfLE hWj).op t := by
  simp

/-- Direct overlap compatibility for the chart maps determined by `t`. -/
abbrev ChartTwistMapsCompatible
    (M : (scheme R N).Modules) (D : ℕ)
    (t : ∀ j, Γ(M, standardOpen R N j)) : Prop :=
  Submission.SheafHomDescent.Compatible (standardOpen R N)
    (fun j => chartTwistMap R N M D j (t j))
set_option maxHeartbeats 1000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma negativeTwistGeneratorTransition
    (D : ℕ) (j k : Fin (N + 1)) (W : Opens (scheme R N))
    (hWj : W ≤ standardOpen R N j) (hWk : W ≤ standardOpen R N k) :
    Submission.ProjectiveTwist.zeroSectionsLinearEquiv
        (homogeneousPieces R N) (op W)
      (Submission.ProjectiveTwist.trivializeLinearEquiv
        (homogeneousPieces R N) (-(D : ℤ)) (coordinate R N k)
          (coordinate_mem R N k) hWk
        (Submission.ProjectiveTwist.generatorSection
          (homogeneousPieces R N) (-(D : ℤ)) (coordinate R N j)
            (coordinate_mem R N j) hWj)) =
      ((scheme R N).presheaf.map (homOfLE hWj).op
        (standardCoordinateRatioSection R N k j)) ^ D := by
  change Opens (ProjectiveSpectrum.top (homogeneousPieces R N)) at W
  apply Proj.ext
  funext p
  apply HomogeneousLocalization.val_injective
    (show ProjectiveSpectrum (homogeneousPieces R N) from p.1).asHomogeneousIdeal.toIdeal.primeCompl
  change (Submission.ProjectiveTwist.zeroLift (homogeneousPieces R N)
      ((Submission.ProjectiveTwist.trivializeLinearEquiv
        (homogeneousPieces R N) (-(D : ℤ)) (coordinate R N k)
          (coordinate_mem R N k) hWk)
        (Submission.ProjectiveTwist.generatorSection
          (homogeneousPieces R N) (-(D : ℤ)) (coordinate R N j)
            (coordinate_mem R N j) hWj)) p).val = _
  rw [Submission.ProjectiveTwist.zeroLift_val]
  change ((Submission.ProjectiveTwist.trivializeToZero
    (homogeneousPieces R N) (-(D : ℤ)) (coordinate R N k)
      (coordinate_mem R N k) hWk).toFun
      (Submission.ProjectiveTwist.generatorSection
        (homogeneousPieces R N) (-(D : ℤ)) (coordinate R N j)
          (coordinate_mem R N j) hWj)).1 p = _
  rw [Submission.ProjectiveTwist.trivializeToZero_apply]
  rw [Submission.ProjectiveTwist.generatorSection_apply]
  change _ = HomogeneousLocalization.val
    (((scheme R N).presheaf.map (homOfLE hWj).op
      (standardCoordinateRatioSection R N k j)) ^ D |>.1 p)
  rw [Proj.pow_apply, HomogeneousLocalization.val_pow]
  simp only [Submission.ProjectiveTwist.generatorValue,
    Submission.ProjectiveTwist.basicOpenPower, neg_neg,
    Int.toNat_natCast, Int.toNat_neg_natCast, pow_zero, Submonoid.coe_one]
  simp only [standardCoordinateRatioSection,
    standardChartScalarSection_eq_awayToSection]
  let pj : ProjectiveSpectrum.basicOpen
      (homogeneousPieces R N) (coordinate R N j) :=
    ⟨(show ProjectiveSpectrum (homogeneousPieces R N) from p.1), hWj p.2⟩
  change Localization.mk 1 _ * Localization.mk _ 1 =
    (HomogeneousLocalization.mapId (homogeneousPieces R N)
      (Submonoid.powers_le.mpr pj.2)
      (standardCoordinateRatio R N k j)).val ^ D
  simp only [HomogeneousLocalization.mapId, standardCoordinateRatio,
    HomogeneousLocalization.Away.mk, HomogeneousLocalization.map_mk,
    HomogeneousLocalization.val_mk, GradedRingHom.id_apply, pow_one,
    Localization.mk_pow]
  rw [Localization.mk_mul]
  simp only [one_mul, mul_one]
  change Localization.mk (coordinate R N k ^ D) _ = _
  rfl
set_option backward.isDefEq.respectTransparency.types true in
set_option backward.isDefEq.respectTransparency true in
set_option backward.defeqAttrib.useBackward false in
theorem chartTwistMapsCompatible_of_transition (M : (scheme R N).Modules) [M.IsQuasicoherent]
    (D : ℕ) (t : ∀ j, Γ(M, standardOpen R N j))
    (ht : ∀ j k,
      M.presheaf.map (homOfLE (show
        standardOpen R N j ⊓ standardOpen R N k ≤ standardOpen R N j
          from inf_le_left)).op (t j) =
      (standardCoordinateRatioOverlapSection R N k k j) ^ D •
        M.presheaf.map (homOfLE (show
          standardOpen R N j ⊓ standardOpen R N k ≤ standardOpen R N k
            from inf_le_right)).op (t k)) :
    ChartTwistMapsCompatible R N M D t := by
  intro j k W hWj hWk
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  dsimp [Submission.SheafHomDescent.overApp, chartTwistMap]
  let aj : Γ(scheme R N, W) :=
    Submission.ProjectiveTwist.zeroSectionsLinearEquiv
      (homogeneousPieces R N) (op W)
        (Submission.ProjectiveTwist.trivializeLinearEquiv
          (homogeneousPieces R N) (-(D : ℤ)) (coordinate R N j)
            (coordinate_mem R N j) hWj x)
  let ak : Γ(scheme R N, W) :=
    Submission.ProjectiveTwist.zeroSectionsLinearEquiv
      (homogeneousPieces R N) (op W)
        (Submission.ProjectiveTwist.trivializeLinearEquiv
          (homogeneousPieces R N) (-(D : ℤ)) (coordinate R N k)
            (coordinate_mem R N k) hWk x)
  change aj • M.presheaf.map (homOfLE hWj).op (t j) =
    ak • M.presheaf.map (homOfLE hWk).op (t k)
  let O := standardOpen R N j ⊓ standardOpen R N k
  let hWO : W ≤ O := le_inf hWj hWk
  have htW := congrArg (fun z => M.presheaf.map (homOfLE hWO).op z) (ht j k)
  erw [M.map_smul] at htW
  have htW' :
      M.presheaf.map (homOfLE hWj).op (t j) =
        (((scheme R N).presheaf.map (homOfLE hWj).op
          (standardCoordinateRatioSection R N k j)) ^ D) •
          M.presheaf.map (homOfLE hWk).op (t k) := by
    simp only [standardCoordinateRatioOverlapSection, map_pow,
      ← ConcreteCategory.comp_apply, ← M.presheaf.map_comp,
      ← (scheme R N).presheaf.map_comp] at htW
    convert htW using 1 <;> congr 2
  let g : Γ(scheme R N, W) :=
    Submission.ProjectiveTwist.zeroSectionsLinearEquiv
      (homogeneousPieces R N) (op W)
        (Submission.ProjectiveTwist.trivializeLinearEquiv
          (homogeneousPieces R N) (-(D : ℤ)) (coordinate R N k)
            (coordinate_mem R N k) hWk
          (Submission.ProjectiveTwist.generatorSection
            (homogeneousPieces R N) (-(D : ℤ)) (coordinate R N j)
              (coordinate_mem R N j) hWj))
  have hak := Submission.ProjectiveTwist.zeroSectionsLinearEquiv_trivialize_change
    (homogeneousPieces R N) (-(D : ℤ)) (coordinate R N j) (coordinate R N k)
      (coordinate_mem R N j) (coordinate_mem R N k) hWj hWk x
  change ak = aj * g at hak
  have hg : g = ((scheme R N).presheaf.map (homOfLE hWj).op
      (standardCoordinateRatioSection R N k j)) ^ D := by
    exact negativeTwistGeneratorTransition R N D j k W hWj hWk
  rw [hg] at hak
  rw [htW', hak, ← mul_smul]

theorem StandardTwistExtension.compatible
    {M : (scheme R N).Modules} [M.IsQuasicoherent]
    {i : Fin (N + 1)} {s : Γ(M, standardOpen R N i)}
    (E : StandardTwistExtension R N M i s) :
    ChartTwistMapsCompatible R N M E.degree E.sections :=
  chartTwistMapsCompatible_of_transition R N M E.degree E.sections E.transition

/-- Glue chartwise maps from a negative twist once their overlap compatibility is given. -/
noncomputable def glueChartTwistMaps
    (M : (scheme R N).Modules) (D : ℕ)
    (t : ∀ j, Γ(M, standardOpen R N j))
    (compat : ChartTwistMapsCompatible R N M D t) :
    twist R N (-(D : ℤ)) ⟶ M :=
  Submission.SheafHomDescent.glue
    (standardOpen R N) (iSup_standardOpen R N)
    (fun j => chartTwistMap R N M D j (t j)) compat

noncomputable def StandardTwistExtension.toTwistMap
    {M : (scheme R N).Modules} [M.IsQuasicoherent]
    {i : Fin (N + 1)} {s : Γ(M, standardOpen R N i)}
    (E : StandardTwistExtension R N M i s) :
    twist R N (-(E.degree : ℤ)) ⟶ M :=
  glueChartTwistMaps R N M E.degree E.sections E.compatible

/-- The glued map restricts to the prescribed chart map on every chart subopen. -/
@[simp]
theorem glueChartTwistMaps_app
    (M : (scheme R N).Modules) (D : ℕ)
    (t : ∀ j, Γ(M, standardOpen R N j))
    (compat : ChartTwistMapsCompatible R N M D t)
    (j : Fin (N + 1)) {W : Opens (scheme R N)}
    (hWj : W ≤ standardOpen R N j) :
    (glueChartTwistMaps R N M D t compat).val.app (op W) =
      Submission.SheafHomDescent.overApp
        (chartTwistMap R N M D j (t j)) hWj := by
  exact Submission.SheafHomDescent.glue_app
    (standardOpen R N) (iSup_standardOpen R N)
    (fun j => chartTwistMap R N M D j (t j)) compat j hWj

/-- Restricting the global twist map to its source chart recovers the prescribed chart map. -/
theorem StandardTwistExtension.over_toTwistMap_eq
    {M : (scheme R N).Modules} [M.IsQuasicoherent]
    {i : Fin (N + 1)} {s : Γ(M, standardOpen R N i)}
    (E : StandardTwistExtension R N M i s) :
    (SheafOfModules.overFunctor (scheme R N).ringCatSheaf
      (standardOpen R N i)).map E.toTwistMap =
      chartTwistMap R N M E.degree i (E.sections i) := by
  ext W x
  exact ConcreteCategory.congr_hom
    (glueChartTwistMaps_app R N M E.degree E.sections E.compatible
      i (leOfHom W.unop.hom)) x

/-- The source-chart generator of the global twist map evaluates to the original section. -/
theorem StandardTwistExtension.toTwistMap_generator
    {M : (scheme R N).Modules} [M.IsQuasicoherent]
    {i : Fin (N + 1)} {s : Γ(M, standardOpen R N i)}
    (E : StandardTwistExtension R N M i s) :
    (M.over (standardOpen R N i)).freeHomEquiv
      ((twistLocalFreeIso R N (-(E.degree : ℤ)) i).hom ≫
        (SheafOfModules.overFunctor (scheme R N).ringCatSheaf
          (standardOpen R N i)).map E.toTwistMap) PUnit.unit =
      sectionOver R N M s := by
  rw [E.over_toTwistMap_eq, chartTwistMap_generator, E.sections_source]

end

end Submission.ProjectiveSpace
