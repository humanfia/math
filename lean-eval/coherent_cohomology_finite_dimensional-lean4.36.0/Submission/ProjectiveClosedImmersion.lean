import Submission.TerminalDerived
import Submission.ProjectiveAbsolute
import Submission.ProjectiveMorphisms

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
  TensorProduct

namespace Submission.HigherDirectImage

noncomputable section

variable {X Y : Scheme.{0}}

noncomputable def compObjGlobalSectionsAddEquiv_Q
    (h : X ⟶ Y) (g : Y ⟶ Spec (CommRingCat.of ℚ))
    (M : X.Modules)
    (hpos : ∀ q : ℕ, IsZero (rightDerivedPushforward h M (q + 1)))
    (n : ℕ) :
    (obj (h ≫ g) M n).val.obj
        (.op (⊤ : (Spec (CommRingCat.of ℚ)).Opens)) ≃+
      (obj g ((Scheme.Modules.pushforward h).obj M) n).val.obj
        (.op (⊤ : (Spec (CommRingCat.of ℚ)).Opens)) := by
  let e₀ := forgetIsoRightDerivedPushforwardAddEquiv (h ≫ g) M n ⊤
  let e₁ :=
    (((sheafToPresheaf
      (Opens.grothendieckTopology (Spec (CommRingCat.of ℚ)))
      AddCommGrpCat).mapIso (compIsoOfIsZero h g M hpos n)).app
        (.op (⊤ : (Spec (CommRingCat.of ℚ)).Opens))).addCommGroupIsoToAddEquiv
  let e₂ := forgetIsoRightDerivedPushforwardAddEquiv g
    ((Scheme.Modules.pushforward h).obj M) n ⊤
  exact e₀.trans (e₁.trans e₂.symm)

noncomputable def compObjGlobalSectionsLinearEquiv_Q
    (h : X ⟶ Y) (g : Y ⟶ Spec (CommRingCat.of ℚ))
    (M : X.Modules)
    (hpos : ∀ q : ℕ, IsZero (rightDerivedPushforward h M (q + 1)))
    (n : ℕ) :
    ((moduleSpecΓFunctor (R := CommRingCat.of ℚ)).obj
      (obj (h ≫ g) M n)) ≃ₗ[ℚ]
        ((moduleSpecΓFunctor (R := CommRingCat.of ℚ)).obj
          (obj g ((Scheme.Modules.pushforward h).obj M) n)) := by
  let e := compObjGlobalSectionsAddEquiv_Q h g M hpos n
  let P := obj (h ≫ g) M n
  let Q := obj g ((Scheme.Modules.pushforward h).obj M) n
  letI : Module ℚ
      (P.val.obj (.op (⊤ : (Spec (CommRingCat.of ℚ)).Opens))) :=
    ((moduleSpecΓFunctor (R := CommRingCat.of ℚ)).obj P).isModule
  letI : Module ℚ
      (Q.val.obj (.op (⊤ : (Spec (CommRingCat.of ℚ)).Opens))) :=
    ((moduleSpecΓFunctor (R := CommRingCat.of ℚ)).obj Q).isModule
  exact e.toLinearEquiv (map_rat_smul e)

end

end Submission.HigherDirectImage

namespace Submission.ProjectiveSpace

noncomputable section

variable {X : Scheme.{0}}

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem finite_cohomology_of_closedImmersion
    (N : ℕ) (i : X ⟶ scheme ℚ N) [IsClosedImmersion i]
    (M : X.Modules) [M.IsFinitePresentation] (n : ℕ) :
    let f := i ≫ toSpec ℚ N
    letI := Submission.sheafCohomologyModule f M n
    Module.Finite ℚ (M.sheaf.H n) := by
  let f := i ≫ toSpec ℚ N
  let P := (Scheme.Modules.pushforward i).obj M
  letI : P.IsFinitePresentation :=
    Submission.ProjectiveMorphisms.closedImmersion_isFinitePresentation i M
  let hpos : ∀ q : ℕ,
      IsZero (Submission.HigherDirectImage.rightDerivedPushforward i M (q + 1)) :=
    fun q =>
      Submission.ProjectiveMorphisms.closedImmersion_higherDirectImage_isZero
        i M q
  letI hM : Module ℚ (M.sheaf.H n) :=
    Submission.sheafCohomologyModule f M n
  letI hP : Module ℚ (P.sheaf.H n) :=
    cohomologyModule ℚ N P n
  letI : Module.Finite ℚ (P.sheaf.H n) :=
    absolute_finite_cohomology N P n
  let eM := Submission.HigherDirectImage.objGlobalSectionsAddEquivSheafH_Q
    f M n
  let eP := Submission.HigherDirectImage.objGlobalSectionsAddEquivSheafH_Q
    (toSpec ℚ N) P n
  let eC := Submission.HigherDirectImage.compObjGlobalSectionsLinearEquiv_Q
    i (toSpec ℚ N) M hpos n
  let e : M.sheaf.H n ≃+ P.sheaf.H n :=
    eM.symm.trans (eC.toAddEquiv.trans eP)
  let eLinear : M.sheaf.H n ≃ₗ[ℚ] P.sheaf.H n :=
    e.toLinearEquiv (map_rat_smul e)
  exact Module.Finite.equiv eLinear.symm

end

end Submission.ProjectiveSpace

namespace Submission.ProjectiveMorphisms

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

variable {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of ℚ)}

noncomputable def topChartIndex (F : Factorization f) : F.ι := by
  letI : Unique (Spec (CommRingCat.of ℚ)) :=
    inferInstance
  have hmem :
      (default : Spec (CommRingCat.of ℚ)) ∈
        ⨆ a, (F.chart a).1 := by
    rw [F.covers]
    trivial
  exact Classical.choose (TopologicalSpace.Opens.mem_iSup.mp hmem)

lemma topChartIndex_mem (F : Factorization f) :
    (default : Spec (CommRingCat.of ℚ)) ∈
      (F.chart (topChartIndex F)).1 := by
  letI : Unique (Spec (CommRingCat.of ℚ)) :=
    inferInstance
  exact Classical.choose_spec
    (TopologicalSpace.Opens.mem_iSup.mp (by rw [F.covers]; trivial))

lemma topChart_eq_top (F : Factorization f) :
    F.chart (topChartIndex F) =
      ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of ℚ))⟩ := by
  apply Subtype.ext
  apply Submission.HigherDirectImage.SingletonTop.open_eq_top
  exact topChartIndex_mem F

noncomputable def topChartFactorization (F : Factorization f) :
    ChartFactorization f
      ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of ℚ))⟩ :=
  topChart_eq_top F ▸ F.factorization (topChartIndex F)

noncomputable def topChartImmersion (F : Factorization f) :
    X ⟶ Submission.ProjectiveSpace.scheme ℚ
      (topChartFactorization F).dimension :=
  X.topIso.inv ≫ (topChartFactorization F).immersion ≫
    (projectiveSpaceIso (topChartFactorization F).dimension
      (Scheme.ΓSpecIso (CommRingCat.of ℚ)).commRingCatIsoToRingEquiv).hom

instance topChartImmersion_isClosedImmersion (F : Factorization f) :
    IsClosedImmersion (topChartImmersion F) := by
  unfold topChartImmersion
  let P := projectiveSpaceIso (topChartFactorization F).dimension
    (Scheme.ΓSpecIso (CommRingCat.of ℚ)).commRingCatIsoToRingEquiv
  haveI : IsIso X.topIso.inv := inferInstance
  haveI : IsIso P.hom := inferInstance
  rw [MorphismProperty.cancel_left_of_respectsIso
    (P := @IsClosedImmersion) X.topIso.inv]
  rw [MorphismProperty.cancel_right_of_respectsIso
    (P := @IsClosedImmersion) _ P.hom]
  exact (topChartFactorization F).isClosedImmersion

lemma topAffineFromSpec_eq_specMap :
    (isAffineOpen_top (Spec (CommRingCat.of ℚ))).isoSpec.inv ≫
        (⊤ : (Spec (CommRingCat.of ℚ)).Opens).ι =
      Spec.map (Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv := by
  change (isAffineOpen_top (Spec (CommRingCat.of ℚ))).fromSpec =
    Spec.map (Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
lemma topChartImmersion_fac (F : Factorization f) :
    topChartImmersion F ≫
        Submission.ProjectiveSpace.toSpec ℚ
          (topChartFactorization F).dimension =
      f := by
  let C := topChartFactorization F
  let e :=
    (Scheme.ΓSpecIso (CommRingCat.of ℚ)).commRingCatIsoToRingEquiv
  let P := projectiveSpaceMap C.dimension e.symm.toRingHom
  let πQ := Submission.ProjectiveSpace.toSpec ℚ C.dimension
  let πΓ := Submission.ProjectiveSpace.toSpec
    Γ(Spec (CommRingCat.of ℚ),
      (⊤ : (Spec (CommRingCat.of ℚ)).Opens)) C.dimension
  let σ := Spec.map (Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv
  have hP : P ≫ πQ = πΓ ≫ σ := by
    exact projectiveSpaceMap_toSpec C.dimension e.symm.toRingHom
  have hσ :
      (isAffineOpen_top (Spec (CommRingCat.of ℚ))).isoSpec.inv ≫
          (⊤ : (Spec (CommRingCat.of ℚ)).Opens).ι =
        σ :=
    topAffineFromSpec_eq_specMap
  have hC := C.fac
  have hR := morphismRestrict_ι f
    (⊤ : (Spec (CommRingCat.of ℚ)).Opens)
  change X.topIso.inv ≫ C.immersion ≫ P ≫ πQ = f
  calc
    X.topIso.inv ≫ C.immersion ≫ P ≫ πQ =
        X.topIso.inv ≫ C.immersion ≫ πΓ ≫ σ := by
      simpa only [Category.assoc] using congrArg
        (fun k => X.topIso.inv ≫ C.immersion ≫ k) hP
    _ = X.topIso.inv ≫ C.immersion ≫ πΓ ≫
        (isAffineOpen_top (Spec (CommRingCat.of ℚ))).isoSpec.inv ≫
          (⊤ : (Spec (CommRingCat.of ℚ)).Opens).ι := by
      simpa only [Category.assoc] using congrArg
        (fun k => X.topIso.inv ≫ C.immersion ≫ πΓ ≫ k) hσ.symm
    _ = X.topIso.inv ≫
        (f ∣_ (⊤ : (Spec (CommRingCat.of ℚ)).Opens)) ≫
          (⊤ : (Spec (CommRingCat.of ℚ)).Opens).ι := by
      dsimp only [πΓ]
      simpa only [Category.assoc] using congrArg
        (fun k => X.topIso.inv ≫ k ≫
          (⊤ : (Spec (CommRingCat.of ℚ)).Opens).ι) hC
    _ = X.topIso.inv ≫
        (f ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of ℚ)).Opens)).ι ≫ f := by
      simpa only [Category.assoc] using congrArg
        (fun k => X.topIso.inv ≫ k) hR
    _ = f := by simp

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem finite_cohomology_of_factorization
    (F : Factorization f) (M : X.Modules) [M.IsFinitePresentation]
    (n : ℕ) :
    letI := Submission.sheafCohomologyModule f M n
    Module.Finite ℚ (M.sheaf.H n) := by
  let i := topChartImmersion F
  let g := i ≫ Submission.ProjectiveSpace.toSpec ℚ
    (topChartFactorization F).dimension
  let V := M.sheaf.H n
  let old : Module ℚ V :=
    Submission.sheafCohomologyModule g M n
  let new : Module ℚ V :=
    Submission.sheafCohomologyModule f M n
  have hfinite : @Module.Finite ℚ V _ _ old := by
    letI := old
    exact Submission.ProjectiveSpace.finite_cohomology_of_closedImmersion
      (topChartFactorization F).dimension i M n
  let oldLift : Module ℚ (ULift.{1} V) :=
    @ULift.module' ℚ V _ _ old
  have hfiniteLift : @Module.Finite ℚ (ULift.{1} V) _ _ oldLift :=
    @Module.Finite.ulift ℚ V _ _ old hfinite
  let e : @LinearEquiv ℚ ℚ _ _ (RingHom.id ℚ) (RingHom.id ℚ) _ _
      (ULift.{1} V) V _ _ oldLift new :=
    AddEquiv.ulift.toLinearEquiv
      (@map_rat_smul (ULift.{1} V) V _ _ oldLift new _ _ _
        AddEquiv.ulift)
  exact @Module.Finite.equiv ℚ (ULift.{1} V) V _ _ oldLift _ new
    hfiniteLift e

theorem finite_cohomology_of_isProjective
    (hf : IsProjective f) (M : X.Modules) [M.IsFinitePresentation]
    (n : ℕ) :
    letI := Submission.sheafCohomologyModule f M n
    Module.Finite ℚ (M.sheaf.H n) :=
  finite_cohomology_of_factorization hf.some M n

theorem finite_rationalized_cohomology_of_isProjective
    (hf : IsProjective f) (M : X.Modules) [M.IsFinitePresentation]
    (n : ℕ) :
    letI := Submission.sheafCohomologyModule f M n
    Module.Finite ℚ (ℚ ⊗[ℤ] M.sheaf.H n) := by
  letI := Submission.sheafCohomologyModule f M n
  letI : Module.Finite ℚ (M.sheaf.H n) :=
    finite_cohomology_of_isProjective hf M n
  exact Submission.finite_rationalization _

end

end Submission.ProjectiveMorphisms
