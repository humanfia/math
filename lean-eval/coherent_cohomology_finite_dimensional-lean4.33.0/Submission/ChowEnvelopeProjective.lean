import Submission.ChowProjective
import Submission.ProjectiveBaseChange

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits

namespace Submission.Chow

noncomputable section

open Submission.ProjectiveMorphisms

variable {X : Scheme.{0}} (g : X ⟶ Spec (CommRingCat.of ℚ))

noncomputable def affineStructureRingHom (U : X.affineOpens) :
    ℚ →+* Γ(X, U.1) :=
  (g.appLE (⊤ : (Spec (CommRingCat.of ℚ)).Opens) U.1 (by simp)).hom.comp
    (Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv.hom

lemma affineStructureSpecMap (U : X.affineOpens) :
    U.2.isoSpec.inv ≫ U.1.ι ≫ g =
      Spec.map (CommRingCat.ofHom (affineStructureRingHom g U)) := by
  have h :
      U.1.toSpecΓ ≫
          Spec.map (CommRingCat.ofHom (affineStructureRingHom g U)) =
        U.1.ι ≫ g := by
    rw [show CommRingCat.ofHom (affineStructureRingHom g U) =
      (Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv ≫
        g.appLE (⊤ : (Spec (CommRingCat.of ℚ)).Opens) U.1 (by simp) by rfl]
    rw [Spec.map_comp]
    let T : (Spec (CommRingCat.of ℚ)).affineOpens :=
      ⟨⊤, isAffineOpen_top _⟩
    have hT :
        T.2.fromSpec =
          Spec.map (Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv := by
      rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv]
    rw [← hT]
    have hAff := IsAffineOpen.SpecMap_appLE_fromSpec g T.2 U.2 (by simp [T])
    rw [hAff]
    simpa only [Category.assoc] using
      congrArg (fun k => k ≫ g) U.2.toSpecΓ_fromSpec
  calc
    U.2.isoSpec.inv ≫ U.1.ι ≫ g =
        U.2.isoSpec.inv ≫ U.1.toSpecΓ ≫
          Spec.map (CommRingCat.ofHom (affineStructureRingHom g U)) := by
            simpa only [Category.assoc] using
              congrArg (fun k => U.2.isoSpec.inv ≫ k) h.symm
    _ = Spec.map (CommRingCat.ofHom (affineStructureRingHom g U)) := by
      exact U.2.isoSpec.inv_hom_id_assoc _

variable (N : ℕ)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem projectivePullbackChartSquare
    (U : X.affineOpens) :
    IsPullback
      (Submission.ProjectiveMorphisms.projectiveSpaceMap N
        (affineStructureRingHom g U))
      (Submission.ProjectiveSpace.toSpec Γ(X, U.1) N ≫ U.2.isoSpec.inv)
      (Submission.ProjectiveSpace.toSpec ℚ N)
      (U.1.ι ≫ g) := by
  let H := Submission.ProjectiveBaseChange.projectiveSpaceMap_isPullback N
    (affineStructureRingHom g U)
  refine H.of_iso (.refl _) (.refl _) U.2.isoSpec.symm (.refl _)
    ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp
  · change
      Spec.map (CommRingCat.ofHom (affineStructureRingHom g U)) =
        U.2.isoSpec.inv ≫ U.1.ι ≫ g
    exact (affineStructureSpecMap g U).symm

theorem restrictedAmbientSquare
    (U : X.affineOpens) :
    IsPullback
      ((pullback.fst g
          (Submission.ProjectiveSpace.toSpec ℚ N) ⁻¹ᵁ U.1).ι ≫
        pullback.snd g (Submission.ProjectiveSpace.toSpec ℚ N))
      (pullback.fst g
        (Submission.ProjectiveSpace.toSpec ℚ N) ∣_ U.1)
      (Submission.ProjectiveSpace.toSpec ℚ N)
      (U.1.ι ≫ g) := by
  exact
    (isPullback_morphismRestrict
      (pullback.fst g (Submission.ProjectiveSpace.toSpec ℚ N)) U.1).flip.paste_horiz
      (IsPullback.of_hasPullback g
        (Submission.ProjectiveSpace.toSpec ℚ N)).flip

noncomputable def projectivePullbackChartIso
    (U : X.affineOpens) :
    (pullback.fst g
        (Submission.ProjectiveSpace.toSpec ℚ N) ⁻¹ᵁ U.1 : Scheme) ≅
      Submission.ProjectiveSpace.scheme Γ(X, U.1) N :=
  (restrictedAmbientSquare g N U).isoIsPullback
    (Submission.ProjectiveSpace.scheme ℚ N) (U.1 : Scheme)
      (projectivePullbackChartSquare g N U)

lemma projectivePullbackChartIso_hom_toSpec (U : X.affineOpens) :
    (projectivePullbackChartIso g N U).hom ≫
        Submission.ProjectiveSpace.toSpec Γ(X, U.1) N ≫ U.2.isoSpec.inv =
      pullback.fst g
        (Submission.ProjectiveSpace.toSpec ℚ N) ∣_ U.1 := by
  simpa only [projectivePullbackChartIso, Category.assoc] using
    (restrictedAmbientSquare g N U).isoIsPullback_hom_snd
      (Submission.ProjectiveSpace.scheme ℚ N) (U.1 : Scheme)
        (projectivePullbackChartSquare g N U)

lemma projectivePullbackChartIso_hom_projectiveMap (U : X.affineOpens) :
    (projectivePullbackChartIso g N U).hom ≫
        Submission.ProjectiveMorphisms.projectiveSpaceMap N
          (affineStructureRingHom g U) =
      (pullback.fst g
          (Submission.ProjectiveSpace.toSpec ℚ N) ⁻¹ᵁ U.1).ι ≫
        pullback.snd g (Submission.ProjectiveSpace.toSpec ℚ N) := by
  simpa only [projectivePullbackChartIso] using
    (restrictedAmbientSquare g N U).isoIsPullback_hom_fst
      (Submission.ProjectiveSpace.scheme ℚ N) (U.1 : Scheme)
        (projectivePullbackChartSquare g N U)

variable {Z : Scheme.{0}}
variable (i : Z ⟶
  pullback g (Submission.ProjectiveSpace.toSpec ℚ N))

noncomputable abbrev closedPullbackModification :
    Z ⟶ X :=
  i ≫ pullback.fst g (Submission.ProjectiveSpace.toSpec ℚ N)

lemma closedPullbackSourceOpen_eq (U : X.affineOpens) :
    closedPullbackModification g N i ⁻¹ᵁ U.1 =
      i ⁻¹ᵁ
        (pullback.fst g
          (Submission.ProjectiveSpace.toSpec ℚ N) ⁻¹ᵁ U.1) := by
  rw [← Scheme.Hom.comp_preimage]

noncomputable def closedPullbackRestriction
    (U : X.affineOpens) :
    (closedPullbackModification g N i ⁻¹ᵁ U.1 : Scheme) ⟶
      (pullback.fst g
        (Submission.ProjectiveSpace.toSpec ℚ N) ⁻¹ᵁ U.1 : Scheme) :=
  (Z.isoOfEq (closedPullbackSourceOpen_eq g N i U)).hom ≫
    i ∣_
      (pullback.fst g
        (Submission.ProjectiveSpace.toSpec ℚ N) ⁻¹ᵁ U.1)

instance closedPullbackRestriction_isClosedImmersion
    [IsClosedImmersion i] (U : X.affineOpens) :
    IsClosedImmersion (closedPullbackRestriction g N i U) := by
  unfold closedPullbackRestriction
  infer_instance

@[reassoc]
lemma closedPullbackRestriction_ι (U : X.affineOpens) :
    closedPullbackRestriction g N i U ≫
        (pullback.fst g
          (Submission.ProjectiveSpace.toSpec ℚ N) ⁻¹ᵁ U.1).ι =
      (closedPullbackModification g N i ⁻¹ᵁ U.1).ι ≫ i := by
  unfold closedPullbackRestriction
  rw [Category.assoc, morphismRestrict_ι]
  simpa only [Category.assoc] using congrArg
    (fun k => k ≫ i)
    (Scheme.isoOfEq_hom_ι Z (closedPullbackSourceOpen_eq g N i U))

noncomputable def closedPullbackChartFactorization
    [IsClosedImmersion i] (U : X.affineOpens) :
    ChartFactorization (closedPullbackModification g N i) U where
  dimension := N
  immersion :=
    closedPullbackRestriction g N i U ≫
      (projectivePullbackChartIso g N U).hom
  isClosedImmersion := by infer_instance
  fac := by
    apply (cancel_mono U.1.ι).1
    have hchart := projectivePullbackChartIso_hom_toSpec g N U
    calc
      _ = closedPullbackRestriction g N i U ≫
          (pullback.fst g
            (Submission.ProjectiveSpace.toSpec ℚ N) ∣_ U.1) ≫ U.1.ι := by
            simpa only [Category.assoc] using congrArg
              (fun k => closedPullbackRestriction g N i U ≫ k ≫ U.1.ι)
              hchart
      _ = closedPullbackRestriction g N i U ≫
          (pullback.fst g
            (Submission.ProjectiveSpace.toSpec ℚ N) ⁻¹ᵁ U.1).ι ≫
          pullback.fst g
            (Submission.ProjectiveSpace.toSpec ℚ N) := by
              rw [morphismRestrict_ι]
      _ = (closedPullbackModification g N i ⁻¹ᵁ U.1).ι ≫
          i ≫ pullback.fst g
            (Submission.ProjectiveSpace.toSpec ℚ N) := by
              simpa only [Category.assoc] using
                congrArg
                  (fun k => k ≫
                    pullback.fst g
                      (Submission.ProjectiveSpace.toSpec ℚ N))
                  (closedPullbackRestriction_ι g N i U)
      _ = (closedPullbackModification g N i ⁻¹ᵁ U.1).ι ≫
          closedPullbackModification g N i := by rfl
      _ = (closedPullbackModification g N i ∣_ U.1) ≫ U.1.ι :=
        (morphismRestrict_ι _ _).symm

variable [IsNoetherian X] [IsClosedImmersion i]

noncomputable def closedPullbackFactorization :
    Factorization (closedPullbackModification g N i) := by
  let 𝒰 := X.affineCover.finiteSubcover
  let U : 𝒰.I₀ → X.affineOpens := fun a =>
    ⟨(𝒰.f a).opensRange, isAffineOpen_opensRange (𝒰.f a)⟩
  exact
    { ι := 𝒰.I₀
      fintype := inferInstance
      chart := U
      covers := by
        change ⨆ a, (𝒰.f a).opensRange = ⊤
        exact 𝒰.iSup_opensRange
      factorization := fun a =>
        closedPullbackChartFactorization g N i (U a) }

theorem closedPullback_isProjective :
    IsProjective (closedPullbackModification g N i) :=
  ⟨closedPullbackFactorization g N i⟩

section DenseGraph

variable [IsIntegral X]
variable [LocallyOfFiniteType g]

noncomputable def graphClosureModificationFactorization :
    Factorization
      ((denseQuasiProjective g).graphClosureModification) := by
  let D := denseQuasiProjective g
  letI : IsClosedImmersion D.graphClosureι := by
    dsimp only [D]
    infer_instance
  change Factorization
    (closedPullbackModification g (denseAffineDimension g) D.graphClosureι)
  exact @closedPullbackFactorization X g (denseAffineDimension g)
    D.graphClosure D.graphClosureι inferInstance
      (DenseQuasiProjective.graphClosureι_isClosedImmersion (g := g) D)

theorem graphClosureModification_isProjective :
    IsProjective
      ((denseQuasiProjective g).graphClosureModification) :=
  ⟨graphClosureModificationFactorization g⟩

end DenseGraph

end

end Submission.Chow
