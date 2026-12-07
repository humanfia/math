import Submission.ChowEnvelopeTwist
import Submission.HigherDirectImageProjective
import Submission.HigherDirectImageRestrictionScalar
import Submission.ProjectiveProjectionFormulaIso
import Submission.ProjectiveSerreVanishing

open CategoryTheory AlgebraicGeometry MonoidalCategory
open CategoryTheory.Limits
open scoped ZeroObject

namespace Submission.ProjectiveSerre

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

variable {X : Scheme.{0}}

set_option maxHeartbeats 1000000 in
theorem rightDerivedProjective_isZero_of_sheafH
    (R : Type) [CommRing R] [IsNoetherianRing R] (N : ℕ)
    (P : (Submission.ProjectiveSpace.scheme R N).Modules)
    [P.IsFinitePresentation] (q : ℕ)
    (hq : IsZero (AddCommGrpCat.of (P.sheaf.H q))) :
    IsZero (Submission.HigherDirectImage.rightDerivedPushforward
      (Submission.ProjectiveSpace.toSpec R N) P q) := by
  letI := Submission.ProjectiveSpace.cohomologyModule R N P q
  have hmodule :
      IsZero (Submission.ProjectiveSpace.cohomologyTildeModule R N P q) := by
    rw [ModuleCat.isZero_iff_subsingleton]
    exact AddCommGrpCat.isZero_iff_subsingleton.mp hq
  letI : (tilde.functor (CommRingCat.of R)).PreservesZeroMorphisms :=
    { map_zero := fun M N =>
        tilde.map_zero (R := CommRingCat.of R) (M := M) (N := N) }
  have htilde :
      IsZero (Submission.ProjectiveSpace.cohomologyTildeSheaf R N P q) :=
    (tilde.functor (CommRingCat.of R)).map_isZero hmodule
  let c :=
    Submission.ProjectiveSpace.cohomologyTildeComparison R N P q
  letI : IsIso c :=
    Submission.ProjectiveSpace.cohomologyTildeComparison_isIso R N P q
  have hobj :
      IsZero (Submission.HigherDirectImage.obj
        (Submission.ProjectiveSpace.toSpec R N) P q) :=
    htilde.of_iso (asIso c)
  have hsheaf :
      IsZero
        (Submission.HigherDirectImage.obj
          (Submission.ProjectiveSpace.toSpec R N) P q).sheaf :=
    (SheafOfModules.toSheaf
      (Spec (CommRingCat.of R)).ringCatSheaf).map_isZero hobj
  exact hsheaf.of_iso
    (Submission.HigherDirectImage.forgetIsoRightDerivedPushforward
      (Submission.ProjectiveSpace.toSpec R N) P q)

noncomputable def rightDerivedPushforwardMapIso
    {Y : Scheme.{0}} (f : X ⟶ Y) {M N : X.Modules}
    (e : M ≅ N) (q : ℕ) :
    Submission.HigherDirectImage.rightDerivedPushforward f M q ≅
      Submission.HigherDirectImage.rightDerivedPushforward f N q := by
  let A := TopCat.Sheaf.pushforward AddCommGrpCat f.base
  let IM := injectiveResolution M.sheaf
  let IN := injectiveResolution N.sheaf
  exact
    Submission.HigherDirectImage.rightDerivedPushforwardIsoRightDerived
        f M IM q ≪≫
      (A.rightDerived q).mapIso
        ((SheafOfModules.toSheaf X.ringCatSheaf).mapIso e) ≪≫
      (Submission.HigherDirectImage.rightDerivedPushforwardIsoRightDerived
        f N IN q).symm

theorem sheafIsZero_of_restrict
    {Y : Scheme.{0}} {ι : Type} (U : ι → Y.Opens)
    (hU : ⨆ i, U i = ⊤)
    (F : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat)
    (hF : ∀ i, IsZero ((U i).sheafRestrict.obj F)) :
    IsZero F := by
  let z : F ⟶ F := 0
  have hzLocal (i : ι) :
      IsIso (((Opens.grothendieckTopology Y).overPullback
        AddCommGrpCat (U i)).map z) := by
    let E :
        Sheaf ((Opens.grothendieckTopology Y).over (U i))
            AddCommGrpCat ⥤
          Sheaf (Opens.grothendieckTopology (U i)) AddCommGrpCat :=
      (U i).sheafEquivOver.functor
    letI : IsIso ((U i).sheafRestrict.map z) :=
      (hF i).isIso (hF i) _
    haveI : IsIso (E.map
        (((Opens.grothendieckTopology Y).overPullback
          AddCommGrpCat (U i)).map z)) := by
      change IsIso ((U i).sheafRestrict.map z)
      infer_instance
    exact isIso_of_reflects_iso
      (((Opens.grothendieckTopology Y).overPullback
        AddCommGrpCat (U i)).map z) E
  have hcover :
      (Opens.grothendieckTopology Y).CoversTop U := by
    exact (Opens.coversTop_iff (T := Y) U).2
      (TopologicalSpace.IsOpenCover.mk hU)
  letI : IsIso z :=
    Sheaf.isIso_of_coversTop hcover hzLocal
  rw [IsZero.iff_id_eq_zero]
  calc
    𝟙 F = inv z ≫ z := (IsIso.inv_hom_id z).symm
    _ = 0 := by
      change inv z ≫ (0 : F ⟶ F) = 0
      exact comp_zero

/-- Tensoring on the left by the structure sheaf recovers the original module
sheaf. -/
noncomputable def tensorUnitLeftIso (M : X.Modules) :
    tensor (SheafOfModules.unit X.ringCatSheaf) M ≅ M := by
  letI : MonoidalCategory X.PresheafOfModules :=
    PresheafOfModulesOfCommRing.monoidalCategory (R := X.sheaf.obj)
  let L := PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
  let adj := PresheafOfModules.sheafificationAdjunction
    (𝟙 X.ringCatSheaf.obj)
  letI : IsIso adj.counit := inferInstance
  exact L.mapIso (λ_ M.val) ≪≫
    (asIso adj.counit).app M

end

end Submission.ProjectiveSerre

namespace Submission.Chow.Envelope

noncomputable section

open Submission.ProjectiveMorphisms

variable {X : Scheme.{0}} (g : X ⟶ Spec (CommRingCat.of ℚ))
variable [IsNoetherian X] [IsSeparated g]

private noncomputable abbrev chart
    (E : Submission.Chow.Envelope g)
    (a : (E.compatibleModificationFactorization).ι) :=
  (E.compatibleModificationFactorization).factorization a

private noncomputable abbrev chartUnit
    (E : Submission.Chow.Envelope g)
    (a : (E.compatibleModificationFactorization).ι) :
    ((E.modification ⁻¹ᵁ
      (E.compatibleModificationFactorization).chart a : Scheme).Modules) :=
  SheafOfModules.unit _

private noncomputable abbrev chartClosedPushforward
    (E : Submission.Chow.Envelope g)
    (a : (E.compatibleModificationFactorization).ι) :
    (Submission.ProjectiveSpace.scheme
      Γ(X, (E.compatibleModificationFactorization).chart a)
      (chart (g := g) E a).dimension).Modules :=
  (Scheme.Modules.pushforward (chart (g := g) E a).immersion).obj
    (chartUnit (g := g) E a)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 500000 in
theorem chartClosedPushforward_isFinitePresentation
    (E : Submission.Chow.Envelope g)
    (a : (E.compatibleModificationFactorization).ι) :
    (chartClosedPushforward (g := g) E a).IsFinitePresentation := by
  let C := chart (g := g) E a
  let Z := E.modification ⁻¹ᵁ
    (E.compatibleModificationFactorization).chart a
  letI : IsNoetherianRing
      Γ(X, (E.compatibleModificationFactorization).chart a) :=
    IsLocallyNoetherian.component_noetherian
      ((E.compatibleModificationFactorization).chart a)
  haveI : IsLocallyNoetherian
      (Submission.ProjectiveSpace.scheme
        Γ(X, (E.compatibleModificationFactorization).chart a)
        C.dimension) := by infer_instance
  haveI : IsLocallyNoetherian (Z : Scheme) :=
    LocallyOfFiniteType.isLocallyNoetherian C.immersion
  haveI : (chartUnit (g := g) E a).IsFinitePresentation := by
    let F : (Z : Scheme).Modules := SheafOfModules.free PUnit
    let q := (SheafOfModules.free.generatingSections
      (R := (Z : Scheme).ringCatSheaf) PUnit).localGeneratorsData
    letI : q.IsFiniteType :=
      { isFiniteType := fun _ =>
          SheafOfModules.GeneratingSections.IsFiniteType.mk (finite := by
            change Finite PUnit
            infer_instance) }
    letI : F.IsFiniteType :=
      { exists_localGeneratorsData := ⟨q, inferInstance⟩ }
    letI : F.IsFinitePresentation :=
      Submission.isFinitePresentation_of_isFiniteType_of_isQuasicoherent F
    let e :
        SheafOfModules.free PUnit ≅ chartUnit (g := g) E a :=
      Limits.coproductUniqueIso (fun _ : PUnit =>
        SheafOfModules.unit (Z : Scheme).ringCatSheaf)
    exact
      (SheafOfModules.isFinitePresentation
        (Z : Scheme).ringCatSheaf).prop_of_iso e inferInstance
  exact Submission.ProjectiveMorphisms.closedImmersion_isFinitePresentation
    C.immersion (chartUnit (g := g) E a)

noncomputable def chartProjectionFormulaIso
    (E : Submission.Chow.Envelope g)
    (a : (E.compatibleModificationFactorization).ι) (d : ℤ) :
    (Submission.ProjectiveSerre.tensorRight
      (Submission.ProjectiveSpace.twist
        Γ(X, (E.compatibleModificationFactorization).chart a)
        (chart (g := g) E a).dimension d)).obj
        (chartClosedPushforward (g := g) E a) ≅
      (chart (g := g) E a).twistPushforward d := by
  let C := chart (g := g) E a
  let O := Submission.ProjectiveSpace.twist
    Γ(X, (E.compatibleModificationFactorization).chart a) C.dimension d
  exact
    Submission.ProjectiveProjectionFormula.Iso.projectionFormulaIso
        Γ(X, (E.compatibleModificationFactorization).chart a)
        C.dimension C.immersion (chartUnit (g := g) E a) d ≪≫
      (Scheme.Modules.pushforward C.immersion).mapIso
        (Submission.ProjectiveSerre.tensorUnitLeftIso
          ((Scheme.Modules.pullback C.immersion).obj O))

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 500000 in
theorem exists_chartSerreExponent
    (E : Submission.Chow.Envelope g)
    (a : (E.compatibleModificationFactorization).ι) :
    ∃ b : ℤ, ∀ d : ℤ, b ≤ d → ∀ p : ℕ,
      IsZero (AddCommGrpCat.of
        (((chart (g := g) E a).twistPushforward d).sheaf.H (p + 1))) := by
  let C := chart (g := g) E a
  let R := Γ(X, (E.compatibleModificationFactorization).chart a)
  let P := chartClosedPushforward (g := g) E a
  letI : IsNoetherianRing R :=
    IsLocallyNoetherian.component_noetherian
      ((E.compatibleModificationFactorization).chart a)
  letI : P.IsFinitePresentation :=
    chartClosedPushforward_isFinitePresentation (g := g) E a
  obtain ⟨b, hb⟩ :=
    Submission.ProjectiveSerre.exists_serre_exponent
      R C.dimension P
  refine ⟨b, fun d hd p => ?_⟩
  have hsource := hb d hd p
  rw [AddCommGrpCat.isZero_iff_subsingleton] at hsource ⊢
  let e := chartProjectionFormulaIso (g := g) E a d
  let eSheaf :=
    (SheafOfModules.toSheaf
      (Submission.ProjectiveSpace.scheme R C.dimension).ringCatSheaf).mapIso e
  let eH := Submission.AffineAcyclicity.sheafHCongr eSheaf (p + 1)
  exact ⟨fun x y => eH.symm.injective (hsource.elim (eH.symm x) (eH.symm y))⟩

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 500000 in
theorem exists_commonChartSerreExponent
    (E : Submission.Chow.Envelope g) :
    ∃ b : ℤ, ∀ d : ℤ, b ≤ d →
      ∀ (a : (E.compatibleModificationFactorization).ι) (p : ℕ),
        IsZero (AddCommGrpCat.of
          (((chart (g := g) E a).twistPushforward d).sheaf.H (p + 1))) := by
  choose b hb using fun a =>
    exists_chartSerreExponent (g := g) E a
  let B : ℤ := ∑ a, |b a|
  refine ⟨B, fun d hd a p => ?_⟩
  have ha : |b a| ≤ B := by
    simpa only [B] using Finset.single_le_sum
      (f := fun q => |b q|)
      (s := Finset.univ) (a := a)
      (fun q _ => abs_nonneg (b q)) (Finset.mem_univ a)
  exact hb a d (le_trans (le_trans (le_abs_self (b a)) ha) hd) p

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 500000 in
theorem chartRightDerived_isZero
    (E : Submission.Chow.Envelope g)
    (d : ℤ)
    (hvanish :
      ∀ (a : (E.compatibleModificationFactorization).ι) (p : ℕ),
        IsZero (AddCommGrpCat.of
          (((chart (g := g) E a).twistPushforward d).sheaf.H (p + 1))))
    (a : (E.compatibleModificationFactorization).ι) (p : ℕ) :
    IsZero (Submission.HigherDirectImage.rightDerivedPushforward
      (E.modification ∣_
        (E.compatibleModificationFactorization).chart a)
      ((chart (g := g) E a).twist d) (p + 1)) := by
  let C := chart (g := g) E a
  let R := Γ(X, (E.compatibleModificationFactorization).chart a)
  let π := Submission.ProjectiveSpace.toSpec R C.dimension
  let e :=
    ((E.compatibleModificationFactorization).chart a).2.isoSpec.inv
  let T := C.twist d
  let P := C.twistPushforward d
  letI : IsNoetherianRing R :=
    IsLocallyNoetherian.component_noetherian
      ((E.compatibleModificationFactorization).chart a)
  letI : T.IsFinitePresentation :=
    E.compatibleModificationTwistData.chartFinitePresentation a d
  letI : P.IsFinitePresentation :=
    Submission.ProjectiveMorphisms.closedImmersion_isFinitePresentation
      C.immersion T
  have hiPos : ∀ q : ℕ,
      IsZero (Submission.HigherDirectImage.rightDerivedPushforward
        C.immersion T (q + 1)) :=
    fun q =>
      Submission.ProjectiveMorphisms.closedImmersion_higherDirectImage_isZero
        C.immersion T q
  have hprojective : ∀ q : ℕ,
      IsZero (Submission.HigherDirectImage.rightDerivedPushforward
        π P (q + 1)) :=
    fun q =>
      Submission.ProjectiveSerre.rightDerivedProjective_isZero_of_sheafH
        R C.dimension P (q + 1) (hvanish a q)
  have hiπPos : ∀ q : ℕ,
      IsZero (Submission.HigherDirectImage.rightDerivedPushforward
        (C.immersion ≫ π) T (q + 1)) := by
    intro q
    exact (hprojective q).of_iso
      (Submission.HigherDirectImage.compIsoOfIsZero
        C.immersion π T hiPos (q + 1))
  have hePos : ∀ q : ℕ,
      IsZero (Submission.HigherDirectImage.rightDerivedPushforward
        e ((Scheme.Modules.pushforward (C.immersion ≫ π)).obj T)
          (q + 1)) :=
    fun q =>
      Submission.ProjectiveMorphisms.closedImmersion_higherDirectImage_isZero
        e ((Scheme.Modules.pushforward (C.immersion ≫ π)).obj T) q
  have hcomp :
      IsZero (Submission.HigherDirectImage.rightDerivedPushforward
        ((C.immersion ≫ π) ≫ e) T (p + 1)) :=
    (hePos p).of_iso
      (Submission.HigherDirectImage.compIsoOfIsZero
        (C.immersion ≫ π) e T hiπPos (p + 1))
  rw [← C.fac]
  exact hcomp

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 500000 in
theorem restrictedChartRightDerived_isZero
    (E : Submission.Chow.Envelope g)
    (d : ℤ)
    (hvanish :
      ∀ (a : (E.compatibleModificationFactorization).ι) (p : ℕ),
        IsZero (AddCommGrpCat.of
          (((chart (g := g) E a).twistPushforward d).sheaf.H (p + 1))))
    (a : (E.compatibleModificationFactorization).ι) (p : ℕ) :
    IsZero (Submission.HigherDirectImage.rightDerivedPushforward
      (E.modification ∣_
        (E.compatibleModificationFactorization).chart a)
      ((Scheme.Modules.restrictFunctor
        (E.modification ⁻¹ᵁ
          (E.compatibleModificationFactorization).chart a).ι).obj
            (Submission.Chow.Envelope.twist (g := g) E d)) (p + 1)) := by
  let F := E.compatibleModificationFactorization
  let D := E.compatibleModificationTwistData
  let U := F.chart a
  let f := E.modification ∣_ U
  let MU :=
    (Scheme.Modules.restrictFunctor
      (E.modification ⁻¹ᵁ U).ι).obj
        (D.twist d)
  let T := (F.factorization a).twist d
  let e : MU ≅ T :=
    (Scheme.Modules.restrictFunctorIsoPullback
      (E.modification ⁻¹ᵁ U).ι).app (D.twist d) ≪≫
        D.chartIso a d
  let eRD :
      Submission.HigherDirectImage.rightDerivedPushforward f MU (p + 1) ≅
        Submission.HigherDirectImage.rightDerivedPushforward f T (p + 1) :=
    Submission.ProjectiveSerre.rightDerivedPushforwardMapIso f e (p + 1)
  have hT :
      IsZero (Submission.HigherDirectImage.rightDerivedPushforward
        f T (p + 1)) :=
    chartRightDerived_isZero (g := g) E d hvanish a p
  change IsZero
    (Submission.HigherDirectImage.rightDerivedPushforward f MU (p + 1))
  exact hT.of_iso eRD

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 500000 in
theorem exists_twist_higherDirectImage_isZero
    (E : Submission.Chow.Envelope g) :
    ∃ d : ℤ, ∀ p : ℕ,
      IsZero (Submission.HigherDirectImage.rightDerivedPushforward
        E.modification
        (Submission.Chow.Envelope.twist (g := g) E d) (p + 1)) := by
  obtain ⟨b, hb⟩ :=
    exists_commonChartSerreExponent (g := g) E
  refine ⟨b, fun p => ?_⟩
  let F := E.compatibleModificationFactorization
  let T := Submission.Chow.Envelope.twist (g := g) E b
  let RD :=
    Submission.HigherDirectImage.rightDerivedPushforward
      E.modification T (p + 1)
  let I := injectiveResolution T.sheaf
  have hvanish :
      ∀ (a : F.ι) (q : ℕ),
        IsZero (AddCommGrpCat.of
          (((F.factorization a).twistPushforward b).sheaf.H (q + 1))) :=
    hb b le_rfl
  apply Submission.ProjectiveSerre.sheafIsZero_of_restrict
    (fun a : F.ι => (F.chart a).1) F.covers RD
  intro a
  have hlocal :
      IsZero (Submission.HigherDirectImage.rightDerivedPushforward
        (E.modification ∣_ F.chart a)
        ((Scheme.Modules.restrictFunctor
          (E.modification ⁻¹ᵁ F.chart a).ι).obj T) (p + 1)) :=
    restrictedChartRightDerived_isZero
      (g := g) E b hvanish a p
  exact hlocal.of_iso
    (Submission.HigherDirectImage.rightDerivedPushforwardRestrictIso
      E.modification T (p + 1) (F.chart a).1 I)

end

end Submission.Chow.Envelope
