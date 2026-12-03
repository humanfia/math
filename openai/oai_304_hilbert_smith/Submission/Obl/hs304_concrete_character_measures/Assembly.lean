-- Assembly for o166 from the accepted concrete character-geometry context.
-- Elementary spectral descent and disk homotopy use the checked helpers
-- reused from o166/x0611 (930c313 and f903bd7), with attribution in those modules.
import Submission.Lib.HS304CharacterGeometry
import Submission.Lib.HS304CharacterLattice
import Submission.Lib.HS304SphereWittInputs
import Submission.Obl.hs304_concrete_character_measures.FormClassMap
import Submission.Obl.hs304_concrete_character_measures.LocalizationDescent
import Submission.Obl.hs304_concrete_character_measures.Homotopy
import Submission.Obl.hs304_concrete_character_measures.NativeSystem
import Submission.Obl.hs304_concrete_character_measures.PointWitt

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000

namespace Submission.Obl.hs304_concrete_character_measures

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib
open HS304SheafWitt

noncomputable section

local instance assemblyLocal1 (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance assemblyLocal2 (X : TopCat.{0}) : (testObjects X).IsTriangulated := testObjects_triangulated X
local instance assemblyLocal3 {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated := L.triangulated

local instance elementary_additive {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
    [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (D : HS304SheafWitt.Duality C) : (HS304CharacterGeometry.elementaryDuality D).functor.Additive :=
  D.additive

local instance bridge_additive {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
    [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (D : HS304SheafWitt.Duality C) : (ConcreteBridge.forget D).functor.Additive := D.additive

section Elementary

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasBinaryBiproducts C] (D : HS304SheafWitt.Duality C)
local instance assemblyLocal4 : (HS304CharacterGeometry.elementaryDuality D).functor.Additive := D.additive
local instance assemblyLocal5 : (ConcreteBridge.forget D).functor.Additive := D.additive

theorem nativeProjectorClass_eq_map_measure (A : D.Form) {Γ : Type*}
    (P : HS304CategoricalForms.SpectralProjectors (HS304CharacterGeometry.elementaryForm D A) Γ)
    (E : Set Γ) :
    HS304CharacterGeometry.nativeProjectorClass D A P E =
      ConcreteBridge.formToConcreteWitt D (P.measure E) := by
  let B : (ConcreteBridge.forget D).Form :=
    (HS304CharacterGeometry.elementaryForm D A).projectorForm
      (P.projector E) (P.idempotent E) (P.selfAdjoint E)
  have hB := (ConcreteBridge.formToConcreteWitt_class D B).symm
  have hA := (ConcreteBridge.formToConcreteWitt_class D (ConcreteBridge.abstractForm D A)).symm
  exact (congrArg₂ (fun x y : HS304SheafWitt.WittGroup D => x + y) hB hA).trans
    ((ConcreteBridge.formToConcreteWitt D).map_add _ _).symm

end Elementary

open HS304CharacterGeometry

/-- The integral sheet law needed by the measure assembly, for the fixed
Verdier lifts and projectors. This does not ask for a global native isometry. -/
def IntegralSheetConjugacy {j : ℕ} (T : Geometry j) (L : LocalizationSystem T) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (C : Chart j p) [MetrizableSpace C.Orbit]
    (k : ℕ), 0 < k → ∀ (V : Set C.Orbit)
    (h : C(C.Orbit, (TestSpace.sphere (2 * j + 3)).top)),
    C.HasSheets k V → (∀ y : C.Orbit, y ∉ V → h y = h C.infinity) →
    ∀ (S : SpectralData T C (TestSpace.sphere (2 * j + 3)) h)
      (χ : AddChar (ZMod (p ^ k)) (CommGroup.primaryComponent Circle p))
      (a : ZMod (p ^ k)) (E : Set (CommGroup.primaryComponent Circle p)),
      liftedClass T L C (sphereTest (2 * j + 3)) h S ((fun z => χ a * z) '' E) =
        liftedClass T L C (sphereTest (2 * j + 3)) h S E

variable {j p : ℕ} [Fact p.Prime]
  (T : Geometry j) (L : LocalizationSystem T) (C : Chart j p) (X : CompactTest)
  (t : C(C.Orbit, X.space.top)) (S : SpectralData T C X.space t)

theorem liftedClass_eq_spectralMeasure :
    liftedClass T L C X t S =
      (letI := (L.atPoint X (t C.infinity)).supportTriangulated
       let := (L.atPoint X (t C.infinity)).duality.additive
       liftedSpectralMeasure (quotientProjectors T L C X t S)
         (L.atPoint X (t C.infinity)).equivalence
         (ConcreteBridge.formToConcreteWitt (L.atPoint X (t C.infinity)).duality)) := by
  let := (L.atPoint X (t C.infinity)).supportTriangulated
  let := (L.atPoint X (t C.infinity)).duality.additive
  funext E
  exact congrArg (L.atPoint X (t C.infinity)).equivalence.symm
    (nativeProjectorClass_eq_map_measure (L.atPoint X (t C.infinity)).duality
      ((L.atPoint X (t C.infinity)).projection.toDualityFunctor.mapForm (totalForm T C X.space t))
      (quotientProjectors T L C X t S) E)

theorem liftedClass_additive :
    HS304CharacterLattice.IsFinitelyAdditive (liftedClass T L C X t S) := by
  rw [liftedClass_eq_spectralMeasure]
  let := (L.atPoint X (t C.infinity)).supportTriangulated
  let := (L.atPoint X (t C.infinity)).duality.additive
  exact liftedSpectralMeasure_additive (quotientProjectors T L C X t S)
    (L.atPoint X (t C.infinity)).equivalence
    (ConcreteBridge.formToConcreteWitt (L.atPoint X (t C.infinity)).duality)

theorem liftedClass_univ :
    liftedClass T L C X t S Set.univ =
      2 • wittClass (T.duality X.space) (totalForm T C X.space t) := by
  let Q := L.atPoint X (t C.infinity)
  let := Q.supportTriangulated
  let := Q.duality.additive
  let A := totalForm T C X.space t
  let B := Q.projection.toDualityFunctor.mapForm A
  let P := quotientProjectors T L C X t S
  let ell := Q.equivalence
  let c := ConcreteBridge.formToConcreteWitt Q.duality
  have hx : ell (wittClass (T.duality X.space) A) =
      c (HS304CategoricalForms.formClass _ (HS304CharacterGeometry.elementaryForm Q.duality B)) := by
    exact (Q.wittMap_class A).trans
      (ConcreteBridge.formToConcreteWitt_class Q.duality
        (HS304CharacterGeometry.elementaryForm Q.duality B)).symm
  have hpre : ell.symm
      (c (HS304CategoricalForms.formClass _ (HS304CharacterGeometry.elementaryForm Q.duality B))) =
      wittClass (T.duality X.space) A := by
    apply ell.injective
    exact (ell.apply_symm_apply _).trans hx.symm
  calc
    liftedClass T L C X t S Set.univ = liftedSpectralMeasure P ell c Set.univ :=
      congrFun (liftedClass_eq_spectralMeasure T L C X t S) Set.univ
    _ = 2 • ell.symm (c (HS304CategoricalForms.formClass _
        (HS304CharacterGeometry.elementaryForm Q.duality B))) := liftedSpectralMeasure_univ P ell c
    _ = 2 • wittClass (T.duality X.space) A := congrArg (fun x => 2 • x) hpre


theorem liftedClass_conjugate (E F : Set (CommGroup.primaryComponent Circle p))
    (f : (elementaryForm (T.localTheory.duality (puncture X.space (t C.infinity)))
      (spectralForm T C X.space t)).Isometry
        (elementaryForm (T.localTheory.duality (puncture X.space (t C.infinity)))
          (spectralForm T C X.space t)))
    (hf : S.projectors.projector E ≫ f.iso.hom = f.iso.hom ≫ S.projectors.projector F) :
    liftedClass T L C X t S E = liftedClass T L C X t S F := by
  let b := t C.infinity
  let A := totalForm T C X.space t
  let Q := L.atPoint X b
  let := Q.supportTriangulated
  let := Q.duality.additive
  let G := L.pointGerms X b
  let hb := mem_neighborhood X b
  let P := quotientProjectors T L C X t S
  let ell := Q.equivalence
  let c := ConcreteBridge.formToConcreteWitt Q.duality
  let e : Set (CommGroup.primaryComponent Circle p) →
      ((coreRestriction T X.space b).obj A.obj ⟶ (coreRestriction T X.space b).obj A.obj) :=
    fun D => S.projectors.projector D
  let u : (coreRestriction T X.space b).obj A.obj ⟶ (coreRestriction T X.space b).obj A.obj :=
    f.iso.hom
  have hsource : e E ≫ u = u ≫ e F := hf
  obtain ⟨g, hg⟩ := G.isometry b hb A f
  have hq : G.hom b hb A.obj A.obj (e E) ≫ G.hom b hb A.obj A.obj u =
      G.hom b hb A.obj A.obj u ≫ G.hom b hb A.obj A.obj (e F) :=
    (G.composition b hb A.obj A.obj A.obj (e E) u).symm.trans
      ((congrArg (G.hom b hb A.obj A.obj) hsource).trans
        (G.composition b hb A.obj A.obj A.obj u (e F)))
  have hpg : P.projector E ≫ g.iso.hom = g.iso.hom ≫ P.projector F := by
    change G.hom b hb A.obj A.obj (e E) ≫ g.iso.hom =
      g.iso.hom ≫ G.hom b hb A.obj A.obj (e F)
    rw [hg]
    exact hq
  calc
    liftedClass T L C X t S E = liftedSpectralMeasure P ell c E :=
      congrFun (liftedClass_eq_spectralMeasure T L C X t S) E
    _ = liftedSpectralMeasure P ell c F := liftedSpectralMeasure_conjugate P ell c g E F hpg
    _ = liftedClass T L C X t S F :=
      (congrFun (liftedClass_eq_spectralMeasure T L C X t S) F).symm

omit [Fact p.Prime] in
theorem canonical_spherePlane_class {j : ℕ} (T : Geometry j) :
    wittClass (T.duality (TestSpace.sphere (2 * j + 3))) (HS304CharacterGeometry.spherePlane T) =
      2 • sphereUnit T := by
  have h := ConcreteBridge.class_orthogonal (T.duality (TestSpace.sphere (2 * j + 3)))
    T.orientation T.orientation (HS304CharacterGeometry.spherePlane T) ⟨Iso.refl _, by
      simp [HS304CharacterGeometry.spherePlane, HS304CharacterGeometry.elementaryForm,
        HS304CharacterGeometry.elementaryDuality, Duality.map,
        HS304CategoricalForms.Duality.Form.orthogonalSum,
        HS304CategoricalForms.Duality.Form.orthogonalPairing,
        HS304CategoricalForms.Duality.map]⟩
  exact h.trans (two_nsmul (sphereUnit T)).symm


omit [Fact p.Prime] in
/-- The stronger punctured isometry law implies the integral sheet law. -/
theorem integralSheetConjugacy_of_sheetConjugacy (hD : SheetConjugacy T) :
    IntegralSheetConjugacy T L := by
  intro p hp C hmet k hk V h hsheets hcon S χ a E
  obtain ⟨f, hf⟩ := hD p C k hk V h hsheets hcon S χ a
  exact liftedClass_conjugate T L C (sphereTest (2 * j + 3)) h S
    ((fun z => χ a * z) '' E) E f (hf E)

theorem chart_measures_of_integralSheet (ρ : sphereGroup T →+ ℚ) (hρ : IsSphereCoefficient T ρ)
    (hB : SpectralExistence T) (hC : CompactCovariance T L) (hD : IntegralSheetConjugacy T L)
    [MetrizableSpace C.Orbit] :
    ∃ μ : C(C.Orbit, (TestSpace.sphere (2 * j + 3)).top) →
        Set (CommGroup.primaryComponent Circle p) → sphereGroup T,
      (∀ u, HS304CharacterLattice.IsFinitelyAdditive (μ u)) ∧
      (∀ u, ρ (μ u Set.univ) = 4 *
        (Submission.Seed.HSPort.hs_newman.sphereDegree (2 * j + 2)
          ((u.comp C.orbitMap).comp C.collapse) : ℚ)) ∧
      (∀ u v : C(C.Orbit, (TestSpace.sphere (2 * j + 3)).top), u.Homotopic v →
        ∀ E : Set (CommGroup.primaryComponent Circle p), μ u E = μ v E) ∧
      (∀ (D : C((TestSpace.sphere (2 * j + 3)).top, (TestSpace.sphere (2 * j + 3)).top))
        (u : C(C.Orbit, (TestSpace.sphere (2 * j + 3)).top))
        (E : Set (CommGroup.primaryComponent Circle p)),
        ρ (μ (D.comp u) E) =
          (Submission.Seed.HSPort.hs_newman.sphereDegree (2 * j + 2) D : ℚ) * ρ (μ u E)) ∧
      (∀ k : ℕ, 0 < k → ∀ (V : Set C.Orbit)
        (h : C(C.Orbit, (TestSpace.sphere (2 * j + 3)).top)),
        C.HasSheets k V → (∀ y : C.Orbit, y ∉ V → h y = h C.infinity) →
        ∀ (χ : AddChar (ZMod (p ^ k)) (CommGroup.primaryComponent Circle p))
          (a : ZMod (p ^ k)) (E : Set (CommGroup.primaryComponent Circle p)),
          μ h ((fun z => χ a * z) '' E) = μ h E) := by
  let Ss (Z : CompactTest) (u : C(C.Orbit, Z.space.top)) : SpectralData T C Z.space u :=
    Classical.choice (hB p C Z u)
  let mu (u : C(C.Orbit, (TestSpace.sphere (2 * j + 3)).top))
      (E : Set (CommGroup.primaryComponent Circle p)) : sphereGroup T :=
    liftedClass T L C (sphereTest (2 * j + 3)) u (Ss (sphereTest (2 * j + 3)) u) E
  let nu (u : C(C.Orbit, (sphereDiskTest (2 * j + 3)).top))
      (E : Set (CommGroup.primaryComponent Circle p)) :
      HS304SheafWitt.WittGroup (T.duality (sphereDiskTest (2 * j + 3))) :=
    liftedClass T L C (diskTest (2 * j + 3)) u (Ss (diskTest (2 * j + 3)) u) E
  have : CompactSpace C.Orbit := inferInstance
  refine ⟨mu, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    exact liftedClass_additive T L C (sphereTest (2 * j + 3)) u (Ss (sphereTest (2 * j + 3)) u)
  · intro u
    have hA : ρ (wittClass (T.duality (TestSpace.sphere (2 * j + 3)))
        (totalForm T C (TestSpace.sphere (2 * j + 3)) u)) =
        2 * (Submission.Seed.HSPort.hs_newman.sphereDegree (2 * j + 2)
          (C.testMap (TestSpace.sphere (2 * j + 3)) u) : ℚ) := by
      let f0 : C(HS304LocalInterfaces.Sphere (2 * j + 3),
          HS304LocalInterfaces.Sphere (2 * j + 3)) := C.testMap (TestSpace.sphere (2 * j + 3)) u
      let a0 : sphereGroup T := wittClass (T.duality (TestSpace.sphere (2 * j + 3)))
        (HS304CharacterGeometry.spherePlane T)
      have hu : ρ a0 = 2 := by
        calc
          ρ a0 = ρ (2 • sphereUnit T) := congrArg ρ (canonical_spherePlane_class T)
          _ = 2 • ρ (sphereUnit T) := map_nsmul ρ 2 (sphereUnit T)
          _ = 2 := by rw [hρ.1]; norm_num
      have hpush : ρ (spherePush T f0 a0) =
          2 * (Submission.Seed.HSPort.hs_newman.sphereDegree (2 * j + 2) f0 : ℚ) :=
        (hρ.2.2 f0 a0).trans
          ((congrArg (fun z : ℚ =>
            (Submission.Seed.HSPort.hs_newman.sphereDegree (2 * j + 2) f0 : ℚ) * z) hu).trans
              (mul_comm _ _))
      exact (congrArg ρ (T.wittPush_class (TestSpace.sphere (2 * j + 3))
        (TestSpace.sphere (2 * j + 3)) f0 (HS304CharacterGeometry.spherePlane T)).symm).trans hpush

    calc
      ρ (mu u Set.univ) = ρ (2 • wittClass (T.duality (TestSpace.sphere (2 * j + 3)))
          (totalForm T C (TestSpace.sphere (2 * j + 3)) u)) :=
        congrArg ρ (liftedClass_univ T L C (sphereTest (2 * j + 3)) u (Ss (sphereTest (2 * j + 3)) u))
      _ = 2 • ρ (wittClass (T.duality (TestSpace.sphere (2 * j + 3)))
          (totalForm T C (TestSpace.sphere (2 * j + 3)) u)) := map_nsmul ρ 2 _
      _ = _ := by rw [hA]; simp only [nsmul_eq_mul, Chart.testMap]; ring_nf; rfl
  · intro u v huv E
    apply sphereMeasure_homotopy_of_disk_covariance T mu nu ?_ ?_ huv E
    · intro w F
      exact (hC p C (diskTest (2 * j + 3)) (sphereTest (2 * j + 3)) w
        HS304TestTopology.sphereDiskFst (Ss (diskTest (2 * j + 3)) w)
        (Ss (sphereTest (2 * j + 3)) (HS304TestTopology.sphereDiskFst.comp w)) F).symm
    · intro w F
      exact (hC p C (diskTest (2 * j + 3)) (sphereTest (2 * j + 3)) w
        HS304TestTopology.sphereDiskSnd (Ss (diskTest (2 * j + 3)) w)
        (Ss (sphereTest (2 * j + 3)) (HS304TestTopology.sphereDiskSnd.comp w)) F).symm
  · intro D u E
    have hv := hC p C (sphereTest (2 * j + 3)) (sphereTest (2 * j + 3)) u D
      (Ss (sphereTest (2 * j + 3)) u) (Ss (sphereTest (2 * j + 3)) (D.comp u)) E
    exact (congrArg ρ hv.symm).trans (hρ.2.2 D (mu u E))
  · intro k hk V h hsheets hcon χ a E
    exact hD p C k hk V h hsheets hcon (Ss (sphereTest (2 * j + 3)) h) χ a E


theorem chart_measures (ρ : sphereGroup T →+ ℚ) (hρ : IsSphereCoefficient T ρ)
    (hB : SpectralExistence T) (hC : CompactCovariance T L) (hD : SheetConjugacy T)
    [MetrizableSpace C.Orbit] :
    ∃ μ : C(C.Orbit, (TestSpace.sphere (2 * j + 3)).top) →
        Set (CommGroup.primaryComponent Circle p) → sphereGroup T,
      (∀ u, HS304CharacterLattice.IsFinitelyAdditive (μ u)) ∧
      (∀ u, ρ (μ u Set.univ) = 4 *
        (Submission.Seed.HSPort.hs_newman.sphereDegree (2 * j + 2)
          ((u.comp C.orbitMap).comp C.collapse) : ℚ)) ∧
      (∀ u v : C(C.Orbit, (TestSpace.sphere (2 * j + 3)).top), u.Homotopic v →
        ∀ E : Set (CommGroup.primaryComponent Circle p), μ u E = μ v E) ∧
      (∀ (D : C((TestSpace.sphere (2 * j + 3)).top, (TestSpace.sphere (2 * j + 3)).top))
        (u : C(C.Orbit, (TestSpace.sphere (2 * j + 3)).top))
        (E : Set (CommGroup.primaryComponent Circle p)),
        ρ (μ (D.comp u) E) =
          (Submission.Seed.HSPort.hs_newman.sphereDegree (2 * j + 2) D : ℚ) * ρ (μ u E)) ∧
      (∀ k : ℕ, 0 < k → ∀ (V : Set C.Orbit)
        (h : C(C.Orbit, (TestSpace.sphere (2 * j + 3)).top)),
        C.HasSheets k V → (∀ y : C.Orbit, y ∉ V → h y = h C.infinity) →
        ∀ (χ : AddChar (ZMod (p ^ k)) (CommGroup.primaryComponent Circle p))
          (a : ZMod (p ^ k)) (E : Set (CommGroup.primaryComponent Circle p)),
          μ h ((fun z => χ a * z) '' E) = μ h E) := by
  exact chart_measures_of_integralSheet T L C ρ hρ hB hC
    (integralSheetConjugacy_of_sheetConjugacy T L hD)


omit [Fact p.Prime] in
theorem assemble_measures_of_integralSheet (ρ : sphereGroup T →+ ℚ) (hρ : IsSphereCoefficient T ρ)
    (hB : SpectralExistence T) (hC : CompactCovariance T L) (hD : IntegralSheetConjugacy T L) :
    HS304CharacterLattice.CharacterMeasures j (sphereGroup T) ρ := by
  unfold HS304CharacterLattice.CharacterMeasures
  intro p hp W hW hconnected a ca b cb m mq hsquare hsome hinfty c hc1 hc2 hc3
  let C : Chart j p := {
    W := ⟨W, hW⟩
    connected := hconnected
    action := a
    continuousAction := ca
    compactAction := b
    continuousCompactAction := cb
    metrizable := m
    square := hsquare
    action_some := hsome
    fixesInfinity := hinfty
    collapse := c
    collapse_some := hc1
    collapse_outside := hc2
    collapse_infinity := hc3 }
  have : MetrizableSpace C.Orbit := mq
  exact chart_measures_of_integralSheet T L C ρ hρ hB hC hD


omit [Fact p.Prime] in
theorem assemble_measures (ρ : sphereGroup T →+ ℚ) (hρ : IsSphereCoefficient T ρ)
    (hB : SpectralExistence T) (hC : CompactCovariance T L) (hD : SheetConjugacy T) :
    HS304CharacterLattice.CharacterMeasures j (sphereGroup T) ρ := by
  exact assemble_measures_of_integralSheet T L ρ hρ hB hC
    (integralSheetConjugacy_of_sheetConjugacy T L hD)


omit [Fact p.Prime] in
theorem split_glue
    (hShared : ∀ (j : ℕ) (T : Geometry j),
      Subsingleton (HS304SphereWittInputs.testWittGroup T TestSpace.point) →
        HS304SphereWittInputs.GermLocalization T ∧ HS304SphereWittInputs.OpenWittLocalization T)
    (hB : ∀ (j : ℕ) (T : Geometry j), SpectralExistence T)
    (hC : ∀ (j : ℕ) (T : Geometry j) (L : LocalizationSystem T), CompactCovariance T L)
    (hD : ∀ (j : ℕ) (T : Geometry j), SheetConjugacy T) :
    ∀ (j : ℕ) (T : Geometry j) (ρ : sphereGroup T →+ ℚ), IsSphereCoefficient T ρ →
      HS304CharacterLattice.CharacterMeasures j (sphereGroup T) ρ := by
  intro j T ρ hρ
  have hPoint : Subsingleton (HS304SphereWittInputs.testWittGroup T TestSpace.point) :=
    ⟨fun x y => (geometry_point_wittGroup_eq_zero T x).trans
      (geometry_point_wittGroup_eq_zero T y).symm⟩
  obtain ⟨hGerm, hWitt⟩ := hShared j T hPoint
  obtain ⟨L⟩ := nonempty_localizationSystem T hGerm hWitt
  exact assemble_measures T L ρ hρ (hB j T) (hC j T L) (hD j T)


omit [Fact p.Prime] in
theorem glue_of_integralSheet
    (hShared : ∀ (j : ℕ) (T : Geometry j),
      Subsingleton (HS304SphereWittInputs.testWittGroup T TestSpace.point) →
        HS304SphereWittInputs.GermLocalization T ∧ HS304SphereWittInputs.OpenWittLocalization T)
    (hB : ∀ (j : ℕ) (T : Geometry j), SpectralExistence T)
    (hC : ∀ (j : ℕ) (T : Geometry j) (L : LocalizationSystem T), CompactCovariance T L)
    (hD : ∀ (j : ℕ) (T : Geometry j) (L : LocalizationSystem T), IntegralSheetConjugacy T L) :
    ∀ (j : ℕ) (T : Geometry j) (ρ : sphereGroup T →+ ℚ), IsSphereCoefficient T ρ →
      HS304CharacterLattice.CharacterMeasures j (sphereGroup T) ρ := by
  intro j T ρ hρ
  have hPoint : Subsingleton (HS304SphereWittInputs.testWittGroup T TestSpace.point) :=
    ⟨fun x y => (geometry_point_wittGroup_eq_zero T x).trans
      (geometry_point_wittGroup_eq_zero T y).symm⟩
  obtain ⟨hGerm, hWitt⟩ := hShared j T hPoint
  obtain ⟨L⟩ := nonempty_localizationSystem T hGerm hWitt
  exact assemble_measures_of_integralSheet T L ρ hρ (hB j T) (hC j T L) (hD j T L)

end
end Submission.Obl.hs304_concrete_character_measures
