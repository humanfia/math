import Mathlib.Topology.Sheaves.EtaleSpace
import Mathlib.Topology.Sheaves.LocalPredicate
import Submission.Rado.PrimitiveLocal

namespace Submission.Rado

open Bundle CategoryTheory CategoryTheory.Limits CategoryTheory.Limits.Types Complex Filter Metric Set
  TopologicalSpace Topology
open Opposite TopCat
open TopCat.Presheaf

noncomputable section

universe u

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [ChartedSpace ℂ X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X]

namespace TwoBoundaryDirichletSolution

variable {data : TwoDisksData X} (solution : TwoBoundaryDirichletSolution data)

namespace Primitive

abbrev Space := data.UniversalCoverSpace

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem pathTransition_eq_ambientTransition (coordinates base : Space (data := data)) {z : ℂ}
    (hz : z ∈ (coordinates.coverChart.symm.trans base.coverChart).source) :
    (coordinates.coverChart.symm.trans base.coverChart) z =
      (chartAt ℂ base.1.1) ((chartAt ℂ coordinates.1.1).symm z) := by
  rw [OpenPartialHomeomorph.trans_source] at hz
  have hzCoordinates : z ∈ coordinates.diskAt.chart.target := hz.1
  let p : data.Y := coordinates.diskAt.chart.symm z
  have hpCoordinates : p ∈ coordinates.diskAt.chart.source :=
    coordinates.diskAt.chart.map_target hzCoordinates
  have hpBase : p ∈ base.diskAt.chart.source := by
    have hbaseSource := hz.2
    change coordinates.pathChartInv z ∈ base.pathChartSource at hbaseSource
    rw [TwoDisksData.UniversalCoverSpace.pathChartInv, dif_pos hzCoordinates] at hbaseSource
    exact hbaseSource.1
  have hpCoordinatesAmbient := coordinates.diskAt.mem_ambient_chart_source hpCoordinates
  have hpBaseAmbient := base.diskAt.mem_ambient_chart_source hpBase
  have hcoordinates : chartAt ℂ coordinates.1.1 p.1 = z := by
    rw [← coordinates.diskAt.chart_eq_ambient hpCoordinates]
    exact coordinates.diskAt.chart.right_inv hzCoordinates
  have hbase : chartAt ℂ base.1.1 p.1 = base.diskAt.chart p :=
    (base.diskAt.chart_eq_ambient hpBase).symm
  change base.diskAt.chart (coordinates.pathChartInv z).proj = _
  rw [TwoDisksData.UniversalCoverSpace.pathChartInv, dif_pos hzCoordinates]
  change base.diskAt.chart p = _
  rw [← hbase, ← hcoordinates]
  rw [(chartAt ℂ coordinates.1.1).left_inv hpCoordinatesAmbient]

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem eventuallyEq_pathTransition_ambientTransition
    (coordinates base : Space (data := data)) {z : ℂ}
    (hz : z ∈ (coordinates.coverChart.symm.trans base.coverChart).source) :
    (coordinates.coverChart.symm.trans base.coverChart : ℂ → ℂ) =ᶠ[𝓝 z]
      (chartAt ℂ base.1.1) ∘ (chartAt ℂ coordinates.1.1).symm := by
  filter_upwards [
    (coordinates.coverChart.symm.trans base.coverChart).open_source.mem_nhds hz] with w hw
  exact pathTransition_eq_ambientTransition coordinates base hw

theorem coverCoefficient_transition (coordinates base : Space (data := data)) {z : ℂ}
    (hz : z ∈ (coordinates.coverChart.symm.trans base.coverChart).source) :
    solution.coverCoefficient base
          ((coordinates.coverChart.symm.trans base.coverChart) z) *
        deriv (coordinates.coverChart.symm.trans base.coverChart) z =
      solution.coverCoefficient coordinates z := by
  rw [(eventuallyEq_pathTransition_ambientTransition coordinates base hz).deriv_eq]
  rw [OpenPartialHomeomorph.trans_source] at hz
  have hzCoordinates : z ∈ coordinates.diskAt.chart.target := hz.1
  let p : data.Y := coordinates.diskAt.chart.symm z
  have hpCoordinates : p ∈ coordinates.diskAt.chart.source :=
    coordinates.diskAt.chart.map_target hzCoordinates
  have hpBase : p ∈ base.diskAt.chart.source := by
    have hbaseSource := hz.2
    change coordinates.pathChartInv z ∈ base.pathChartSource at hbaseSource
    rw [TwoDisksData.UniversalCoverSpace.pathChartInv, dif_pos hzCoordinates] at hbaseSource
    exact hbaseSource.1
  have hpCoordinatesAmbient := coordinates.diskAt.mem_ambient_chart_source hpCoordinates
  have hpBaseAmbient := base.diskAt.mem_ambient_chart_source hpBase
  have hcoordinates : chartAt ℂ coordinates.1.1 p.1 = z := by
    rw [← coordinates.diskAt.chart_eq_ambient hpCoordinates]
    exact coordinates.diskAt.chart.right_inv hzCoordinates
  have hbase : chartAt ℂ base.1.1 p.1 =
      (coordinates.coverChart.symm.trans base.coverChart) z := by
    rw [pathTransition_eq_ambientTransition coordinates base hz, ← hcoordinates]
    rw [(chartAt ℂ coordinates.1.1).left_inv hpCoordinatesAmbient]
  have hcompatible := solution.holomorphicDifferential.compatible
    base.1.1 coordinates.1.1 p.1 p.2 hpBaseAmbient hpCoordinatesAmbient
  simpa only [TwoBoundaryDirichletSolution.coverCoefficient, hcoordinates, hbase,
    Function.comp_apply] using hcompatible.symm

theorem chartPrimitiveInCoordinates_hasDerivAt
    (coordinates base : Space (data := data)) {z : ℂ}
    (hz : z ∈ (coordinates.coverChart.symm.trans base.coverChart).source) :
    HasDerivAt
      (TwoBoundaryDirichletSolution.localPrimitive solution base ∘
        (coordinates.coverChart.symm.trans base.coverChart))
      (solution.coverCoefficient coordinates z) z := by
  have htarget :
      (coordinates.coverChart.symm.trans base.coverChart) z ∈ base.diskAt.chart.target :=
    by
      rw [OpenPartialHomeomorph.trans_source] at hz
      have hzCoordinates : z ∈ coordinates.diskAt.chart.target := hz.1
      have hbaseSource := hz.2
      change coordinates.pathChartInv z ∈ base.pathChartSource at hbaseSource
      rw [TwoDisksData.UniversalCoverSpace.pathChartInv, dif_pos hzCoordinates] at hbaseSource
      change base.diskAt.chart (coordinates.pathChartInv z).proj ∈ base.diskAt.chart.target
      rw [TwoDisksData.UniversalCoverSpace.pathChartInv, dif_pos hzCoordinates]
      exact base.diskAt.chart.map_source hbaseSource.1
  have htransitionAmbient : AnalyticAt ℂ
      ((chartAt ℂ base.1.1) ∘ (chartAt ℂ coordinates.1.1).symm) z := by
    rw [OpenPartialHomeomorph.trans_source] at hz
    have hzCoordinates : z ∈ coordinates.diskAt.chart.target := hz.1
    let p : data.Y := coordinates.diskAt.chart.symm z
    have hpCoordinates : p ∈ coordinates.diskAt.chart.source :=
      coordinates.diskAt.chart.map_target hzCoordinates
    have hpBase : p ∈ base.diskAt.chart.source := by
      have hbaseSource := hz.2
      change coordinates.pathChartInv z ∈ base.pathChartSource at hbaseSource
      rw [TwoDisksData.UniversalCoverSpace.pathChartInv, dif_pos hzCoordinates] at hbaseSource
      exact hbaseSource.1
    have hpCoordinatesAmbient := coordinates.diskAt.mem_ambient_chart_source hpCoordinates
    have hpBaseAmbient := base.diskAt.mem_ambient_chart_source hpBase
    have hcoordinates : chartAt ℂ coordinates.1.1 p.1 = z := by
      rw [← coordinates.diskAt.chart_eq_ambient hpCoordinates]
      exact coordinates.diskAt.chart.right_inv hzCoordinates
    simpa only [hcoordinates] using
      analyticAt_chartTransition_of_mem base.1.1 coordinates.1.1
        hpCoordinatesAmbient hpBaseAmbient
  have htransition : HasDerivAt
      (coordinates.coverChart.symm.trans base.coverChart)
      (deriv (coordinates.coverChart.symm.trans base.coverChart) z) z :=
    (htransitionAmbient.differentiableAt.hasDerivAt.congr_of_eventuallyEq
      (eventuallyEq_pathTransition_ambientTransition coordinates base hz)).congr_deriv
        (eventuallyEq_pathTransition_ambientTransition coordinates base hz).deriv_eq.symm
  exact ((solution.localPrimitive_hasDerivAt base htarget).comp z htransition).congr_deriv
    (coverCoefficient_transition solution coordinates base hz)

def chartPrimitive (base : Space (data := data)) : Space (data := data) → ℂ :=
  TwoBoundaryDirichletSolution.localPrimitive solution base ∘ base.coverChart

theorem chartPrimitive_eventuallyEq_of_eq
    (first second q : Space (data := data))
    (hqFirst : q ∈ first.coverChart.source) (hqSecond : q ∈ second.coverChart.source)
    (firstConstant secondConstant : ℂ)
    (hvalue : chartPrimitive solution first q + firstConstant =
      chartPrimitive solution second q + secondConstant) :
    (fun r => chartPrimitive solution first r + firstConstant) =ᶠ[𝓝 q]
      (fun r => chartPrimitive solution second r + secondConstant) := by
  let transition := first.coverChart.symm.trans second.coverChart
  let center := first.coverChart q
  have hcenterFirst : center ∈ first.diskAt.chart.target :=
    first.coverChart.map_source hqFirst
  have hcenterTransition : center ∈ transition.source := by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨hcenterFirst, ?_⟩
    change first.pathChartInv center ∈ second.pathChartSource
    have hfirstInv : first.pathChartInv center = q := first.pathChart.left_inv hqFirst
    rw [hfirstInv]
    exact hqSecond
  obtain ⟨radius, hradius, hball⟩ := Metric.isOpen_iff.mp transition.open_source
    center hcenterTransition
  let difference : ℂ → ℂ := fun z =>
    TwoBoundaryDirichletSolution.localPrimitive solution first z + firstConstant -
      (TwoBoundaryDirichletSolution.localPrimitive solution second (transition z) + secondConstant)
  have hdifference : DifferentiableOn ℂ difference (ball center radius) := by
    intro z hz
    have hzTransition := hball hz
    have hfirst : HasDerivAt (TwoBoundaryDirichletSolution.localPrimitive solution first)
        (solution.coverCoefficient first z) z :=
      solution.localPrimitive_hasDerivAt first hzTransition.1
    have hsecond := chartPrimitiveInCoordinates_hasDerivAt solution first second hzTransition
    exact ((hfirst.add_const firstConstant).sub
      (hsecond.add_const secondConstant)).differentiableAt.differentiableWithinAt
  have hderiv : (ball center radius).EqOn (deriv difference) 0 := by
    intro z hz
    have hzTransition := hball hz
    have hfirst : HasDerivAt (TwoBoundaryDirichletSolution.localPrimitive solution first)
        (solution.coverCoefficient first z) z :=
      solution.localPrimitive_hasDerivAt first hzTransition.1
    have hsecond := chartPrimitiveInCoordinates_hasDerivAt solution first second hzTransition
    exact ((hfirst.add_const firstConstant).sub
      (hsecond.add_const secondConstant)).deriv.trans (sub_self _)
  have hconstant : ∀ z ∈ ball center radius, difference z = difference center := by
    intro z hz
    exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
      hdifference hderiv hz (mem_ball_self hradius)
  have hcenterDifference : difference center = 0 := by
    have hfirstInv : first.pathChartInv center = q := by
      exact first.pathChart.left_inv hqFirst
    have htransitionCenter : transition center = second.coverChart q := by
      change second.diskAt.chart (first.pathChartInv center).proj = second.diskAt.chart q.proj
      rw [hfirstInv]
    change TwoBoundaryDirichletSolution.localPrimitive solution first center + firstConstant -
      (TwoBoundaryDirichletSolution.localPrimitive solution second (transition center) + secondConstant) = 0
    rw [htransitionCenter]
    exact sub_eq_zero.mpr hvalue
  have hnhds : first.coverChart.source ∩ first.coverChart ⁻¹' ball center radius ∈ 𝓝 q :=
    inter_mem (first.coverChart.open_source.mem_nhds hqFirst)
      (first.coverChart.continuousAt hqFirst (ball_mem_nhds center hradius))
  filter_upwards [hnhds] with r hr
  have hrTransition := hball hr.2
  have hfirstInv : first.pathChartInv (first.coverChart r) = r :=
    first.pathChart.left_inv hr.1
  have htransition : transition (first.coverChart r) = second.coverChart r := by
    change second.diskAt.chart (first.pathChartInv (first.coverChart r)).proj =
      second.diskAt.chart r.proj
    rw [hfirstInv]
  have hzero := (hconstant (first.coverChart r) hr.2).trans hcenterDifference
  change TwoBoundaryDirichletSolution.localPrimitive solution first (first.coverChart r) + firstConstant =
    TwoBoundaryDirichletSolution.localPrimitive solution second (second.coverChart r) + secondConstant
  rw [← htransition]
  exact sub_eq_zero.mp hzero

abbrev Base (data : TwoDisksData X) : TopCat.{u} := TopCat.of data.UniversalCoverSpace

def primitivePrelocal : PrelocalPredicate (fun _ : Base data => ℂ) where
  pred := fun {U} f => ∃ base constant,
    (∀ q : U, q.1 ∈ base.coverChart.source) ∧
      ∀ q : U, f q = chartPrimitive solution base q.1 + constant
  res := by
    intro U V inclusion f hf
    rcases hf with ⟨base, constant, hsource, heq⟩
    refine ⟨base, constant, ?_, ?_⟩
    · intro q
      exact hsource ⟨q.1, inclusion.le q.2⟩
    · intro q
      exact heq ⟨q.1, inclusion.le q.2⟩

def primitivePredicate : LocalPredicate (fun _ : Base data => ℂ) :=
  (primitivePrelocal solution).sheafify

def primitiveSheaf : Sheaf (Type _) (Base data) :=
  subsheafToTypes (primitivePredicate solution)

abbrev chartSource (base : Space (data := data)) : Opens (Base data) :=
  ⟨base.coverChart.source, base.coverChart.open_source⟩

def chartSection (base : Space (data := data)) (constant : ℂ) :
    (primitiveSheaf solution).presheaf.obj (op (chartSource base)) :=
  ⟨fun q => chartPrimitive solution base q.1 + constant,
    PrelocalPredicate.sheafifyOf ⟨base, constant, fun q => q.2, fun _ => rfl⟩⟩

def germValueCocone (q : Base data) :
    Cocone ((OpenNhds.inclusion q).op ⋙ (primitiveSheaf solution).presheaf) where
  pt := ULift.{u} ℂ
  ι := { app U := ↾fun localSection => ULift.up (localSection.1 ⟨q, (unop U).2⟩) }

def germValue (q : Base data) :
    (primitiveSheaf solution).presheaf.stalk q → ℂ :=
  fun germ => (colimit.desc _ (germValueCocone solution q) germ).down

@[simp]
theorem germValue_germ (U : Opens (Base data)) (q : Base data) (hq : q ∈ U)
    (localSection : (primitiveSheaf solution).presheaf.obj (op U)) :
    germValue solution q ((primitiveSheaf solution).presheaf.germ U q hq localSection) =
      localSection.1 ⟨q, hq⟩ := by
  dsimp [germValue, Presheaf.germ]
  refine (congrArg ULift.down
    (colimit.ι_desc_apply (germValueCocone solution q)
      (op ⟨U, hq⟩) localSection)).trans ?_
  change localSection.1 ⟨q, _⟩ = localSection.1 ⟨q, hq⟩
  congr

@[simp]
theorem germValue_colimit_ι (q : Base data) (U : (OpenNhds q)ᵒᵖ)
    (localSection : (((OpenNhds.inclusion q).op ⋙
      (primitiveSheaf solution).presheaf).obj U)) :
    germValue solution q
        (colimit.ι ((OpenNhds.inclusion q).op ⋙
          (primitiveSheaf solution).presheaf) U localSection) =
      localSection.1 ⟨q, (unop U).2⟩ := by
  dsimp [germValue]
  refine (congrArg ULift.down
    (colimit.ι_desc_apply (germValueCocone solution q) U localSection)).trans ?_
  rfl

theorem germValue_surjective (q : Base data) :
    Function.Surjective (germValue solution q) := by
  intro value
  let constant := value - chartPrimitive solution q q
  let localSection := chartSection solution q constant
  have hq : q ∈ chartSource q := by
    change q ∈ q.coverChart.source
    rw [q.coverChart_source]
    exact q.mem_pathChartSource_self
  refine ⟨(primitiveSheaf solution).presheaf.germ (chartSource q) q
    hq localSection, ?_⟩
  rw [germValue_germ]
  dsimp only [localSection, chartSection]
  simp only [constant]
  abel

theorem primitiveSections_agree_locally (q : Base data)
    (U V : OpenNhds q)
    (sectionU : ∀ _ : U.1, ℂ) (hsectionU : (primitivePredicate solution).pred sectionU)
    (sectionV : ∀ _ : V.1, ℂ) (hsectionV : (primitivePredicate solution).pred sectionV)
    (hvalue : sectionU ⟨q, U.2⟩ = sectionV ⟨q, V.2⟩) :
    ∃ (W : OpenNhds q) (inclusionU : W ⟶ U) (inclusionV : W ⟶ V),
      ∀ w : W.1, sectionU (inclusionU w : U.1) = sectionV (inclusionV w : V.1) := by
  rcases hsectionU ⟨q, U.2⟩ with ⟨localU, hqLocalU, inclusionLocalU,
    baseU, constantU, hsourceU, heqU⟩
  rcases hsectionV ⟨q, V.2⟩ with ⟨localV, hqLocalV, inclusionLocalV,
    baseV, constantV, hsourceV, heqV⟩
  have hbaseValue : chartPrimitive solution baseU q + constantU =
      chartPrimitive solution baseV q + constantV := by
    calc
      chartPrimitive solution baseU q + constantU =
          sectionU ⟨q, inclusionLocalU.le hqLocalU⟩ := (heqU ⟨q, hqLocalU⟩).symm
      _ = sectionU ⟨q, U.2⟩ := by
        congr
      _ = sectionV ⟨q, V.2⟩ := hvalue
      _ = sectionV ⟨q, inclusionLocalV.le hqLocalV⟩ := by
        congr
      _ = chartPrimitive solution baseV q + constantV := heqV ⟨q, hqLocalV⟩
  have hbasic := chartPrimitive_eventuallyEq_of_eq solution baseU baseV q
    (hsourceU ⟨q, hqLocalU⟩) (hsourceV ⟨q, hqLocalV⟩)
    constantU constantV hbaseValue
  change {r | chartPrimitive solution baseU r + constantU =
    chartPrimitive solution baseV r + constantV} ∈ 𝓝 q at hbasic
  rcases mem_nhds_iff.mp hbasic with ⟨agreement, hagreement, hopenAgreement, hqAgreement⟩
  let localUNhds : OpenNhds q := ⟨localU, hqLocalU⟩
  let localVNhds : OpenNhds q := ⟨localV, hqLocalV⟩
  let agreementNhds : OpenNhds q := ⟨⟨agreement, hopenAgreement⟩, hqAgreement⟩
  let W : OpenNhds q := (localUNhds ⊓ localVNhds) ⊓ agreementNhds
  let inclusionU : W ⟶ U := homOfLE (by
    intro w hw
    exact inclusionLocalU.le hw.1.1)
  let inclusionV : W ⟶ V := homOfLE (by
    intro w hw
    exact inclusionLocalV.le hw.1.2)
  refine ⟨W, inclusionU, inclusionV, ?_⟩
  intro w
  have hwU : w.1 ∈ localU := w.2.1.1
  have hwV : w.1 ∈ localV := w.2.1.2
  have hwAgreement := hagreement w.2.2
  change sectionU ⟨w.1, _⟩ = sectionV ⟨w.1, _⟩
  calc
    sectionU ⟨w.1, _⟩ = chartPrimitive solution baseU w.1 + constantU :=
      heqU ⟨w.1, hwU⟩
    _ = chartPrimitive solution baseV w.1 + constantV := hwAgreement
    _ = sectionV ⟨w.1, _⟩ := (heqV ⟨w.1, hwV⟩).symm

theorem germValue_injective (q : Base data) :
    Function.Injective (germValue solution q) := by
  intro germU germV hvalue
  obtain ⟨U, ⟨sectionU, hsectionU⟩, rfl⟩ := jointly_surjective' germU
  obtain ⟨V, ⟨sectionV, hsectionV⟩, rfl⟩ := jointly_surjective' germV
  have hpoint : sectionU ⟨q, (unop U).2⟩ = sectionV ⟨q, (unop V).2⟩ := by
    calc
      sectionU ⟨q, (unop U).2⟩ = germValue solution q
          (colimit.ι ((OpenNhds.inclusion q).op ⋙
            (primitiveSheaf solution).presheaf) U ⟨sectionU, hsectionU⟩) :=
        (germValue_colimit_ι solution q U ⟨sectionU, hsectionU⟩).symm
      _ = germValue solution q
          (colimit.ι ((OpenNhds.inclusion q).op ⋙
            (primitiveSheaf solution).presheaf) V ⟨sectionV, hsectionV⟩) := hvalue
      _ = sectionV ⟨q, (unop V).2⟩ :=
        germValue_colimit_ι solution q V ⟨sectionV, hsectionV⟩
  rcases primitiveSections_agree_locally solution q (unop U) (unop V)
    sectionU hsectionU sectionV hsectionV hpoint with
    ⟨W, inclusionU, inclusionV, heq⟩
  let common : (primitiveSheaf solution).presheaf.obj (op W.1) :=
    ⟨fun w => sectionU (inclusionU w : (unop U).1),
      (primitivePredicate solution).res
        (homOfLE inclusionU.le : W.1 ⟶ (unop U).1) sectionU hsectionU⟩
  have hUCommon :
      colimit.ι ((OpenNhds.inclusion q).op ⋙ (primitiveSheaf solution).presheaf) U
          ⟨sectionU, hsectionU⟩ =
        colimit.ι ((OpenNhds.inclusion q).op ⋙ (primitiveSheaf solution).presheaf)
          (op W) common :=
    colimit_sound inclusionU.op (Subtype.ext rfl)
  have hVCommon :
      colimit.ι ((OpenNhds.inclusion q).op ⋙ (primitiveSheaf solution).presheaf) V
          ⟨sectionV, hsectionV⟩ =
        colimit.ι ((OpenNhds.inclusion q).op ⋙ (primitiveSheaf solution).presheaf)
          (op W) common :=
    colimit_sound inclusionV.op (Subtype.ext (funext heq).symm)
  exact hUCommon.trans hVCommon.symm

theorem primitiveSectionDifference_isLocallyConstant (U : Opens (Base data))
    (sectionU sectionV : U → ℂ)
    (hsectionU : (primitivePredicate solution).pred sectionU)
    (hsectionV : (primitivePredicate solution).pred sectionV) :
    IsLocallyConstant (fun q => sectionU q - sectionV q) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro q
  rcases hsectionU q with ⟨localU, hqLocalU, inclusionU,
    baseU, constantU, hsourceU, heqU⟩
  rcases hsectionV q with ⟨localV, hqLocalV, inclusionV,
    baseV, constantV, hsourceV, heqV⟩
  let difference := sectionU q - sectionV q
  have heqUq : sectionU q = chartPrimitive solution baseU q.1 + constantU := by
    calc
      sectionU q = sectionU ⟨q.1, inclusionU.le hqLocalU⟩ := by congr
      _ = chartPrimitive solution baseU q.1 + constantU := heqU ⟨q.1, hqLocalU⟩
  have heqVq : sectionV q = chartPrimitive solution baseV q.1 + constantV := by
    calc
      sectionV q = sectionV ⟨q.1, inclusionV.le hqLocalV⟩ := by congr
      _ = chartPrimitive solution baseV q.1 + constantV := heqV ⟨q.1, hqLocalV⟩
  have hbaseValue : chartPrimitive solution baseU q.1 + constantU =
      chartPrimitive solution baseV q.1 + (constantV + difference) := by
    calc
      chartPrimitive solution baseU q.1 + constantU = sectionU q := heqUq.symm
      _ = sectionV q + difference := by dsimp only [difference]; ring
      _ = (chartPrimitive solution baseV q.1 + constantV) + difference := by rw [heqVq]
      _ = chartPrimitive solution baseV q.1 + (constantV + difference) := by ring
  have hbasic := chartPrimitive_eventuallyEq_of_eq solution baseU baseV q.1
    (hsourceU ⟨q.1, hqLocalU⟩) (hsourceV ⟨q.1, hqLocalV⟩)
    constantU (constantV + difference) hbaseValue
  have hlocalUNhds : {r : U | r.1 ∈ localU} ∈ 𝓝 q :=
    (localU.isOpen.preimage continuous_subtype_val).mem_nhds hqLocalU
  have hlocalVNhds : {r : U | r.1 ∈ localV} ∈ 𝓝 q :=
    (localV.isOpen.preimage continuous_subtype_val).mem_nhds hqLocalV
  have hbasicSubtype := hbasic.comp_tendsto continuous_subtype_val.continuousAt
  filter_upwards [hlocalUNhds, hlocalVNhds, hbasicSubtype] with r hrU hrV hrBasic
  have heqUr : sectionU r = chartPrimitive solution baseU r.1 + constantU := by
    calc
      sectionU r = sectionU ⟨r.1, inclusionU.le hrU⟩ := by congr
      _ = chartPrimitive solution baseU r.1 + constantU := heqU ⟨r.1, hrU⟩
  have heqVr : sectionV r = chartPrimitive solution baseV r.1 + constantV := by
    calc
      sectionV r = sectionV ⟨r.1, inclusionV.le hrV⟩ := by congr
      _ = chartPrimitive solution baseV r.1 + constantV := heqV ⟨r.1, hrV⟩
  change chartPrimitive solution baseU r.1 + constantU =
    chartPrimitive solution baseV r.1 + (constantV + difference) at hrBasic
  rw [heqUr, heqVr]
  dsimp only [difference] at hrBasic ⊢
  linear_combination hrBasic

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem connectedSpace_chartSource (base : Space (data := data)) :
    ConnectedSpace (chartSource base) := by
  have htarget : IsConnected base.coverChart.target := by
    rw [TwoDisksData.UniversalCoverSpace.coverChart_target, base.diskAt.target_eq_ball]
    exact Metric.isConnected_ball base.diskAt.radius_pos
  letI : ConnectedSpace base.coverChart.target := isConnected_iff_connectedSpace.mp htarget
  exact (base.coverChart.toHomeomorphSourceTarget.connectedSpace_iff).2 inferInstance

theorem primitiveSections_eq_on_chartSource (base : Space (data := data))
    (sectionU sectionV : chartSource base → ℂ)
    (hsectionU : (primitivePredicate solution).pred sectionU)
    (hsectionV : (primitivePredicate solution).pred sectionV)
    (q : Space (data := data)) (hq : q ∈ base.coverChart.source)
    (hvalue : sectionU ⟨q, hq⟩ = sectionV ⟨q, hq⟩) : sectionU = sectionV := by
  letI : ConnectedSpace (chartSource base) := connectedSpace_chartSource base
  have hlocal := primitiveSectionDifference_isLocallyConstant solution
    (chartSource base) sectionU sectionV hsectionU hsectionV
  funext r
  have heq := hlocal.apply_eq_of_preconnectedSpace r ⟨q, hq⟩
  have hzero : sectionU ⟨q, hq⟩ - sectionV ⟨q, hq⟩ = 0 := sub_eq_zero.mpr hvalue
  rw [hzero] at heq
  exact sub_eq_zero.mp heq

theorem germ_bijective_on_chartSource (base : Space (data := data))
    (q : Base data) (hq : q ∈ chartSource base) : Function.Bijective
    ((primitiveSheaf solution).presheaf.germ (chartSource base) q hq) := by
  constructor
  · intro sectionU sectionV hgerm
    apply Subtype.ext
    apply primitiveSections_eq_on_chartSource solution base sectionU.1 sectionV.1
      sectionU.2 sectionV.2 q hq
    have hvalue := congrArg (germValue solution q) hgerm
    calc
      sectionU.1 ⟨q, hq⟩ = germValue solution q
          ((primitiveSheaf solution).presheaf.germ (chartSource base) q hq sectionU) :=
        (germValue_germ solution (chartSource base) q hq sectionU).symm
      _ = germValue solution q
          ((primitiveSheaf solution).presheaf.germ (chartSource base) q hq sectionV) := hvalue
      _ = sectionV.1 ⟨q, hq⟩ :=
        germValue_germ solution (chartSource base) q hq sectionV
  · intro germ
    let value := germValue solution q germ
    let constant := value - chartPrimitive solution base q
    let localSection := chartSection solution base constant
    refine ⟨localSection, ?_⟩
    apply germValue_injective solution q
    rw [germValue_germ]
    dsimp only [localSection, chartSection, constant, value]
    ring

abbrev PrimitiveEtale := (primitiveSheaf solution).presheaf.EtaleSpace

theorem isCoveringMap_primitiveEtale : IsCoveringMap
    (Presheaf.EtaleSpace.base (F := (primitiveSheaf solution).presheaf)) := by
  apply Presheaf.EtaleSpace.isCoveringMap_base
  intro base
  refine ⟨chartSource base, base.mem_pathChartSource_self, ?_⟩
  intro q hq
  exact germ_bijective_on_chartSource solution base q hq

def rootEtale : PrimitiveEtale solution where
  base := TwoDisksData.UniversalCoverSpace.root (data := data)
  germ := (primitiveSheaf solution).presheaf.germ
    (chartSource (TwoDisksData.UniversalCoverSpace.root (data := data)))
    (TwoDisksData.UniversalCoverSpace.root (data := data))
    (TwoDisksData.UniversalCoverSpace.root (data := data)).mem_pathChartSource_self
    (chartSection solution (TwoDisksData.UniversalCoverSpace.root (data := data)) 0)

def primitiveLift : C(Base data, PrimitiveEtale solution) :=
  Classical.choose
    ((isCoveringMap_primitiveEtale solution).existsUnique_continuousMap_lifts
      (ContinuousMap.id (Base data)) (TwoDisksData.UniversalCoverSpace.root (data := data))
      (rootEtale solution) rfl)

theorem primitiveLift_base (q : Base data) : (primitiveLift solution q).base = q := by
  have hspec := Classical.choose_spec
    ((isCoveringMap_primitiveEtale solution).existsUnique_continuousMap_lifts
      (ContinuousMap.id (Base data)) (TwoDisksData.UniversalCoverSpace.root (data := data))
      (rootEtale solution) rfl)
  exact congr_fun hspec.1.2 q

def holomorphicPrimitivePullback (q : Space (data := data)) : ℂ :=
  germValue solution (primitiveLift solution q).base (primitiveLift solution q).germ

theorem holomorphicPrimitivePullback_eventuallyEq_chartPrimitive
    (q : Space (data := data)) :
    ∃ base constant, q ∈ base.coverChart.source ∧
      holomorphicPrimitivePullback solution =ᶠ[𝓝 q]
        (fun r => chartPrimitive solution base r + constant) := by
  let lifted := primitiveLift solution q
  rcases (primitiveSheaf solution).presheaf.exists_germ_eq lifted.germ with
    ⟨U, hliftedU, localSection, hgerm⟩
  have hqU : q ∈ U := by
    rw [← primitiveLift_base solution q]
    exact hliftedU
  rcases localSection.2 ⟨q, hqU⟩ with
    ⟨V, hqV, inclusion, base, constant, hsource, heq⟩
  refine ⟨base, constant, hsource ⟨q, hqV⟩, ?_⟩
  have hliftEventually := (primitiveLift solution).continuous.continuousAt.eventually
    (lifted.eventually_nhds hliftedU localSection hgerm)
  have hVEventually : {r | r ∈ V} ∈ 𝓝 q := V.isOpen.mem_nhds hqV
  filter_upwards [hliftEventually, hVEventually] with r hrLift hrV
  rcases hrLift with ⟨hrU, hrGerm⟩
  have hbase := primitiveLift_base solution r
  change germValue solution (primitiveLift solution r).base
      (primitiveLift solution r).germ = chartPrimitive solution base r + constant
  rw [hrGerm, germValue_germ]
  have hsection : localSection.1 ⟨(primitiveLift solution r).base, hrU⟩ =
      localSection.1 ⟨r, inclusion.le hrV⟩ := by
    exact congrArg localSection.1 (Subtype.ext hbase)
  rw [hsection]
  exact heq ⟨r, hrV⟩

theorem exists_holomorphicPrimitive_pullback :
    ∃ f : Space (data := data) → ℂ,
      ∀ q, ∃ base constant, q ∈ base.coverChart.source ∧
        f =ᶠ[𝓝 q] (fun r => chartPrimitive solution base r + constant) :=
  ⟨holomorphicPrimitivePullback solution,
    holomorphicPrimitivePullback_eventuallyEq_chartPrimitive solution⟩

theorem holomorphicPrimitivePullback_hasDerivAt_inCoordinates
    (q : Space (data := data)) :
    HasDerivAt (holomorphicPrimitivePullback solution ∘ q.coverChart.symm)
      (solution.coverCoefficient q (q.coverChart q)) (q.coverChart q) := by
  rcases holomorphicPrimitivePullback_eventuallyEq_chartPrimitive solution q with
    ⟨base, constant, hqBase, hevent⟩
  have hqCoordinates : q ∈ q.coverChart.source := q.mem_pathChartSource_self
  have hzTarget : q.coverChart q ∈ q.diskAt.chart.target :=
    q.coverChart.map_source hqCoordinates
  have hzTransition : q.coverChart q ∈
      (q.coverChart.symm.trans base.coverChart).source := by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨hzTarget, ?_⟩
    change q.pathChartInv (q.coverChart q) ∈ base.pathChartSource
    have hinv : q.pathChartInv (q.coverChart q) = q := by
      change q.pathChartInv (q.diskAt.chart q.proj) = q
      exact q.pathChart.left_inv hqCoordinates
    rw [hinv]
    exact hqBase
  have hmodel :=
    (chartPrimitiveInCoordinates_hasDerivAt solution q base hzTransition).add_const constant
  apply hmodel.congr_of_eventuallyEq
  have hinv : q.coverChart.symm (q.coverChart q) = q :=
    q.coverChart.left_inv hqCoordinates
  have htend : Tendsto q.coverChart.symm (𝓝 (q.coverChart q)) (𝓝 q) := by
    have hcontinuous := q.coverChart.continuousAt_symm hzTarget
    rw [ContinuousAt, hinv] at hcontinuous
    exact hcontinuous
  have heventCoordinates := hevent.comp_tendsto htend
  filter_upwards [heventCoordinates,
    (q.coverChart.symm.trans base.coverChart).open_source.mem_nhds hzTransition] with z hz _
  change holomorphicPrimitivePullback solution (q.coverChart.symm z) =
    solution.localPrimitive base ((q.coverChart.symm.trans base.coverChart) z) + constant
  exact hz

theorem holomorphicPrimitive_pullback_continuous :
    Continuous (holomorphicPrimitivePullback solution) := by
  rw [continuous_iff_continuousAt]
  intro q
  rcases holomorphicPrimitivePullback_eventuallyEq_chartPrimitive solution q with
    ⟨base, constant, hqBase, hevent⟩
  have htarget : base.coverChart q ∈ base.diskAt.chart.target :=
    base.coverChart.map_source hqBase
  have hmodel : ContinuousAt (fun r => chartPrimitive solution base r + constant) q :=
    ((solution.localPrimitive_hasDerivAt base htarget).continuousAt.comp
      (base.coverChart.continuousAt hqBase)).add continuousAt_const
  exact hmodel.congr_of_eventuallyEq hevent

theorem holomorphicPrimitive_pullback_nonconstant :
    ¬(∀ q r, holomorphicPrimitivePullback solution q =
      holomorphicPrimitivePullback solution r) := by
  intro hconstant
  have hcenter : ∀ p : data.Y,
      solution.holomorphicDifferential.coefficient p.1 (chartAt ℂ p.1 p.1) = 0 := by
    intro p
    obtain ⟨q, hq⟩ := TwoDisksData.UniversalCoverSpace.surjective_proj p
    have hderiv := holomorphicPrimitivePullback_hasDerivAt_inCoordinates solution q
    have hzero : HasDerivAt
        (holomorphicPrimitivePullback solution ∘ q.coverChart.symm) 0 (q.coverChart q) :=
      (hasDerivAt_const (q.coverChart q) (holomorphicPrimitivePullback solution q)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z => hconstant _ q)
    have hcoefficient : solution.coverCoefficient q (q.coverChart q) = 0 :=
      hderiv.unique hzero
    have hqSource : q.proj ∈ q.diskAt.chart.source := q.mem_pathChartSource_self.1
    have hambient : q.coverChart q = chartAt ℂ q.1.1 q.1.1 :=
      q.diskAt.chart_eq_ambient hqSource
    rw [hambient] at hcoefficient
    change solution.holomorphicDifferential.coefficient q.1.1
      (chartAt ℂ q.1.1 q.1.1) = 0 at hcoefficient
    subst p
    exact hcoefficient
  have hlocallyConstant :=
    solution.isLocallyConstant_restrict_of_center_coefficient_eq_zero hcenter
  letI : ConnectedSpace data.Y := data.connectedSpace_Y
  apply solution.nonconstantOn_Y
  intro x y
  exact hlocallyConstant.apply_eq_of_preconnectedSpace x y

theorem exists_analytic_chart_representation (q : Space (data := data)) :
    ∃ radius > 0, ∃ g : ℂ → ℂ,
      ball (q.coverChart q) radius ⊆ q.coverChart.target ∧
      AnalyticOnNhd ℂ g (ball (q.coverChart q) radius) ∧
      ∀ z ∈ ball (q.coverChart q) radius,
        holomorphicPrimitivePullback solution (q.coverChart.symm z) = g z := by
  rcases holomorphicPrimitivePullback_eventuallyEq_chartPrimitive solution q with
    ⟨base, constant, hqBase, hevent⟩
  change {r | holomorphicPrimitivePullback solution r =
    chartPrimitive solution base r + constant} ∈ 𝓝 q at hevent
  rcases mem_nhds_iff.mp hevent with
    ⟨agreement, hagreement, hopenAgreement, hqAgreement⟩
  have hqCoordinates : q ∈ q.coverChart.source := q.mem_pathChartSource_self
  have hzTarget : q.coverChart q ∈ q.coverChart.target :=
    q.coverChart.map_source hqCoordinates
  have hzTransition : q.coverChart q ∈
      (q.coverChart.symm.trans base.coverChart).source := by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨hzTarget, ?_⟩
    have hinv : q.pathChartInv (q.coverChart q) = q := by
      change q.pathChartInv (q.diskAt.chart q.proj) = q
      exact q.pathChart.left_inv hqCoordinates
    change q.pathChartInv (q.coverChart q) ∈ base.pathChartSource
    rw [hinv]
    exact hqBase
  let coordinateOpen := (q.coverChart.symm.trans base.coverChart).source ∩
    (q.coverChart.target ∩ q.coverChart.symm ⁻¹' agreement)
  have hopenCoordinate : IsOpen coordinateOpen :=
    (q.coverChart.symm.trans base.coverChart).open_source.inter
      (q.coverChart.isOpen_inter_preimage_symm hopenAgreement)
  have hzCoordinate : q.coverChart q ∈ coordinateOpen := by
    refine ⟨hzTransition, hzTarget, ?_⟩
    change q.pathChartInv (q.diskAt.chart q.proj) ∈ agreement
    have hinv : q.pathChartInv (q.diskAt.chart q.proj) = q :=
      q.pathChart.left_inv hqCoordinates
    rw [hinv]
    exact hqAgreement
  obtain ⟨radius, hradius, hball⟩ :=
    Metric.isOpen_iff.mp hopenCoordinate (q.coverChart q) hzCoordinate
  let g : ℂ → ℂ := fun z =>
    solution.localPrimitive base ((q.coverChart.symm.trans base.coverChart) z) + constant
  refine ⟨radius, hradius, g, ?_, ?_, ?_⟩
  · intro z hz
    exact (hball hz).2.1
  · apply DifferentiableOn.analyticOnNhd ?_ isOpen_ball
    intro z hz
    exact ((chartPrimitiveInCoordinates_hasDerivAt solution q base (hball hz).1).add_const
      constant).differentiableAt.differentiableWithinAt
  · intro z hz
    have hzCoordinate := hball hz
    have heq := hagreement hzCoordinate.2.2
    change holomorphicPrimitivePullback solution (q.coverChart.symm z) =
      chartPrimitive solution base (q.coverChart.symm z) + constant at heq
    change holomorphicPrimitivePullback solution (q.coverChart.symm z) = g z
    exact heq

def locallyConstantPoints : Set (Space (data := data)) :=
  {q | holomorphicPrimitivePullback solution =ᶠ[𝓝 q]
    (fun _ => holomorphicPrimitivePullback solution q)}

theorem isOpen_locallyConstantPoints : IsOpen (locallyConstantPoints solution) := by
  apply isOpen_iff_mem_nhds.mpr
  intro q hq
  change {r | holomorphicPrimitivePullback solution r =
    holomorphicPrimitivePullback solution q} ∈ 𝓝 q at hq
  rcases mem_nhds_iff.mp hq with ⟨U, hU, hopenU, hqU⟩
  apply mem_of_superset (hopenU.mem_nhds hqU)
  intro r hr
  change holomorphicPrimitivePullback solution =ᶠ[𝓝 r]
    (fun _ => holomorphicPrimitivePullback solution r)
  filter_upwards [hopenU.mem_nhds hr] with s hs
  exact (hU hs).trans (hU hr).symm

theorem isOpen_compl_locallyConstantPoints :
    IsOpen (locallyConstantPoints solution)ᶜ := by
  apply isOpen_iff_mem_nhds.mpr
  intro q hq
  have hqNot : q ∉ locallyConstantPoints solution := hq
  rcases exists_analytic_chart_representation solution q with
    ⟨radius, hradius, g, hballTarget, hanalytic, hrepresentation⟩
  have hqCoordinates : q ∈ q.coverChart.source := q.mem_pathChartSource_self
  have hneighborhood : q.coverChart.source ∩
      q.coverChart ⁻¹' ball (q.coverChart q) radius ∈ 𝓝 q :=
    inter_mem (q.coverChart.open_source.mem_nhds hqCoordinates)
      (q.coverChart.continuousAt hqCoordinates (ball_mem_nhds _ hradius))
  apply mem_of_superset hneighborhood
  intro r hr
  show r ∈ (locallyConstantPoints solution)ᶜ
  intro hrConstant
  change holomorphicPrimitivePullback solution =ᶠ[𝓝 r]
    (fun _ => holomorphicPrimitivePullback solution r) at hrConstant
  have hzTarget : q.coverChart q ∈ q.coverChart.target :=
    q.coverChart.map_source hqCoordinates
  have hrTarget : q.coverChart r ∈ q.coverChart.target :=
    q.coverChart.map_source hr.1
  have hinvR : q.coverChart.symm (q.coverChart r) = r := q.coverChart.left_inv hr.1
  have htendR : Tendsto q.coverChart.symm (𝓝 (q.coverChart r)) (𝓝 r) := by
    have hcontinuous := q.coverChart.continuousAt_symm hrTarget
    rw [ContinuousAt, hinvR] at hcontinuous
    exact hcontinuous
  have hrCoordinates := hrConstant.comp_tendsto htendR
  have hgConstant : g =ᶠ[𝓝 (q.coverChart r)]
      (fun _ => holomorphicPrimitivePullback solution r) := by
    filter_upwards [hrCoordinates, isOpen_ball.mem_nhds hr.2] with z hz hzb
    calc
      g z = holomorphicPrimitivePullback solution (q.coverChart.symm z) :=
        (hrepresentation z hzb).symm
      _ = holomorphicPrimitivePullback solution r := hz
  have hidentity : (ball (q.coverChart q) radius).EqOn g
      (fun _ => holomorphicPrimitivePullback solution r) :=
    hanalytic.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball _ _).isPreconnected hr.2 hgConstant
  have hcenterBall : q.coverChart q ∈ ball (q.coverChart q) radius :=
    mem_ball_self hradius
  have hfq : holomorphicPrimitivePullback solution q =
      holomorphicPrimitivePullback solution r := by
    calc
      holomorphicPrimitivePullback solution q =
          holomorphicPrimitivePullback solution (q.coverChart.symm (q.coverChart q)) := by
        rw [q.coverChart.left_inv hqCoordinates]
      _ = g (q.coverChart q) := hrepresentation _ hcenterBall
      _ = holomorphicPrimitivePullback solution r := hidentity hcenterBall
  apply hqNot
  change holomorphicPrimitivePullback solution =ᶠ[𝓝 q]
    (fun _ => holomorphicPrimitivePullback solution q)
  filter_upwards [hneighborhood] with s hs
  have hsRepresentation := hrepresentation (q.coverChart s) hs.2
  rw [q.coverChart.left_inv hs.1] at hsRepresentation
  calc
    holomorphicPrimitivePullback solution s = g (q.coverChart s) := hsRepresentation
    _ = holomorphicPrimitivePullback solution r := hidentity hs.2
    _ = holomorphicPrimitivePullback solution q := hfq.symm

theorem not_mem_locallyConstantPoints (q : Space (data := data)) :
    q ∉ locallyConstantPoints solution := by
  intro hq
  have hclosed : IsClosed (locallyConstantPoints solution) := by
    simpa using (isOpen_compl_locallyConstantPoints solution).isClosed_compl
  have hall : locallyConstantPoints solution = Set.univ :=
    IsClopen.eq_univ ⟨hclosed, isOpen_locallyConstantPoints solution⟩ ⟨q, hq⟩
  have hlocallyConstant : IsLocallyConstant (holomorphicPrimitivePullback solution) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro r
    have hr : r ∈ locallyConstantPoints solution := by rw [hall]; exact mem_univ r
    exact hr
  apply holomorphicPrimitive_pullback_nonconstant solution
  intro first second
  exact hlocallyConstant.apply_eq_of_preconnectedSpace first second

theorem holomorphicPrimitive_pullback_isDiscrete_fiber (value : ℂ) :
    IsDiscrete (holomorphicPrimitivePullback solution ⁻¹' {value}) := by
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro q hqFiber
  have hfq : holomorphicPrimitivePullback solution q = value := by
    simpa only [mem_preimage, mem_singleton_iff] using hqFiber
  rcases exists_analytic_chart_representation solution q with
    ⟨radius, hradius, g, hballTarget, hanalytic, hrepresentation⟩
  have hqSource : q ∈ q.coverChart.source := q.mem_pathChartSource_self
  have hcenterBall : q.coverChart q ∈ ball (q.coverChart q) radius :=
    mem_ball_self hradius
  have hgCenter : g (q.coverChart q) = value := by
    rw [← hrepresentation _ hcenterBall]
    simpa only [q.coverChart.left_inv hqSource] using hfq
  rcases (hanalytic (q.coverChart q) hcenterBall).eventually_eq_or_eventually_ne
      (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => value) (q.coverChart q)) with
      hconstant | hisolated
  · exfalso
    apply not_mem_locallyConstantPoints solution q
    change holomorphicPrimitivePullback solution =ᶠ[𝓝 q]
      (fun _ => holomorphicPrimitivePullback solution q)
    have hconstantCoordinates := Filter.EventuallyEq.comp_tendsto hconstant
      (q.coverChart.continuousAt hqSource)
    have hneighborhood : q.coverChart.source ∩
        q.coverChart ⁻¹' ball (q.coverChart q) radius ∈ 𝓝 q :=
      inter_mem (q.coverChart.open_source.mem_nhds hqSource)
        (q.coverChart.continuousAt hqSource (ball_mem_nhds _ hradius))
    filter_upwards [hconstantCoordinates, hneighborhood] with r hrConstant hr
    have hrRepresentation := hrepresentation (q.coverChart r) hr.2
    rw [q.coverChart.left_inv hr.1] at hrRepresentation
    calc
      holomorphicPrimitivePullback solution r = g (q.coverChart r) := hrRepresentation
      _ = value := hrConstant
      _ = holomorphicPrimitivePullback solution q := hfq.symm
  · rw [eventually_nhdsWithin_iff] at hisolated
    have hcoordinateNeighborhood :
        {z | z ∈ ball (q.coverChart q) radius ∧
          (z ≠ q.coverChart q → g z ≠ value)} ∈ 𝓝 (q.coverChart q) := by
      filter_upwards [ball_mem_nhds (q.coverChart q) hradius, hisolated] with z hzb hz
      exact ⟨hzb, hz⟩
    rcases _root_.mem_nhds_iff.mp hcoordinateNeighborhood with
      ⟨coordinateNeighborhood, hcoordinateSubset, hopenCoordinate, hcenterCoordinate⟩
    let coverNeighborhood := q.coverChart.source ∩
      q.coverChart ⁻¹' coordinateNeighborhood
    refine ⟨coverNeighborhood, q.coverChart.isOpen_inter_preimage hopenCoordinate, ?_⟩
    apply Set.ext
    intro r
    constructor
    · rintro ⟨hrNeighborhood, hrFiber⟩
      have hrSource : r ∈ q.coverChart.source := hrNeighborhood.1
      have hrCoordinate := hcoordinateSubset hrNeighborhood.2
      have hfr : holomorphicPrimitivePullback solution r = value := by
        simpa only [mem_preimage, mem_singleton_iff] using hrFiber
      have hrRepresentation := hrepresentation (q.coverChart r) hrCoordinate.1
      rw [q.coverChart.left_inv hrSource] at hrRepresentation
      have hgValue : g (q.coverChart r) = value := hrRepresentation.symm.trans hfr
      have hchart : q.coverChart r = q.coverChart q := by
        by_contra hne
        exact hrCoordinate.2 hne hgValue
      have hrq : r = q := q.coverChart.injOn hrSource hqSource hchart
      simpa only [mem_singleton_iff] using hrq
    · intro hr
      have hrq : r = q := by simpa only [mem_singleton_iff] using hr
      subst r
      exact ⟨⟨hqSource, hcenterCoordinate⟩, hqFiber⟩

end Primitive

end TwoBoundaryDirichletSolution

end
end Submission.Rado
