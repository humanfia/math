import Submission.HopfRinowExt.GeodesicFlow
import Submission.HopfRinowExt.DifferentiableFlow
import Mathlib.Analysis.Complex.Tietze

open Bundle Metric Set
open scoped NNReal ContDiff Manifold Topology Interval

namespace Submission.GeodesicFlowCompact

open Submission.DifferentiableFlow

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {a b : ℝ} (hab : a ≤ b)

/-- Restrict a jointly continuous local flow to a compact time interval. -/
noncomputable def selectedPath (flow : X × ℝ → X) (center : X) (radius : ℝ)
    (hflow : ContinuousOn flow (closedBall center radius ×ˢ Icc a b))
    (initial : closedBall center radius) : IccPath a b X where
  toFun time := flow (initial, time)
  continuous_toFun :=
    hflow.comp_continuous (continuous_const.prodMk continuous_subtype_val)
      (fun time => ⟨initial.2, time.2⟩)

omit [NormedSpace ℝ X] in
@[simp]
theorem selectedPath_apply (flow : X × ℝ → X) (center : X) (radius : ℝ)
    (hflow : ContinuousOn flow (closedBall center radius ×ˢ Icc a b))
    (initial : closedBall center radius) (time : Icc a b) :
    selectedPath flow center radius hflow initial time = flow (initial, time) :=
  rfl

omit [NormedSpace ℝ X] in
/-- Joint continuity on a compact state-time product gives continuity of the
curried family in the sup-norm topology on compact paths. -/
theorem continuous_selectedPath [ProperSpace X]
    (hab : a ≤ b) (flow : X × ℝ → X) (center : X) (radius : ℝ)
    (hflow : ContinuousOn flow (closedBall center radius ×ˢ Icc a b)) :
    Continuous (selectedPath flow center radius hflow :
      closedBall center radius → IccPath a b X) := by
  letI : Nonempty (Icc a b) := ⟨⟨a, left_mem_Icc.mpr hab⟩⟩
  have hcompact : IsCompact (closedBall center radius ×ˢ Icc a b) :=
    (isCompact_closedBall center radius).prod isCompact_Icc
  have huniform := hcompact.uniformContinuousOn_of_continuous hflow
  rw [Metric.continuous_iff]
  intro initial ε hε
  obtain ⟨δ, hδ, hcontrol⟩ := Metric.uniformContinuousOn_iff.mp huniform ε hε
  refine ⟨δ, hδ, fun nearby hnearby => ?_⟩
  rw [ContinuousMap.dist_lt_iff_of_nonempty]
  intro time
  apply hcontrol (nearby, time) ⟨nearby.2, time.2⟩
    (initial, time) ⟨initial.2, time.2⟩
  simpa only [dist_prod_same_right, Subtype.dist_eq] using hnearby

/-- A total map into a closed ball which is the evident subtype inclusion on
the ball and falls back to its center outside. -/
noncomputable def closedBallFallback (center : X) (radius : ℝ≥0) (point : X) :
    closedBall center radius := by
  classical
  exact if hpoint : point ∈ closedBall center radius then ⟨point, hpoint⟩
    else ⟨center, mem_closedBall_self radius.coe_nonneg⟩

omit [NormedSpace ℝ X] in
@[simp]
theorem closedBallFallback_of_mem (center : X) (radius : ℝ≥0) (point : X)
    (hpoint : point ∈ closedBall center radius) :
    closedBallFallback center radius point = ⟨point, hpoint⟩ := by
  simp [closedBallFallback, hpoint]

omit [NormedSpace ℝ X] in
theorem continuousAt_closedBallFallback (center : X) (radius : ℝ≥0) {point : X}
    (hpoint : point ∈ ball center radius) :
    ContinuousAt (closedBallFallback center radius) point := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  let δ := min ε ((radius : ℝ) - dist point center)
  have hmargin : 0 < (radius : ℝ) - dist point center :=
    sub_pos.mpr (Metric.mem_ball.mp hpoint)
  have hδ : 0 < δ := lt_min hε hmargin
  refine ⟨δ, hδ, fun nearby hnearby => ?_⟩
  have hnearbyBall : nearby ∈ ball center radius := by
    rw [Metric.mem_ball]
    calc
      dist nearby center ≤ dist nearby point + dist point center := dist_triangle _ _ _
      _ < δ + dist point center := by gcongr
      _ ≤ ((radius : ℝ) - dist point center) + dist point center := by
        gcongr
        exact min_le_right ε ((radius : ℝ) - dist point center)
      _ = radius := sub_add_cancel _ _
  have hpointClosed : point ∈ closedBall center radius :=
    Metric.mem_closedBall.mpr (le_of_lt (Metric.mem_ball.mp hpoint))
  have hnearbyClosed : nearby ∈ closedBall center radius :=
    Metric.mem_closedBall.mpr (le_of_lt (Metric.mem_ball.mp hnearbyBall))
  simpa [closedBallFallback, hpointClosed, hnearbyClosed, Subtype.dist_eq] using
    lt_of_lt_of_le hnearby (min_le_left ε ((radius : ℝ) - dist point center))

/-- A selected compact path satisfying the ODE with a continuous field is an
exact fixed point of the compact Picard operator anchored at its initial time. -/
theorem compactPicardOperator_selectedPath_fixed [CompleteSpace X]
    (hab : a ≤ b) (t₀ : Icc a b) (field : C(X, X))
    (flow : X × ℝ → X) (center : X) (radius : ℝ)
    (hflow : ContinuousOn flow (closedBall center radius ×ˢ Icc a b))
    (initial : closedBall center radius)
    (hinitial : flow (initial, t₀) = initial)
    (hode : ∀ time ∈ Icc a b,
      HasDerivWithinAt (fun s => flow (initial, s))
        (field (flow (initial, time))) (Icc a b) time) :
    compactPicardOperator hab t₀ field
        (initial, selectedPath flow center radius hflow initial) =
      selectedPath flow center radius hflow initial := by
  rw [compactPicardOperator_fixed_iff]
  intro time
  let path := selectedPath flow center radius hflow initial
  have hinterval : uIcc (t₀ : ℝ) time ⊆ Icc a b :=
    uIcc_subset_Icc t₀.2 time.2
  have hextend : ∀ s ∈ uIcc (t₀ : ℝ) time,
      extendIcc hab path s = flow (initial, s) := by
    intro s hs
    have hsIcc := hinterval hs
    simp only [extendIcc, projIcc_of_mem hab hsIcc, path, selectedPath_apply]
  have hderiv : ∀ s ∈ uIcc (t₀ : ℝ) time,
      HasDerivWithinAt (extendIcc hab path)
        (field (extendIcc hab path s)) (uIcc (t₀ : ℝ) time) s := by
    intro s hs
    have hsIcc := hinterval hs
    have hslope := (hode s hsIcc).mono hinterval
    have hextended := hslope.congr_of_mem hextend hs
    simpa only [hextend s hs] using hextended
  have hpicard := ODE.picard_eq_of_hasDerivAt
    (f := fun _ : ℝ => field) (α := extendIcc hab path)
    (u := Set.univ) (t₀ := (t₀ : ℝ)) (t := (time : ℝ))
    ((field.continuous.comp continuous_snd).continuousOn) hderiv
    (fun _ _ => Set.mem_univ _)
  rw [ODE.picard_apply] at hpicard
  have ht₀ : extendIcc hab path t₀ = initial := by
    simp only [extendIcc, projIcc_of_mem hab t₀.2, path, selectedPath_apply, hinitial]
  have htime : extendIcc hab path time = path time := by
    simp only [extendIcc, projIcc_of_mem hab time.2]
  rw [ht₀, htime] at hpicard
  exact hpicard.symm

/-- The chart-coordinate local flow, packaged as a continuous family of
compact paths satisfying an exact Picard fixed-point equation.  The globally
continuous field is a Tietze extension of the compiled chart field from the
compact flow image, and hence agrees with it at every selected state. -/
theorem exists_actualCoordinate_selected_compactPicard_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (state₀ : E × E)
    (hstate₀ : state₀ ∈ (extChartAt I p).target ×ˢ (Set.univ : Set E))
    (t₀ : ℝ) :
    ∃ (ε : ℝ) (_ : 0 < ε), ∃ r : ℝ≥0, 0 < r ∧
      ∃ flow : (E × E) × ℝ → E × E,
      ∃ field : C(E × E, E × E),
      ∃ derivativeField : C(E × E, (E × E) →L[ℝ] (E × E)),
      ∃ secondDerivativeField :
        C(E × E, (E × E) →L[ℝ] (E × E) →L[ℝ] (E × E)),
      ∃ localDomain : Set (E × E),
      ∃ selected : closedBall state₀ r → IccPath (t₀ - ε) (t₀ + ε) (E × E),
        (∀ state : closedBall state₀ r,
          flow (state, t₀) = state ∧
            ∀ time ∈ Icc (t₀ - ε) (t₀ + ε),
              HasDerivWithinAt (fun s => flow (state, s))
                (GeodesicODE.coordinateField I M p (flow (state, time)))
                (Icc (t₀ - ε) (t₀ + ε)) time) ∧
        ContinuousOn flow
          (closedBall state₀ r ×ˢ Icc (t₀ - ε) (t₀ + ε)) ∧
        (∀ state : closedBall state₀ r, ∀ time : Icc (t₀ - ε) (t₀ + ε),
          selected state time = flow (state, time)) ∧
        Continuous selected ∧
        (∀ state : closedBall state₀ r, ∀ time : Icc (t₀ - ε) (t₀ + ε),
          field (selected state time) =
            GeodesicODE.coordinateField I M p (selected state time)) ∧
        IsOpen localDomain ∧
        localDomain ⊆ (extChartAt I p).target ×ˢ (Set.univ : Set E) ∧
        (∀ state ∈ localDomain,
          field state = GeodesicODE.coordinateField I M p state) ∧
        (∀ state : closedBall state₀ r, ∀ time : Icc (t₀ - ε) (t₀ + ε),
          selected state time ∈ localDomain) ∧
        (∀ state ∈ localDomain,
          HasFDerivAt field (derivativeField state) state) ∧
        (∀ state ∈ localDomain,
          HasFDerivAt derivativeField (secondDerivativeField state) state) ∧
        (∀ state : closedBall state₀ r,
          ContDiffAt ℝ 2 (compactNemytskii field) (selected state)) ∧
        ∀ state : closedBall state₀ r,
          compactPicardOperator (by linarith) ⟨t₀, by constructor <;> linarith⟩ field
              (state, selected state) = selected state := by
  letI derivativeGroup : NormedAddCommGroup ((E × E) →L[ℝ] (E × E)) :=
    ContinuousLinearMap.toNormedAddCommGroup
  letI derivativeSpace : NormedSpace ℝ ((E × E) →L[ℝ] (E × E)) :=
    ContinuousLinearMap.toNormedSpace
  letI derivativeFinite : FiniteDimensional ℝ ((E × E) →L[ℝ] (E × E)) :=
    inferInstance
  letI secondDerivativeGroup : NormedAddCommGroup
      ((E × E) →L[ℝ] (E × E) →L[ℝ] (E × E)) :=
    ContinuousLinearMap.toNormedAddCommGroup
  letI secondDerivativeSpace : NormedSpace ℝ
      ((E × E) →L[ℝ] (E × E) →L[ℝ] (E × E)) :=
    ContinuousLinearMap.toNormedSpace
  letI secondDerivativeFinite : FiniteDimensional ℝ
      ((E × E) →L[ℝ] (E × E) →L[ℝ] (E × E)) :=
    inferInstance
  obtain ⟨ε, hε, r, hr, flow, hflow, hmem, hcontinuous⟩ :=
    Submission.GeodesicFlow.exists_actualCoordinate_localFlow_continuous
      I M p state₀ hstate₀ t₀
  have hab : t₀ - ε ≤ t₀ + ε := by linarith
  let time₀ : Icc (t₀ - ε) (t₀ + ε) :=
    ⟨t₀, by constructor <;> linarith⟩
  let flowImage : Set (E × E) :=
    flow '' (closedBall state₀ r ×ˢ Icc (t₀ - ε) (t₀ + ε))
  have hdomainCompact :
      IsCompact (closedBall state₀ r ×ˢ Icc (t₀ - ε) (t₀ + ε)) :=
    (isCompact_closedBall state₀ r).prod isCompact_Icc
  have himageCompact : IsCompact flowImage :=
    hdomainCompact.image_of_continuousOn hcontinuous
  have himageChart :
      flowImage ⊆ (extChartAt I p).target ×ˢ (Set.univ : Set E) := by
    rintro state ⟨⟨initial, time⟩, ⟨hinitial, htime⟩, rfl⟩
    exact hmem initial hinitial time htime
  let chartDomain : Set (E × E) :=
    (extChartAt I p).target ×ˢ (Set.univ : Set E)
  have hchartOpen : IsOpen chartDomain :=
    (isOpen_extChartAt_target p).prod isOpen_univ
  obtain ⟨δ, hδ, houterChart⟩ :=
    himageCompact.exists_cthickening_subset_open hchartOpen himageChart
  let outerDomain : Set (E × E) := Metric.cthickening δ flowImage
  have hcoordinateContinuous :
      ContinuousOn (GeodesicODE.coordinateField I M p) outerDomain :=
    (GeodesicODE.coordinateField_contDiffOn I M p).continuousOn.mono houterChart
  let restrictedField : C(outerDomain, E × E) :=
    ⟨fun state => GeodesicODE.coordinateField I M p state,
      hcoordinateContinuous.domRestrict⟩
  obtain ⟨field, hfield⟩ :=
    restrictedField.exists_restrict_eq Metric.isClosed_cthickening
  have hfieldOn : ∀ state ∈ outerDomain,
      field state = GeodesicODE.coordinateField I M p state := by
    intro state hstate
    have happly := DFunLike.congr_fun hfield ⟨state, hstate⟩
    set_option backward.isDefEq.respectTransparency false in
      simpa [restrictedField] using happly
  have hcoordinateDerivativeContinuous :
      ContinuousOn (fderiv ℝ (GeodesicODE.coordinateField I M p)) outerDomain :=
    ((GeodesicODE.coordinateField_contDiffOn I M p).continuousOn_fderiv_of_isOpen
      hchartOpen (by norm_num)).mono houterChart
  let restrictedDerivative : C(outerDomain, (E × E) →L[ℝ] (E × E)) :=
    ⟨fun state => fderiv ℝ (GeodesicODE.coordinateField I M p) state,
      hcoordinateDerivativeContinuous.domRestrict⟩
  obtain ⟨derivativeField, hderivativeField⟩ :=
    restrictedDerivative.exists_restrict_eq Metric.isClosed_cthickening
  have hderivativeFieldOn : ∀ state ∈ outerDomain,
      derivativeField state =
        fderiv ℝ (GeodesicODE.coordinateField I M p) state := by
    intro state hstate
    have happly := DFunLike.congr_fun hderivativeField ⟨state, hstate⟩
    set_option backward.isDefEq.respectTransparency false in
      simpa [restrictedDerivative] using happly
  have hcoordinateSecondDerivativeContinuous :
      ContinuousOn
        (fderiv ℝ (fderiv ℝ (GeodesicODE.coordinateField I M p))) outerDomain :=
    ((GeodesicODE.coordinateField_fderiv_contDiffOn I M p)
      |>.continuousOn_fderiv_of_isOpen hchartOpen (by norm_num)).mono houterChart
  let restrictedSecondDerivative :
      C(outerDomain, (E × E) →L[ℝ] (E × E) →L[ℝ] (E × E)) :=
    ⟨fun state => fderiv ℝ (fderiv ℝ (GeodesicODE.coordinateField I M p)) state,
      hcoordinateSecondDerivativeContinuous.domRestrict⟩
  obtain ⟨secondDerivativeField, hsecondDerivativeField⟩ :=
    restrictedSecondDerivative.exists_restrict_eq Metric.isClosed_cthickening
  have hsecondDerivativeFieldOn : ∀ state ∈ outerDomain,
      secondDerivativeField state =
        fderiv ℝ (fderiv ℝ (GeodesicODE.coordinateField I M p)) state := by
    intro state hstate
    have happly := DFunLike.congr_fun hsecondDerivativeField ⟨state, hstate⟩
    set_option backward.isDefEq.respectTransparency false in
      simpa [restrictedSecondDerivative] using happly
  let localDomain : Set (E × E) := Metric.thickening δ flowImage
  have hlocalOpen : IsOpen localDomain := Metric.isOpen_thickening
  have himageLocal : flowImage ⊆ localDomain :=
    Metric.self_subset_thickening hδ flowImage
  have hlocalOuter : localDomain ⊆ outerDomain :=
    Metric.thickening_subset_cthickening δ flowImage
  have hfieldDerivative : ∀ state ∈ localDomain,
      HasFDerivAt field (derivativeField state) state := by
    intro state hstate
    have hstateOuter := hlocalOuter hstate
    have hstateChart := houterChart hstateOuter
    have hactual :=
      ((Submission.GeodesicFlow.actualCoordinateField_contDiffAt I M p hstateChart)
        |>.differentiableAt one_ne_zero).hasFDerivAt
    have heventual : (field : E × E → E × E) =ᶠ[𝓝 state]
        GeodesicODE.coordinateField I M p := by
      filter_upwards [hlocalOpen.mem_nhds hstate] with nearby hnearby
      exact hfieldOn nearby (hlocalOuter hnearby)
    rw [hderivativeFieldOn state hstateOuter]
    exact hactual.congr_of_eventuallyEq heventual
  have hderivativeFieldDerivative : ∀ state ∈ localDomain,
      HasFDerivAt derivativeField (secondDerivativeField state) state := by
    intro state hstate
    have hstateOuter := hlocalOuter hstate
    have hstateChart := houterChart hstateOuter
    have hactual : HasFDerivAt
        (fderiv ℝ (GeodesicODE.coordinateField I M p))
        (fderiv ℝ (fderiv ℝ (GeodesicODE.coordinateField I M p)) state) state :=
      ((((GeodesicODE.coordinateField_fderiv_contDiffOn I M p) state hstateChart).contDiffAt
        (hchartOpen.mem_nhds hstateChart)).differentiableAt one_ne_zero).hasFDerivAt
    have heventual : (derivativeField : E × E → (E × E) →L[ℝ] (E × E)) =ᶠ[𝓝 state]
        fderiv ℝ (GeodesicODE.coordinateField I M p) := by
      filter_upwards [hlocalOpen.mem_nhds hstate] with nearby hnearby
      exact hderivativeFieldOn nearby (hlocalOuter hnearby)
    rw [hsecondDerivativeFieldOn state hstateOuter]
    exact hactual.congr_of_eventuallyEq heventual
  let selected : closedBall state₀ r → IccPath (t₀ - ε) (t₀ + ε) (E × E) :=
    selectedPath flow state₀ r hcontinuous
  have hselectedContinuous : Continuous selected :=
    continuous_selectedPath hab flow state₀ r hcontinuous
  have hselectedLocal : ∀ state : closedBall state₀ r,
      ∀ time : Icc (t₀ - ε) (t₀ + ε), selected state time ∈ localDomain := by
    intro state time
    apply himageLocal
    exact ⟨(state, time), ⟨state.2, time.2⟩, rfl⟩
  have hnemytskii : ∀ state : closedBall state₀ r,
      ContDiffAt ℝ 2 (compactNemytskii field) (selected state) := by
    intro state
    apply compactNemytskii_contDiffAt_two_of_localSecondDerivative
      field derivativeField secondDerivativeField hlocalOpen
      hfieldDerivative hderivativeFieldDerivative
    rintro point ⟨time, rfl⟩
    exact hselectedLocal state time
  refine ⟨ε, hε, r, hr, flow, field, derivativeField, secondDerivativeField,
    localDomain, selected,
    ?_, hcontinuous, ?_, hselectedContinuous, ?_, hlocalOpen, ?_, ?_, hselectedLocal,
    hfieldDerivative, hderivativeFieldDerivative, hnemytskii, ?_⟩
  · intro state
    exact hflow state state.2
  · intro state time
    rfl
  · intro state time
    apply hfieldOn
    apply hlocalOuter
    exact hselectedLocal state time
  · exact fun state hstate => houterChart (hlocalOuter hstate)
  · intro state hstate
    exact hfieldOn state (hlocalOuter hstate)
  · intro state
    apply compactPicardOperator_selectedPath_fixed hab time₀ field
      flow state₀ r hcontinuous state (hflow state state.2).1
    intro time htime
    have hstateImage : flow (state, time) ∈ flowImage :=
      ⟨(state, time), ⟨state.2, htime⟩, rfl⟩
    rw [hfieldOn _ (hlocalOuter (himageLocal hstateImage))]
    exact (hflow state state.2).2 time htime

/-- The lower-order compact Picard package, retained with its original
existential result shape. -/
theorem exists_actualCoordinate_selected_compactPicard
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (state₀ : E × E)
    (hstate₀ : state₀ ∈ (extChartAt I p).target ×ˢ (Set.univ : Set E))
    (t₀ : ℝ) :
    ∃ (ε : ℝ) (_ : 0 < ε), ∃ r : ℝ≥0, 0 < r ∧
      ∃ flow : (E × E) × ℝ → E × E,
      ∃ field : C(E × E, E × E),
      ∃ derivativeField : C(E × E, (E × E) →L[ℝ] (E × E)),
      ∃ localDomain : Set (E × E),
      ∃ selected : closedBall state₀ r → IccPath (t₀ - ε) (t₀ + ε) (E × E),
        (∀ state : closedBall state₀ r,
          flow (state, t₀) = state ∧
            ∀ time ∈ Icc (t₀ - ε) (t₀ + ε),
              HasDerivWithinAt (fun s => flow (state, s))
                (GeodesicODE.coordinateField I M p (flow (state, time)))
                (Icc (t₀ - ε) (t₀ + ε)) time) ∧
        ContinuousOn flow
          (closedBall state₀ r ×ˢ Icc (t₀ - ε) (t₀ + ε)) ∧
        (∀ state : closedBall state₀ r, ∀ time : Icc (t₀ - ε) (t₀ + ε),
          selected state time = flow (state, time)) ∧
        Continuous selected ∧
        (∀ state : closedBall state₀ r, ∀ time : Icc (t₀ - ε) (t₀ + ε),
          field (selected state time) =
            GeodesicODE.coordinateField I M p (selected state time)) ∧
        IsOpen localDomain ∧
        localDomain ⊆ (extChartAt I p).target ×ˢ (Set.univ : Set E) ∧
        (∀ state ∈ localDomain,
          field state = GeodesicODE.coordinateField I M p state) ∧
        (∀ state : closedBall state₀ r, ∀ time : Icc (t₀ - ε) (t₀ + ε),
          selected state time ∈ localDomain) ∧
        (∀ state ∈ localDomain,
          HasFDerivAt field (derivativeField state) state) ∧
        (∀ state : closedBall state₀ r,
          ContDiffAt ℝ 1 (compactNemytskii field) (selected state)) ∧
        ∀ state : closedBall state₀ r,
          compactPicardOperator (by linarith) ⟨t₀, by constructor <;> linarith⟩ field
              (state, selected state) = selected state := by
  obtain ⟨ε, hε, r, hr, flow, field, derivativeField, secondDerivativeField,
      localDomain, selected, hflow, hcontinuous, hselected, hselectedContinuous,
      hfieldSelected, hlocalOpen, hlocalChart, hfieldLocal, hselectedLocal,
      hfieldDerivative, hsecondFieldDerivative, hnemytskii, hfixed⟩ :=
    exists_actualCoordinate_selected_compactPicard_two I M p state₀ hstate₀ t₀
  exact ⟨ε, hε, r, hr, flow, field, derivativeField, localDomain, selected,
    hflow, hcontinuous, hselected, hselectedContinuous, hfieldSelected, hlocalOpen,
    hlocalChart, hfieldLocal, hselectedLocal, hfieldDerivative,
    fun state => (hnemytskii state).of_le (by norm_num), hfixed⟩

end Submission.GeodesicFlowCompact
