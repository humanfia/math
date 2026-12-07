import Submission.ProductionMorseSaddleOrbitArcRecoveryExistence

/-!
# Scale-generic transport of saddle branch orbits to the chronological window

`ProductionMorseSaddleOrbitArcRecoveryExistence` and
`ProductionMorseSaddleOrientedShortFlowAdapter` each carry a private copy of the
same construction: pick a level scale `b` strictly below the chronological
window radius, form the two regular slices `tcoord center ∓ b ^ 2`, and
transport their orbit components to the fixed chronological window slices along
the intervening regular slabs, checking that the two local saddle branch
components are carried to the chronological ones.

Both copies are specialized to a scale structure built for a different purpose
(`ChronologicalSaddleRecoveryScale`, `ChronologicalSaddleShortFlowScale`).  This
file does the construction once, for an *arbitrary* scale

`b : ℝ`, `0 < b`, `b < D.chronologicalWindowRadius t ht`,

so that a saddle band may be built at whatever scale its own compact time field
demands and its frame-class conclusion transported back to the window.

The final statements are `shortAfterToWindowOrbitEquiv_branch` and
`shortBeforeToWindowOrbitEquiv_branch`, together with
`orbitFrameClass_shortAfter` / `orbitFrameClass_shortBefore`, which say that the
transport preserves `TamedField.orbitFrameClass`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

open Set Function
open scoped unitInterval

namespace Submission

variable {n : ℕ}
variable {X₀ X₁ : FramedLevelSet n}
variable {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}
variable {SC : SignedFramedLevelCobordism S₀ S₁}

namespace ValueSeparatedSignedMorsePackage

/-! ## The two slices of an arbitrary small scale -/

/-- The lower standard-Morse level at an arbitrary scale. -/
def shortBeforeTimeAt (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) (b : ℝ) : ℝ :=
  tcoord (D.position.eventCenter t ht) - b ^ 2

/-- The upper standard-Morse level at an arbitrary scale. -/
def shortAfterTimeAt (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) (b : ℝ) : ℝ :=
  tcoord (D.position.eventCenter t ht) + b ^ 2

theorem shortScale_sq_lt_window_sq (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) {b : ℝ} (hb : 0 < b)
    (hbw : b < D.chronologicalWindowRadius t ht) :
    b ^ 2 < D.chronologicalWindowRadius t ht ^ 2 :=
  (sq_lt_sq₀ hb.le (D.chronologicalWindowRadius_pos t ht).le).2 hbw

theorem shortScale_sq_lt_saddleBoundary_sq
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) {b : ℝ} (hb : 0 < b)
    (hbw : b < D.chronologicalWindowRadius t ht) :
    b ^ 2 < D.chronologicalSaddleBoundaryRadius t ht ^ 2 :=
  (sq_lt_sq₀ hb.le (D.chronologicalSaddleBoundaryRadius_pos t ht).le).2
    (hbw.trans (D.chronologicalWindowRadius_lt_saddleBoundaryRadius t ht))

theorem shortEventTime_eq_of_mem_bracket
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    {s : ℝ} (hsEvent : s ∈ D.position.eventTimes)
    (hs : s ∈ Icc (D.position.eventBracket t ht).before
      (D.position.eventBracket t ht).after) :
    s = t := by
  have hvCritical : D.position.eventCenter s hsEvent ∈
      timeCritical D.signedOutput.cobordism.G :=
    (D.position.eventCenter_mem_coreCriticalPoints s hsEvent).1
  have hvInterval : tcoord (D.position.eventCenter s hsEvent) ∈
      Icc (D.position.eventBracket t ht).before
        (D.position.eventBracket t ht).after := by
    rw [D.position.eventCenter_time s hsEvent]
    exact hs
  have hvEq : D.position.eventCenter s hsEvent = D.position.eventCenter t ht :=
    (D.position.eventBracket t ht).isolates _ hvCritical hvInterval
  calc
    s = tcoord (D.position.eventCenter s hsEvent) :=
      (D.position.eventCenter_time s hsEvent).symm
    _ = tcoord (D.position.eventCenter t ht) := congrArg tcoord hvEq
    _ = t := D.position.eventCenter_time t ht

theorem regularSlab_shortAfter_to_window
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) {b : ℝ} (hb : 0 < b)
    (hbw : b < D.chronologicalWindowRadius t ht) :
    regularSlab D.signedOutput.cobordism.G
      (D.shortAfterTimeAt t ht b) (D.chronologicalAfterTime t ht) := by
  rw [D.position.regularSlab_iff_avoid_eventTimes]
  intro s hsEvent hs
  have hcenterShort : tcoord (D.position.eventCenter t ht) <
      D.shortAfterTimeAt t ht b := by
    rw [shortAfterTimeAt]
    exact lt_add_of_pos_right _ (sq_pos_of_pos hb)
  have hsBracket : s ∈ Icc (D.position.eventBracket t ht).before
      (D.position.eventBracket t ht).after := by
    constructor
    · exact (D.position.eventBracket t ht).before_lt.le.trans
        (hcenterShort.le.trans hs.1)
    · exact hs.2.trans (D.chronologicalAfterTime_mem_bracket t ht).2.le
  have hst : s = t := D.shortEventTime_eq_of_mem_bracket t ht hsEvent hsBracket
  have htShort : t < D.shortAfterTimeAt t ht b :=
    (D.position.eventCenter_time t ht).symm.trans_lt hcenterShort
  exact (not_le_of_gt htShort) (hst ▸ hs.1)

theorem regularSlab_window_to_shortBefore
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) {b : ℝ} (hb : 0 < b)
    (hbw : b < D.chronologicalWindowRadius t ht) :
    regularSlab D.signedOutput.cobordism.G
      (D.chronologicalBeforeTime t ht) (D.shortBeforeTimeAt t ht b) := by
  rw [D.position.regularSlab_iff_avoid_eventTimes]
  intro s hsEvent hs
  have hshortCenter : D.shortBeforeTimeAt t ht b <
      tcoord (D.position.eventCenter t ht) := by
    rw [shortBeforeTimeAt]
    exact sub_lt_self _ (sq_pos_of_pos hb)
  have hsBracket : s ∈ Icc (D.position.eventBracket t ht).before
      (D.position.eventBracket t ht).after := by
    constructor
    · exact (D.chronologicalBeforeTime_mem_bracket t ht).1.le.trans hs.1
    · exact hs.2.trans
        (hshortCenter.le.trans (D.position.eventBracket t ht).lt_after.le)
  have hst : s = t := D.shortEventTime_eq_of_mem_bracket t ht hsEvent hsBracket
  have hshortT : D.shortBeforeTimeAt t ht b < t :=
    hshortCenter.trans_eq (D.position.eventCenter_time t ht)
  exact (not_le_of_gt hshortT) (hst ▸ hs.2)

theorem shortAfterTimeAt_regular (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) {b : ℝ} (hb : 0 < b)
    (hbw : b < D.chronologicalWindowRadius t ht) :
    sliceRegular D.signedOutput.cobordism.G (D.shortAfterTimeAt t ht b) :=
  (D.regularSlab_shortAfter_to_window t ht hb hbw).sliceRegular
    ⟨le_rfl, by
      rw [shortAfterTimeAt, chronologicalAfterTime]
      simpa [add_comm] using add_le_add_left
        (D.shortScale_sq_lt_window_sq t ht hb hbw).le
        (tcoord (D.position.eventCenter t ht))⟩

theorem shortBeforeTimeAt_regular (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) {b : ℝ} (hb : 0 < b)
    (hbw : b < D.chronologicalWindowRadius t ht) :
    sliceRegular D.signedOutput.cobordism.G (D.shortBeforeTimeAt t ht b) :=
  (D.regularSlab_window_to_shortBefore t ht hb hbw).sliceRegular
    ⟨by
      rw [chronologicalBeforeTime, shortBeforeTimeAt]
      exact sub_le_sub_left (D.shortScale_sq_lt_window_sq t ht hb hbw).le _,
      le_rfl⟩

/-- The upper slice at an arbitrary small scale. -/
def shortAfterSlice (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) {b : ℝ} (hb : 0 < b)
    (hbw : b < D.chronologicalWindowRadius t ht) : FramedLevelSet n :=
  SlabTamedField.sliceFLSAt D.signedOutput.cobordism.toLevelCobordismData
    (D.shortAfterTimeAt t ht b) (D.shortAfterTimeAt_regular t ht hb hbw)

/-- The lower slice at an arbitrary small scale. -/
def shortBeforeSlice (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) {b : ℝ} (hb : 0 < b)
    (hbw : b < D.chronologicalWindowRadius t ht) : FramedLevelSet n :=
  SlabTamedField.sliceFLSAt D.signedOutput.cobordism.toLevelCobordismData
    (D.shortBeforeTimeAt t ht b) (D.shortBeforeTimeAt_regular t ht hb hbw)

/-! ## Transport of the components to the fixed window slices -/

def shortAfterToWindowSlabField (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) {b : ℝ} (hb : 0 < b)
    (hbw : b < D.chronologicalWindowRadius t ht) :
    SlabTamedField D.signedOutput.cobordism.toLevelCobordismData
      (D.shortAfterTimeAt t ht b) (D.chronologicalAfterTime t ht) :=
  (exists_slabTamedField D.signedOutput.cobordism.toLevelCobordismData
    (D.regularSlab_shortAfter_to_window t ht hb hbw)).some

def windowToShortBeforeSlabField (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) {b : ℝ} (hb : 0 < b)
    (hbw : b < D.chronologicalWindowRadius t ht) :
    SlabTamedField D.signedOutput.cobordism.toLevelCobordismData
      (D.chronologicalBeforeTime t ht) (D.shortBeforeTimeAt t ht b) :=
  (exists_slabTamedField D.signedOutput.cobordism.toLevelCobordismData
    (D.regularSlab_window_to_shortBefore t ht hb hbw)).some

theorem shortAfterTimeAt_mem_Icc (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) {b : ℝ} (hb : 0 < b)
    (hbw : b < D.chronologicalWindowRadius t ht) :
    D.shortAfterTimeAt t ht b ∈
      Icc (D.shortAfterTimeAt t ht b) (D.chronologicalAfterTime t ht) :=
  ⟨le_rfl, by
    rw [shortAfterTimeAt, chronologicalAfterTime]
    simpa [add_comm] using add_le_add_left
      (D.shortScale_sq_lt_window_sq t ht hb hbw).le
      (tcoord (D.position.eventCenter t ht))⟩

theorem chronologicalAfterTime_mem_Icc (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) {b : ℝ} (hb : 0 < b)
    (hbw : b < D.chronologicalWindowRadius t ht) :
    D.chronologicalAfterTime t ht ∈
      Icc (D.shortAfterTimeAt t ht b) (D.chronologicalAfterTime t ht) :=
  ⟨(D.shortAfterTimeAt_mem_Icc t ht hb hbw).2, le_rfl⟩

theorem chronologicalBeforeTime_mem_Icc
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) {b : ℝ} (hb : 0 < b)
    (hbw : b < D.chronologicalWindowRadius t ht) :
    D.chronologicalBeforeTime t ht ∈
      Icc (D.chronologicalBeforeTime t ht) (D.shortBeforeTimeAt t ht b) :=
  ⟨le_rfl, by
    rw [chronologicalBeforeTime, shortBeforeTimeAt]
    exact sub_le_sub_left (D.shortScale_sq_lt_window_sq t ht hb hbw).le _⟩

theorem shortBeforeTimeAt_mem_Icc (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) {b : ℝ} (hb : 0 < b)
    (hbw : b < D.chronologicalWindowRadius t ht) :
    D.shortBeforeTimeAt t ht b ∈
      Icc (D.chronologicalBeforeTime t ht) (D.shortBeforeTimeAt t ht b) :=
  ⟨(D.chronologicalBeforeTime_mem_Icc t ht hb hbw).2, le_rfl⟩

def shortAfterToWindowOrbitEquiv (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) {b : ℝ} (hb : 0 < b)
    (hbw : b < D.chronologicalWindowRadius t ht)
    (V : TamedField (D.shortAfterSlice t ht hb hbw)) :
    V.OrbitIndex ≃ (D.chronologicalAfterField t ht).OrbitIndex :=
  (D.shortAfterToWindowSlabField t ht hb hbw).sliceOrbitEquiv
    (D.regularSlab_shortAfter_to_window t ht hb hbw)
    (D.shortAfterTimeAt_mem_Icc t ht hb hbw)
    (D.chronologicalAfterTime_mem_Icc t ht hb hbw)
    V (D.chronologicalAfterField t ht)

def shortBeforeToWindowOrbitEquiv (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) {b : ℝ} (hb : 0 < b)
    (hbw : b < D.chronologicalWindowRadius t ht)
    (V : TamedField (D.shortBeforeSlice t ht hb hbw)) :
    V.OrbitIndex ≃ (D.chronologicalBeforeField t ht).OrbitIndex :=
  (D.windowToShortBeforeSlabField t ht hb hbw).sliceOrbitEquiv
    (D.regularSlab_window_to_shortBefore t ht hb hbw)
    (D.shortBeforeTimeAt_mem_Icc t ht hb hbw)
    (D.chronologicalBeforeTime_mem_Icc t ht hb hbw)
    V (D.chronologicalBeforeField t ht)

/-! ## The transport preserves orbit frame classes -/

theorem orbitFrameClass_shortAfter (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) {b : ℝ} (hb : 0 < b)
    (hbw : b < D.chronologicalWindowRadius t ht)
    (V : TamedField (D.shortAfterSlice t ht hb hbw)) (O : V.OrbitIndex) :
    V.orbitFrameClass O =
      (D.chronologicalAfterField t ht).orbitFrameClass
        (D.shortAfterToWindowOrbitEquiv t ht hb hbw V O) :=
  (D.shortAfterToWindowSlabField t ht hb hbw).orbitFrameClass_eq_sliceOrbitEquiv
    (D.regularSlab_shortAfter_to_window t ht hb hbw)
    (D.shortAfterTimeAt_mem_Icc t ht hb hbw)
    (D.chronologicalAfterTime_mem_Icc t ht hb hbw)
    V (D.chronologicalAfterField t ht) O

theorem orbitFrameClass_shortBefore (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) {b : ℝ} (hb : 0 < b)
    (hbw : b < D.chronologicalWindowRadius t ht)
    (V : TamedField (D.shortBeforeSlice t ht hb hbw)) (O : V.OrbitIndex) :
    V.orbitFrameClass O =
      (D.chronologicalBeforeField t ht).orbitFrameClass
        (D.shortBeforeToWindowOrbitEquiv t ht hb hbw V O) :=
  (D.windowToShortBeforeSlabField t ht hb hbw).orbitFrameClass_eq_sliceOrbitEquiv
    (D.regularSlab_window_to_shortBefore t ht hb hbw)
    (D.shortBeforeTimeAt_mem_Icc t ht hb hbw)
    (D.chronologicalBeforeTime_mem_Icc t ht hb hbw)
    V (D.chronologicalBeforeField t ht) O

/-! ## The transported local branches are the chronological branches -/

/-- **The upper local saddle branch at any small scale transports to the
chronological positive branch orbit.**  This is
`chronologicalSaddleRecoveryAfterToWindowOrbitEquiv_branch` with the recovery
scale replaced by an arbitrary scale below the window radius: the local
hyperbola branch varies continuously with the level radius, and flowing that
varying point to the fixed window slice produces a path inside one window
component. -/
theorem shortAfterToWindowOrbitEquiv_branch
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle)
    {b : ℝ} (hb : 0 < b) (hbw : b < D.chronologicalWindowRadius t ht)
    (V : TamedField (D.shortAfterSlice t ht hb hbw))
    (branch : SaddleBranch) :
    D.shortAfterToWindowOrbitEquiv t ht hb hbw V
        ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchOrbitIndex
          hindex branch (D.chronologicalSaddleBoundaryRadius t ht) b
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortAfterTimeAt_regular t ht hb hbw) V) =
      D.chronologicalSaddlePositiveOrbit t ht hindex branch := by
  let M := D.position.eventModel t ht
  let T := D.chronologicalEventEmbeddedShrink t ht
  let H := D.chronologicalEventFullRadiusSmooth t ht
  let afix := D.chronologicalWindowRadius t ht
  let r := D.chronologicalSaddleBoundaryRadius t ht
  let sourceTime := D.shortAfterTimeAt t ht b
  let targetTime := D.chronologicalAfterTime t ht
  let hreg := D.regularSlab_shortAfter_to_window t ht hb hbw
  let W := D.shortAfterToWindowSlabField t ht hb hbw
  let Vtarget := D.chronologicalAfterField t ht
  let Oshort := T.saddlePositiveBranchOrbitIndex hindex branch r b
    (D.chronologicalSaddleBoundaryRadius_pos t ht)
    (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
    (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
    (D.shortAfterTimeAt_regular t ht hb hbw) V
  let c : C(I, ℝ) := {
    toFun := fun q => b + (q : ℝ) * (afix - b)
    continuous_toFun :=
      continuous_const.add (continuous_subtype_val.mul continuous_const) }
  have hcApply (q : I) : c q = b + (q : ℝ) * (afix - b) := rfl
  have hbc (q : I) : b ≤ c q := by
    simp only [hcApply]
    have hq₀ : 0 ≤ (q : ℝ) := q.property.1
    have hab : 0 < afix - b := sub_pos.mpr hbw
    nlinarith
  have hca (q : I) : c q ≤ afix := by
    simp only [hcApply]
    have hq₁ : (q : ℝ) ≤ 1 := q.property.2
    have hab : 0 < afix - b := sub_pos.mpr hbw
    nlinarith
  have hcpos (q : I) : 0 < c q := hb.trans_le (hbc q)
  have hcr (q : I) : c q < r :=
    (hca q).trans_lt (D.chronologicalWindowRadius_lt_saddleBoundaryRadius t ht)
  have hcsq (q : I) : (c q) ^ 2 < r ^ 2 :=
    (sq_lt_sq₀ (hcpos q).le
      (D.chronologicalSaddleBoundaryRadius_pos t ht).le).2 (hcr q)
  let u : I → EuclideanSpace ℝ (Fin 2) := fun q =>
    saddlePositiveBoundaryEndParam branch .negative r (c q)
  have hucont : Continuous u := by
    simp only [u, hcApply]
    cases branch <;>
      simp [saddlePositiveBoundaryEndParam, saddlePositiveArc,
        saddleBoundaryParameter, pairToMorseParam, signedBranch] <;>
      fun_prop
  have huRadius (q : I) : ‖u q‖ < M.radius := by
    rw [show ‖u q‖ = r from
      norm_saddlePositiveBoundaryEndParam branch .negative
        (D.chronologicalSaddleBoundaryRadius_pos t ht) (hcsq q)]
    exact (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht).trans_le
      T.radius_le
  let z : C(I, EuclideanSpace ℝ (Fin (n + 2))) := {
    toFun := fun q => M.param (u q)
    continuous_toFun := by
      rw [continuous_iff_continuousAt]
      intro q
      exact (H.differentiableAt (u q) (huRadius q)).continuousAt.comp'
        hucont.continuousAt }
  let tau : C(I, ℝ) := {
    toFun := fun q => afix ^ 2 - (c q) ^ 2
    continuous_toFun := continuous_const.sub (c.continuous.pow 2) }
  let gamma : C(I, EuclideanSpace ℝ (Fin (n + 1))) := {
    toFun := fun q => spacePart (W.flow (z q) (tau q))
    continuous_toFun := continuous_spacePart.comp
      (W.continuous_flow_uncurry.comp
        (z.continuous.prodMk tau.continuous)) }
  have hsourceMem (q : I) :
      tcoord (D.position.eventCenter t ht) + (c q) ^ 2 ∈
        Icc sourceTime targetTime := by
    have hbSq : b ^ 2 ≤ (c q) ^ 2 :=
      (sq_le_sq₀ hb.le (hcpos q).le).2 (hbc q)
    have hcSq : (c q) ^ 2 ≤ afix ^ 2 :=
      (sq_le_sq₀ (hcpos q).le
        (D.chronologicalWindowRadius_pos t ht).le).2 (hca q)
    constructor
    · simpa [sourceTime, shortAfterTimeAt] using
        add_le_add_left hbSq (tcoord (D.position.eventCenter t ht))
    · simpa [targetTime, chronologicalAfterTime, afix] using
        add_le_add_left hcSq (tcoord (D.position.eventCenter t ht))
  have htargetMem : targetTime ∈ Icc sourceTime targetTime :=
    D.chronologicalAfterTime_mem_Icc t ht hb hbw
  have hzFiber (q : I) : D.signedOutput.cobordism.G (z q) = 0 :=
    M.param_fiber (u q) (huRadius q)
  have hzTime (q : I) : tcoord (z q) =
      tcoord (D.position.eventCenter t ht) + (c q) ^ 2 := by
    have htime := M.time_model (u q) (huRadius q)
    rw [hindex] at htime
    simpa [z, u, saddlePositiveBoundaryEndParam] using htime
  have hgammaFiber : ∀ q,
      gamma q ∈ (D.chronologicalAfterSlice t ht).fiber := by
    intro q
    have hx : spacePart (z q) ∈ SlabTamedField.sliceFiber
        D.signedOutput.cobordism.toLevelCobordismData
        (tcoord (D.position.eventCenter t ht) + (c q) ^ 2) := by
      change D.signedOutput.cobordism.G
        (cobSpaceTime (spacePart (z q))
          (tcoord (D.position.eventCenter t ht) + (c q) ^ 2)) = 0
      rw [← hzTime q, spaceTime_spacePart]
      exact hzFiber q
    have hmap := W.sliceTransport_mapsTo hreg (hsourceMem q) htargetMem hx
    have hzst : cobSpaceTime (spacePart (z q))
        (tcoord (D.position.eventCenter t ht) + (c q) ^ 2) = z q := by
      rw [← hzTime q, spaceTime_spacePart]
    rw [SlabTamedField.sliceTransport, hzst] at hmap
    change D.signedOutput.cobordism.toLevelCobordismData.G
      (cobSpaceTime (gamma q) targetTime) = 0
    simpa [SlabTamedField.sliceFiber, gamma, tau, targetTime,
      chronologicalAfterTime, afix] using hmap
  have hgamma₀ : gamma 0 =
      W.sliceTransport sourceTime targetTime
        (spacePart (T.saddlePositiveBranchBase branch r b)) := by
    have hz₀Time : tcoord (z 0) = sourceTime := by
      simpa [sourceTime, shortAfterTimeAt, hcApply] using hzTime 0
    have hz₀st : cobSpaceTime (spacePart (z 0)) sourceTime = z 0 := by
      rw [← hz₀Time, spaceTime_spacePart]
    have hz₀Base : z 0 = T.saddlePositiveBranchBase branch r b := by
      simp [z, u, hcApply,
        StandardMorseEventAt.EmbeddedShrink.saddlePositiveBranchBase,
        StandardMorseEventAt.saddlePositiveBoundaryEnd,
        StandardMorseEventAt.localPoint, M, T, r]
    rw [SlabTamedField.sliceTransport, ← hz₀Base, hz₀st]
    simp [gamma, tau, z, u, hcApply, sourceTime, targetTime,
      shortAfterTimeAt, chronologicalAfterTime,
      StandardMorseEventAt.EmbeddedShrink.saddlePositiveBranchBase,
      StandardMorseEventAt.saddlePositiveBoundaryEnd,
      StandardMorseEventAt.localPoint, M, T, afix, r]
  have hgamma₁ : gamma 1 =
      spacePart (T.saddlePositiveBranchBase branch r afix) := by
    simp [gamma, tau, z, u, hcApply,
      StandardMorseEventAt.EmbeddedShrink.saddlePositiveBranchBase,
      StandardMorseEventAt.saddlePositiveBoundaryEnd,
      StandardMorseEventAt.localPoint, M, T, afix, r] <;>
      exact congrArg spacePart (W.flow_zero _)
  have hpath := Vtarget.continuousMap_mem_orbit gamma hgammaFiber 1
  rw [hgamma₀, hgamma₁] at hpath
  have hbaseOrbit : spacePart (T.saddlePositiveBranchBase branch r b) ∈
      V.orbit (V.orbitPoint Oshort) := by
    rw [← V.orbitPoint_orbit Oshort]
    exact V.mem_orbit_self _
  have hshortMem : sourceTime ∈ Icc sourceTime targetTime :=
    D.shortAfterTimeAt_mem_Icc t ht hb hbw
  have hmapOrbit := W.sliceTransport_mapsTo_orbit hreg
    hshortMem htargetMem V Vtarget (V.orbitPoint_mem_fiber Oshort) hbaseOrbit
  have hsame := Vtarget.orbit_eq_of_mem hmapOrbit
  rw [hsame] at hpath
  apply Subtype.ext
  change Vtarget.orbit
      (W.sliceTransport sourceTime targetTime (V.orbitPoint Oshort)) =
    Vtarget.orbit (spacePart (T.saddlePositiveBranchBase branch r afix))
  exact (Vtarget.orbit_eq_of_mem hpath).symm

/-- **The lower local saddle branch at any small scale transports to the
chronological negative branch orbit.** -/
theorem shortBeforeToWindowOrbitEquiv_branch
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle)
    {b : ℝ} (hb : 0 < b) (hbw : b < D.chronologicalWindowRadius t ht)
    (V : TamedField (D.shortBeforeSlice t ht hb hbw))
    (branch : SaddleBranch) :
    D.shortBeforeToWindowOrbitEquiv t ht hb hbw V
        ((D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchOrbitIndex
          hindex branch (D.chronologicalSaddleBoundaryRadius t ht) b
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortBeforeTimeAt_regular t ht hb hbw) V) =
      D.chronologicalSaddleNegativeOrbit t ht hindex branch := by
  let M := D.position.eventModel t ht
  let T := D.chronologicalEventEmbeddedShrink t ht
  let H := D.chronologicalEventFullRadiusSmooth t ht
  let afix := D.chronologicalWindowRadius t ht
  let r := D.chronologicalSaddleBoundaryRadius t ht
  let sourceTime := D.shortBeforeTimeAt t ht b
  let targetTime := D.chronologicalBeforeTime t ht
  let hreg := D.regularSlab_window_to_shortBefore t ht hb hbw
  let W := D.windowToShortBeforeSlabField t ht hb hbw
  let Vtarget := D.chronologicalBeforeField t ht
  let Oshort := T.saddleNegativeBranchOrbitIndex hindex branch r b
    (D.chronologicalSaddleBoundaryRadius_pos t ht)
    (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
    (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
    (D.shortBeforeTimeAt_regular t ht hb hbw) V
  let c : C(I, ℝ) := {
    toFun := fun q => b + (q : ℝ) * (afix - b)
    continuous_toFun :=
      continuous_const.add (continuous_subtype_val.mul continuous_const) }
  have hcApply (q : I) : c q = b + (q : ℝ) * (afix - b) := rfl
  have hbc (q : I) : b ≤ c q := by
    simp only [hcApply]
    have hq₀ : 0 ≤ (q : ℝ) := q.property.1
    have hab : 0 < afix - b := sub_pos.mpr hbw
    nlinarith
  have hca (q : I) : c q ≤ afix := by
    simp only [hcApply]
    have hq₁ : (q : ℝ) ≤ 1 := q.property.2
    have hab : 0 < afix - b := sub_pos.mpr hbw
    nlinarith
  have hcpos (q : I) : 0 < c q := hb.trans_le (hbc q)
  have hcr (q : I) : c q < r :=
    (hca q).trans_lt (D.chronologicalWindowRadius_lt_saddleBoundaryRadius t ht)
  have hcsq (q : I) : (c q) ^ 2 < r ^ 2 :=
    (sq_lt_sq₀ (hcpos q).le
      (D.chronologicalSaddleBoundaryRadius_pos t ht).le).2 (hcr q)
  let u : I → EuclideanSpace ℝ (Fin 2) := fun q =>
    saddleNegativeBoundaryEndParam branch .negative r (c q)
  have hucont : Continuous u := by
    simp only [u, hcApply]
    cases branch <;>
      simp [saddleNegativeBoundaryEndParam, saddleNegativeArc,
        saddleBoundaryParameter, pairToMorseParam, signedBranch] <;>
      fun_prop
  have huRadius (q : I) : ‖u q‖ < M.radius := by
    rw [show ‖u q‖ = r from
      norm_saddleNegativeBoundaryEndParam branch .negative
        (D.chronologicalSaddleBoundaryRadius_pos t ht) (hcsq q)]
    exact (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht).trans_le
      T.radius_le
  let z : C(I, EuclideanSpace ℝ (Fin (n + 2))) := {
    toFun := fun q => M.param (u q)
    continuous_toFun := by
      rw [continuous_iff_continuousAt]
      intro q
      exact (H.differentiableAt (u q) (huRadius q)).continuousAt.comp'
        hucont.continuousAt }
  let tau : C(I, ℝ) := {
    toFun := fun q => (c q) ^ 2 - afix ^ 2
    continuous_toFun := (c.continuous.pow 2).sub continuous_const }
  let gamma : C(I, EuclideanSpace ℝ (Fin (n + 1))) := {
    toFun := fun q => spacePart (W.flow (z q) (tau q))
    continuous_toFun := continuous_spacePart.comp
      (W.continuous_flow_uncurry.comp
        (z.continuous.prodMk tau.continuous)) }
  have hsourceMem (q : I) :
      tcoord (D.position.eventCenter t ht) - (c q) ^ 2 ∈
        Icc targetTime sourceTime := by
    have hbSq : b ^ 2 ≤ (c q) ^ 2 :=
      (sq_le_sq₀ hb.le (hcpos q).le).2 (hbc q)
    have hcSq : (c q) ^ 2 ≤ afix ^ 2 :=
      (sq_le_sq₀ (hcpos q).le
        (D.chronologicalWindowRadius_pos t ht).le).2 (hca q)
    constructor
    · simpa [targetTime, chronologicalBeforeTime, afix] using
        sub_le_sub_left hcSq (tcoord (D.position.eventCenter t ht))
    · simpa [sourceTime, shortBeforeTimeAt] using
        sub_le_sub_left hbSq (tcoord (D.position.eventCenter t ht))
  have htargetMem : targetTime ∈ Icc targetTime sourceTime :=
    D.chronologicalBeforeTime_mem_Icc t ht hb hbw
  have hzFiber (q : I) : D.signedOutput.cobordism.G (z q) = 0 :=
    M.param_fiber (u q) (huRadius q)
  have hzTime (q : I) : tcoord (z q) =
      tcoord (D.position.eventCenter t ht) - (c q) ^ 2 := by
    have htime := M.time_model (u q) (huRadius q)
    rw [hindex] at htime
    simpa [z, u, saddleNegativeBoundaryEndParam, sub_eq_add_neg] using htime
  have hgammaFiber : ∀ q,
      gamma q ∈ (D.chronologicalBeforeSlice t ht).fiber := by
    intro q
    have hx : spacePart (z q) ∈ SlabTamedField.sliceFiber
        D.signedOutput.cobordism.toLevelCobordismData
        (tcoord (D.position.eventCenter t ht) - (c q) ^ 2) := by
      change D.signedOutput.cobordism.G
        (cobSpaceTime (spacePart (z q))
          (tcoord (D.position.eventCenter t ht) - (c q) ^ 2)) = 0
      rw [← hzTime q, spaceTime_spacePart]
      exact hzFiber q
    have hmap := W.sliceTransport_mapsTo hreg (hsourceMem q) htargetMem hx
    have hzst : cobSpaceTime (spacePart (z q))
        (tcoord (D.position.eventCenter t ht) - (c q) ^ 2) = z q := by
      rw [← hzTime q, spaceTime_spacePart]
    rw [SlabTamedField.sliceTransport, hzst] at hmap
    change D.signedOutput.cobordism.toLevelCobordismData.G
      (cobSpaceTime (gamma q) targetTime) = 0
    simpa [SlabTamedField.sliceFiber, gamma, tau, targetTime,
      chronologicalBeforeTime, afix] using hmap
  have hgamma₀ : gamma 0 =
      W.sliceTransport sourceTime targetTime
        (spacePart (T.saddleNegativeBranchBase branch r b)) := by
    have hz₀Time : tcoord (z 0) = sourceTime := by
      simpa [sourceTime, shortBeforeTimeAt, hcApply] using hzTime 0
    have hz₀st : cobSpaceTime (spacePart (z 0)) sourceTime = z 0 := by
      rw [← hz₀Time, spaceTime_spacePart]
    have hz₀Base : z 0 = T.saddleNegativeBranchBase branch r b := by
      simp [z, u, hcApply,
        StandardMorseEventAt.EmbeddedShrink.saddleNegativeBranchBase,
        StandardMorseEventAt.saddleNegativeBoundaryEnd,
        StandardMorseEventAt.localPoint, M, T, r]
    rw [SlabTamedField.sliceTransport, ← hz₀Base, hz₀st]
    simp [gamma, tau, z, u, hcApply, sourceTime, targetTime,
      shortBeforeTimeAt, chronologicalBeforeTime,
      StandardMorseEventAt.EmbeddedShrink.saddleNegativeBranchBase,
      StandardMorseEventAt.saddleNegativeBoundaryEnd,
      StandardMorseEventAt.localPoint, M, T, afix, r]
  have hgamma₁ : gamma 1 =
      spacePart (T.saddleNegativeBranchBase branch r afix) := by
    simp [gamma, tau, z, u, hcApply,
      StandardMorseEventAt.EmbeddedShrink.saddleNegativeBranchBase,
      StandardMorseEventAt.saddleNegativeBoundaryEnd,
      StandardMorseEventAt.localPoint, M, T, afix, r] <;>
      exact congrArg spacePart (W.flow_zero _)
  have hpath := Vtarget.continuousMap_mem_orbit gamma hgammaFiber 1
  rw [hgamma₀, hgamma₁] at hpath
  have hbaseOrbit : spacePart (T.saddleNegativeBranchBase branch r b) ∈
      V.orbit (V.orbitPoint Oshort) := by
    rw [← V.orbitPoint_orbit Oshort]
    exact V.mem_orbit_self _
  have hshortMem : sourceTime ∈ Icc targetTime sourceTime :=
    D.shortBeforeTimeAt_mem_Icc t ht hb hbw
  have hmapOrbit := W.sliceTransport_mapsTo_orbit hreg
    hshortMem htargetMem V Vtarget (V.orbitPoint_mem_fiber Oshort) hbaseOrbit
  have hsame := Vtarget.orbit_eq_of_mem hmapOrbit
  rw [hsame] at hpath
  apply Subtype.ext
  change Vtarget.orbit
      (W.sliceTransport sourceTime targetTime (V.orbitPoint Oshort)) =
    Vtarget.orbit (spacePart (T.saddleNegativeBranchBase branch r afix))
  exact (Vtarget.orbit_eq_of_mem hpath).symm

end ValueSeparatedSignedMorsePackage

end Submission
