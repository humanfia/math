import Submission.ProductionMorseSaddleBandAvoidExistence
import Submission.ProductionMorseSaddleOuterEndpointCover

/-!
# The saddle band at a capture-compatible scale

`ProductionMorseSaddleBandScale` instantiates the band residual at
`bandScale`, a level scale chosen only for the safe time and the flow
displacement bound of the band's own compact time field.  That is not small
enough for the *endpoint*-local chart information which the two `hit` fields of
`SaddleChartHitBand` need: those speak about the four chart-boundary ends, and
the object which covers a neighbourhood of a marked critical end is
`ValueSeparatedSignedMorsePackage.chronologicalSaddleEndpointLocalFiberCover`,
whose margins are quantified by `chronologicalSaddleRecoveryMargin`.

This file supplies the two missing pieces.

* `exists_saddleEndpointLevelCapture` — the endpoint capture of
  `exists_chronologicalSaddleRecoveryCapture` with the *target level* left
  free.  The original lands exactly on the critical slice and therefore
  concludes `morseQuadratic .saddle (u 0, u 1) = 0`; the band needs to land on
  the opposite regular slice, so the quadratic value is read off the ambient
  time of the flowed point instead.
* `exists_bandCaptureScale` / `bandCaptureScale` — a level scale which is
  simultaneously admissible for `ProductionMorseSaddleBandScaleInputs` (safe
  time, flow displacement, below the chronological window radius) *and* small
  enough that both marked boundary ends at that scale, moved by the band field
  across the whole slab, stay inside the recovery margin of every marked
  critical end.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

open Set Function Metric Filter
open scoped Topology unitInterval

namespace Submission

variable {n : ℕ}
variable {X₀ X₁ : FramedLevelSet n}
variable {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}
variable {SC : SignedFramedLevelCobordism S₀ S₁}

namespace ValueSeparatedSignedMorsePackage

/-! ## Endpoint capture at a free level -/

/-- **A safe flow from a point close to a marked critical end is captured by
the endpoint-local cover, with both quadrant signs, at whatever level it
lands on.**

This is `exists_chronologicalSaddleRecoveryCapture` with the hypothesis
`tcoord x₀ + d = tcoord center` removed: that hypothesis is used only to
evaluate the Morse quadratic at the captured parameter, so dropping it merely
replaces the value `0` by the signed level `tcoord x₀ + d - tcoord center`. -/
theorem exists_saddleEndpointLevelCapture
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle)
    (L : ChronologicalSaddleEndpointLocalFiberCover
      (D := D) (t := t) (ht := ht))
    {K : Set (EuclideanSpace ℝ (Fin (n + 2)))}
    (R : CompactTimeTamedField
      D.signedOutput.cobordism.toLevelCobordismData K)
    (p : SaddleBranch × SaddleBranch)
    {x₀ : EuclideanSpace ℝ (Fin (n + 2))} (hx₀K : x₀ ∈ K)
    (hx₀fiber : D.signedOutput.cobordism.G x₀ = 0)
    {d : ℝ} (hd : |d| ≤ R.safeTime)
    (hclose : dist x₀
        ((D.position.eventModel t ht).saddleCriticalBoundaryEnd p
          (D.chronologicalSaddleBoundaryRadius t ht)) +
        (R.base.bound : ℝ) * |d| <
      D.chronologicalSaddleRecoveryMargin t ht L p) :
    ∃ u : EuclideanSpace ℝ (Fin 2),
      ‖u‖ < (D.chronologicalEventEmbeddedShrink t ht).radius ∧
      (D.position.eventModel t ht).param u = R.base.flow x₀ d ∧
      0 < signedBranch p.1 (u 0) ∧ 0 < signedBranch p.2 (u 1) ∧
      morseQuadratic .saddle (u 0, u 1) =
        tcoord x₀ + d - tcoord (D.position.eventCenter t ht) := by
  let M := D.position.eventModel t ht
  let w := R.base.flow x₀ d
  have hw_move : dist w x₀ ≤ (R.base.bound : ℝ) * |d| := by
    calc
      dist w x₀ = dist (R.base.flow x₀ d) (R.base.flow x₀ 0) := by simp [w]
      _ ≤ (R.base.bound : ℝ) * |d - 0| := R.base.dist_flow_self_le x₀ d 0
      _ = (R.base.bound : ℝ) * |d| := by rw [sub_zero]
  have hw_crit : dist w (M.saddleCriticalBoundaryEnd p
      (D.chronologicalSaddleBoundaryRadius t ht)) <
      D.chronologicalSaddleRecoveryMargin t ht L p := by
    calc
      dist w (M.saddleCriticalBoundaryEnd p
          (D.chronologicalSaddleBoundaryRadius t ht)) ≤
          dist w x₀ + dist x₀ (M.saddleCriticalBoundaryEnd p
            (D.chronologicalSaddleBoundaryRadius t ht)) :=
        dist_triangle _ _ _
      _ < D.chronologicalSaddleRecoveryMargin t ht L p := by
        have := hw_move
        linarith
  have hwfiber : D.signedOutput.cobordism.G w = 0 :=
    R.flow_mem_fiber hx₀fiber d
  obtain ⟨u, hu, hup⟩ := L.cover p w
    (hw_crit.trans_le (D.chronologicalSaddleRecoveryMargin_le_cover t ht L p))
    hwfiber
  have hcritParam : M.param (saddleCriticalBoundaryEndParam p
      (D.chronologicalSaddleBoundaryRadius t ht)) =
      M.saddleCriticalBoundaryEnd p
        (D.chronologicalSaddleBoundaryRadius t ht) := rfl
  have hdistu : dist (M.param u)
      (M.param (saddleCriticalBoundaryEndParam p
        (D.chronologicalSaddleBoundaryRadius t ht))) <
      D.chronologicalSaddlePositiveBranchRadius t ht p := by
    rw [hup, hcritParam]
    exact hw_crit.trans_le
      (D.chronologicalSaddleRecoveryMargin_le_positiveBranch t ht L p)
  have hdistu' : dist (M.param u)
      (M.param (saddleCriticalBoundaryEndParam p
        (D.chronologicalSaddleBoundaryRadius t ht))) <
      D.chronologicalSaddleNegativeBranchRadius t ht p := by
    rw [hup, hcritParam]
    exact hw_crit.trans_le
      (D.chronologicalSaddleRecoveryMargin_le_negativeBranch t ht L p)
  have hsign1 : 0 < signedBranch p.1 (u 0) :=
    D.chronologicalSaddlePositiveBranchRadius_spec t ht p u hu hdistu
  have hsign2 : 0 < signedBranch p.2 (u 1) :=
    D.chronologicalSaddleNegativeBranchRadius_spec t ht p u hu hdistu'
  have huM : ‖u‖ < M.radius :=
    hu.trans_le (D.chronologicalSaddleEndpointParamRadius_le_eventRadius t ht)
  have htw : tcoord w = tcoord x₀ + d := R.tcoord_flow hx₀K hd
  have hq := M.time_model u huM
  rw [hindex] at hq
  rw [hup, htw] at hq
  have hquad : morseQuadratic .saddle (u 0, u 1) =
      tcoord x₀ + d - tcoord (D.position.eventCenter t ht) := by linarith
  exact ⟨u,
    hu.trans (D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht),
    hup, hsign1, hsign2, hquad⟩

/-! ## The capture-compatible band scale -/

/-- **There is a band scale which is admissible for the band residual and small
enough for the endpoint captures on both regular sides.**

The four conditions of `ProductionMorseSaddleBandScaleInputs` at the band's own
compact time field are open at scale `0`, and so are the eight closeness
conditions, because the marked boundary ends converge to the marked critical
ends as the level scale tends to `0`
(`continuousAt_saddlePositiveBoundaryEnd_scale`). -/
theorem exists_bandCaptureScale (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) :
    ∃ s : ℝ, 0 < s ∧ s < D.chronologicalWindowRadius t ht ∧
      s ^ 2 ≤ (D.bandTimeField t ht).safeTime ∧
      ((D.bandTimeField t ht).base.bound : ℝ) * s ^ 2 <
        D.bandCoverRadius t ht / 2 ∧
      (∀ p : SaddleBranch × SaddleBranch,
        dist ((D.position.eventModel t ht).saddlePositiveBoundaryEnd p.1 p.2
            (D.chronologicalSaddleBoundaryRadius t ht) s)
          ((D.position.eventModel t ht).saddleCriticalBoundaryEnd p
            (D.chronologicalSaddleBoundaryRadius t ht)) +
          2 * ((D.bandTimeField t ht).base.bound : ℝ) * s ^ 2 <
        D.chronologicalSaddleRecoveryMargin t ht
          (D.chronologicalSaddleEndpointLocalFiberCover t ht) p) ∧
      (∀ p : SaddleBranch × SaddleBranch,
        dist ((D.position.eventModel t ht).saddleNegativeBoundaryEnd p.2 p.1
            (D.chronologicalSaddleBoundaryRadius t ht) s)
          ((D.position.eventModel t ht).saddleCriticalBoundaryEnd p
            (D.chronologicalSaddleBoundaryRadius t ht)) +
          2 * ((D.bandTimeField t ht).base.bound : ℝ) * s ^ 2 <
        D.chronologicalSaddleRecoveryMargin t ht
          (D.chronologicalSaddleEndpointLocalFiberCover t ht) p) ∧
      (∀ p : SaddleBranch × SaddleBranch,
        (dist ((D.position.eventModel t ht).saddlePositiveBoundaryEnd p.1 p.2
              (D.chronologicalSaddleEndpointParamRadius t ht) s)
            ((D.position.eventModel t ht).saddleCriticalBoundaryEnd p
              (D.chronologicalSaddleEndpointParamRadius t ht)) +
            2 * ((D.bandTimeField t ht).base.bound : ℝ) * s ^ 2 <
          D.chronologicalSaddleOuterCriticalMargin t ht p) ∧
        (dist ((D.position.eventModel t ht).saddleNegativeBoundaryEnd p.2 p.1
              (D.chronologicalSaddleEndpointParamRadius t ht) s)
            ((D.position.eventModel t ht).saddleCriticalBoundaryEnd p
              (D.chronologicalSaddleEndpointParamRadius t ht)) +
            2 * ((D.bandTimeField t ht).base.bound : ℝ) * s ^ 2 <
          D.chronologicalSaddleOuterCriticalMargin t ht p)) := by
  classical
  let M := D.position.eventModel t ht
  let L := D.chronologicalSaddleEndpointLocalFiberCover t ht
  let Rb := D.bandTimeField t ht
  let B : ℝ := (Rb.base.bound : ℝ)
  have hB0 : (0 : ℝ) ≤ B := Rb.base.bound.coe_nonneg
  have hcov : 0 < D.bandCoverRadius t ht := D.bandCoverRadius_pos t ht
  let posGap : ℝ → ℝ := fun x => saddleFourEndMin (fun p =>
    D.chronologicalSaddleRecoveryMargin t ht L p -
      (dist (M.saddlePositiveBoundaryEnd p.1 p.2
          (D.chronologicalSaddleBoundaryRadius t ht) x)
        (M.saddleCriticalBoundaryEnd p
          (D.chronologicalSaddleBoundaryRadius t ht)) + 2 * B * x ^ 2))
  let negGap : ℝ → ℝ := fun x => saddleFourEndMin (fun p =>
    D.chronologicalSaddleRecoveryMargin t ht L p -
      (dist (M.saddleNegativeBoundaryEnd p.2 p.1
          (D.chronologicalSaddleBoundaryRadius t ht) x)
        (M.saddleCriticalBoundaryEnd p
          (D.chronologicalSaddleBoundaryRadius t ht)) + 2 * B * x ^ 2))
  let outerPosGap : ℝ → ℝ := fun x => saddleFourEndMin (fun p =>
    D.chronologicalSaddleOuterCriticalMargin t ht p -
      (dist (M.saddlePositiveBoundaryEnd p.1 p.2
          (D.chronologicalSaddleEndpointParamRadius t ht) x)
        (M.saddleCriticalBoundaryEnd p
          (D.chronologicalSaddleEndpointParamRadius t ht)) + 2 * B * x ^ 2))
  let outerNegGap : ℝ → ℝ := fun x => saddleFourEndMin (fun p =>
    D.chronologicalSaddleOuterCriticalMargin t ht p -
      (dist (M.saddleNegativeBoundaryEnd p.2 p.1
          (D.chronologicalSaddleEndpointParamRadius t ht) x)
        (M.saddleCriticalBoundaryEnd p
          (D.chronologicalSaddleEndpointParamRadius t ht)) + 2 * B * x ^ 2))
  have hcomp : ∀ p : SaddleBranch × SaddleBranch,
      ContinuousAt (fun x : ℝ =>
        D.chronologicalSaddleRecoveryMargin t ht L p -
          (dist (M.saddlePositiveBoundaryEnd p.1 p.2
              (D.chronologicalSaddleBoundaryRadius t ht) x)
            (M.saddleCriticalBoundaryEnd p
              (D.chronologicalSaddleBoundaryRadius t ht)) + 2 * B * x ^ 2)) 0 :=
    fun p => continuousAt_const.sub
      (((D.continuousAt_saddlePositiveBoundaryEnd_scale t ht p).dist
          continuousAt_const).add
        (continuousAt_const.mul (continuousAt_id.pow 2)))
  have hcompN : ∀ p : SaddleBranch × SaddleBranch,
      ContinuousAt (fun x : ℝ =>
        D.chronologicalSaddleRecoveryMargin t ht L p -
          (dist (M.saddleNegativeBoundaryEnd p.2 p.1
              (D.chronologicalSaddleBoundaryRadius t ht) x)
            (M.saddleCriticalBoundaryEnd p
              (D.chronologicalSaddleBoundaryRadius t ht)) + 2 * B * x ^ 2)) 0 :=
    fun p => continuousAt_const.sub
      (((D.continuousAt_saddleNegativeBoundaryEnd_scale t ht p).dist
          continuousAt_const).add
        (continuousAt_const.mul (continuousAt_id.pow 2)))
  have hcompOP : ∀ p : SaddleBranch × SaddleBranch,
      ContinuousAt (fun x : ℝ =>
        D.chronologicalSaddleOuterCriticalMargin t ht p -
          (dist (M.saddlePositiveBoundaryEnd p.1 p.2
              (D.chronologicalSaddleEndpointParamRadius t ht) x)
            (M.saddleCriticalBoundaryEnd p
              (D.chronologicalSaddleEndpointParamRadius t ht)) +
              2 * B * x ^ 2)) 0 :=
    fun p => continuousAt_const.sub
      (((D.continuousAt_outerSaddlePositiveBoundaryEnd_scale t ht p).dist
          continuousAt_const).add
        (continuousAt_const.mul (continuousAt_id.pow 2)))
  have hcompON : ∀ p : SaddleBranch × SaddleBranch,
      ContinuousAt (fun x : ℝ =>
        D.chronologicalSaddleOuterCriticalMargin t ht p -
          (dist (M.saddleNegativeBoundaryEnd p.2 p.1
              (D.chronologicalSaddleEndpointParamRadius t ht) x)
            (M.saddleCriticalBoundaryEnd p
              (D.chronologicalSaddleEndpointParamRadius t ht)) +
              2 * B * x ^ 2)) 0 :=
    fun p => continuousAt_const.sub
      (((D.continuousAt_outerSaddleNegativeBoundaryEnd_scale t ht p).dist
          continuousAt_const).add
        (continuousAt_const.mul (continuousAt_id.pow 2)))
  have hposCont : ContinuousAt posGap 0 := by
    simp only [posGap, saddleFourEndMin]
    exact (hcomp _).min ((hcomp _).min ((hcomp _).min (hcomp _)))
  have hnegCont : ContinuousAt negGap 0 := by
    simp only [negGap, saddleFourEndMin]
    exact (hcompN _).min ((hcompN _).min ((hcompN _).min (hcompN _)))
  have hOPCont : ContinuousAt outerPosGap 0 := by
    simp only [outerPosGap, saddleFourEndMin]
    exact (hcompOP _).min ((hcompOP _).min ((hcompOP _).min (hcompOP _)))
  have hONCont : ContinuousAt outerNegGap 0 := by
    simp only [outerNegGap, saddleFourEndMin]
    exact (hcompON _).min ((hcompON _).min ((hcompON _).min (hcompON _)))
  have hOPVal : 0 < outerPosGap 0 := by
    show 0 < saddleFourEndMin (fun p =>
      D.chronologicalSaddleOuterCriticalMargin t ht p -
        (dist (M.saddlePositiveBoundaryEnd p.1 p.2
            (D.chronologicalSaddleEndpointParamRadius t ht) (0 : ℝ))
          (M.saddleCriticalBoundaryEnd p
            (D.chronologicalSaddleEndpointParamRadius t ht)) +
            2 * B * (0 : ℝ) ^ 2))
    apply saddleFourEndMin_pos
    intro p
    have h0 : M.saddlePositiveBoundaryEnd p.1 p.2
        (D.chronologicalSaddleEndpointParamRadius t ht) (0 : ℝ) =
        M.saddleCriticalBoundaryEnd p
          (D.chronologicalSaddleEndpointParamRadius t ht) :=
      D.outerSaddlePositiveBoundaryEnd_zero_eq_criticalBoundaryEnd t ht p
    rw [h0, dist_self]
    simpa using D.chronologicalSaddleOuterCriticalMargin_pos t ht p
  have hONVal : 0 < outerNegGap 0 := by
    show 0 < saddleFourEndMin (fun p =>
      D.chronologicalSaddleOuterCriticalMargin t ht p -
        (dist (M.saddleNegativeBoundaryEnd p.2 p.1
            (D.chronologicalSaddleEndpointParamRadius t ht) (0 : ℝ))
          (M.saddleCriticalBoundaryEnd p
            (D.chronologicalSaddleEndpointParamRadius t ht)) +
            2 * B * (0 : ℝ) ^ 2))
    apply saddleFourEndMin_pos
    intro p
    have h0 : M.saddleNegativeBoundaryEnd p.2 p.1
        (D.chronologicalSaddleEndpointParamRadius t ht) (0 : ℝ) =
        M.saddleCriticalBoundaryEnd p
          (D.chronologicalSaddleEndpointParamRadius t ht) :=
      D.outerSaddleNegativeBoundaryEnd_zero_eq_criticalBoundaryEnd t ht p
    rw [h0, dist_self]
    simpa using D.chronologicalSaddleOuterCriticalMargin_pos t ht p
  have hposVal : 0 < posGap 0 := by
    show 0 < saddleFourEndMin (fun p =>
      D.chronologicalSaddleRecoveryMargin t ht L p -
        (dist (M.saddlePositiveBoundaryEnd p.1 p.2
            (D.chronologicalSaddleBoundaryRadius t ht) (0 : ℝ))
          (M.saddleCriticalBoundaryEnd p
            (D.chronologicalSaddleBoundaryRadius t ht)) + 2 * B * (0 : ℝ) ^ 2))
    apply saddleFourEndMin_pos
    intro p
    have h0 : M.saddlePositiveBoundaryEnd p.1 p.2
        (D.chronologicalSaddleBoundaryRadius t ht) (0 : ℝ) =
        M.saddleCriticalBoundaryEnd p
          (D.chronologicalSaddleBoundaryRadius t ht) := rfl
    rw [h0, dist_self]
    simpa using D.chronologicalSaddleRecoveryMargin_pos t ht L p
  have hnegVal : 0 < negGap 0 := by
    show 0 < saddleFourEndMin (fun p =>
      D.chronologicalSaddleRecoveryMargin t ht L p -
        (dist (M.saddleNegativeBoundaryEnd p.2 p.1
            (D.chronologicalSaddleBoundaryRadius t ht) (0 : ℝ))
          (M.saddleCriticalBoundaryEnd p
            (D.chronologicalSaddleBoundaryRadius t ht)) + 2 * B * (0 : ℝ) ^ 2))
    apply saddleFourEndMin_pos
    intro p
    have h0 : M.saddleNegativeBoundaryEnd p.2 p.1
        (D.chronologicalSaddleBoundaryRadius t ht) (0 : ℝ) =
        M.saddleCriticalBoundaryEnd p
          (D.chronologicalSaddleBoundaryRadius t ht) :=
      D.saddleNegativeBoundaryEnd_zero_eq_criticalBoundaryEnd t ht p
    rw [h0, dist_self]
    simpa using D.chronologicalSaddleRecoveryMargin_pos t ht L p
  have hposMem : posGap ⁻¹' Set.Ioi (0 : ℝ) ∈ nhds (0 : ℝ) :=
    hposCont.preimage_mem_nhds (Ioi_mem_nhds hposVal)
  have hnegMem : negGap ⁻¹' Set.Ioi (0 : ℝ) ∈ nhds (0 : ℝ) :=
    hnegCont.preimage_mem_nhds (Ioi_mem_nhds hnegVal)
  have hOPMem : outerPosGap ⁻¹' Set.Ioi (0 : ℝ) ∈ nhds (0 : ℝ) :=
    hOPCont.preimage_mem_nhds (Ioi_mem_nhds hOPVal)
  have hONMem : outerNegGap ⁻¹' Set.Ioi (0 : ℝ) ∈ nhds (0 : ℝ) :=
    hONCont.preimage_mem_nhds (Ioi_mem_nhds hONVal)
  have hsafeN : {x : ℝ | x ^ 2 < Rb.safeTime} ∈ nhds (0 : ℝ) := by
    have hlim : Tendsto (fun x : ℝ => x ^ 2) (nhds 0) (nhds 0) := by
      have hcont : ContinuousAt (fun x : ℝ => x ^ 2) 0 := continuousAt_id.pow 2
      simpa using hcont.tendsto
    exact hlim (Iio_mem_nhds Rb.safeTime_pos)
  have hflowN : {x : ℝ | B * x ^ 2 < D.bandCoverRadius t ht / 2} ∈
      nhds (0 : ℝ) := by
    have hcont : ContinuousAt (fun x : ℝ => B * x ^ 2) 0 :=
      continuousAt_const.mul (continuousAt_id.pow 2)
    have hlim : Tendsto (fun x : ℝ => B * x ^ 2) (nhds 0) (nhds 0) := by
      simpa using hcont.tendsto
    have hpos : (0 : ℝ) < D.bandCoverRadius t ht / 2 := by linarith
    exact hlim (Iio_mem_nhds hpos)
  have hgood : {x : ℝ | x ^ 2 < Rb.safeTime} ∩
      ({x : ℝ | B * x ^ 2 < D.bandCoverRadius t ht / 2} ∩
        (posGap ⁻¹' Set.Ioi (0 : ℝ) ∩
          (negGap ⁻¹' Set.Ioi (0 : ℝ) ∩
            (outerPosGap ⁻¹' Set.Ioi (0 : ℝ) ∩
              outerNegGap ⁻¹' Set.Ioi (0 : ℝ))))) ∈
        nhds (0 : ℝ) :=
    Filter.inter_mem hsafeN
      (Filter.inter_mem hflowN
        (Filter.inter_mem hposMem
          (Filter.inter_mem hnegMem (Filter.inter_mem hOPMem hONMem))))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hgood
  let c := min (D.chronologicalWindowRadius t ht) δ
  let b := c / 2
  have hc : 0 < c := lt_min (D.chronologicalWindowRadius_pos t ht) hδ
  have hb : 0 < b := div_pos hc (by norm_num)
  have hbc : b < c := by
    dsimp [b]
    linarith
  have hba : b < D.chronologicalWindowRadius t ht :=
    hbc.trans_le (min_le_left _ _)
  have hbδ : dist b (0 : ℝ) < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hb]
    exact hbc.trans_le (min_le_right _ _)
  have hbGood := hball hbδ
  refine ⟨b, hb, hba, hbGood.1.le, hbGood.2.1, ?_, ?_, ?_⟩
  · intro p
    have hgap' : (0 : ℝ) < posGap b := hbGood.2.2.1
    have hle := saddleFourEndMin_le (fun p =>
      D.chronologicalSaddleRecoveryMargin t ht L p -
        (dist (M.saddlePositiveBoundaryEnd p.1 p.2
            (D.chronologicalSaddleBoundaryRadius t ht) b)
          (M.saddleCriticalBoundaryEnd p
            (D.chronologicalSaddleBoundaryRadius t ht)) + 2 * B * b ^ 2)) p
    have hfin : (0 : ℝ) <
        D.chronologicalSaddleRecoveryMargin t ht L p -
          (dist (M.saddlePositiveBoundaryEnd p.1 p.2
              (D.chronologicalSaddleBoundaryRadius t ht) b)
            (M.saddleCriticalBoundaryEnd p
              (D.chronologicalSaddleBoundaryRadius t ht)) + 2 * B * b ^ 2) :=
      lt_of_lt_of_le hgap' hle
    linarith
  · intro p
    have hgap' : (0 : ℝ) < negGap b := hbGood.2.2.2.1
    have hle := saddleFourEndMin_le (fun p =>
      D.chronologicalSaddleRecoveryMargin t ht L p -
        (dist (M.saddleNegativeBoundaryEnd p.2 p.1
            (D.chronologicalSaddleBoundaryRadius t ht) b)
          (M.saddleCriticalBoundaryEnd p
            (D.chronologicalSaddleBoundaryRadius t ht)) + 2 * B * b ^ 2)) p
    have hfin : (0 : ℝ) <
        D.chronologicalSaddleRecoveryMargin t ht L p -
          (dist (M.saddleNegativeBoundaryEnd p.2 p.1
              (D.chronologicalSaddleBoundaryRadius t ht) b)
            (M.saddleCriticalBoundaryEnd p
              (D.chronologicalSaddleBoundaryRadius t ht)) + 2 * B * b ^ 2) :=
      lt_of_lt_of_le hgap' hle
    linarith
  · intro p
    constructor
    · have hgap' : (0 : ℝ) < outerPosGap b := hbGood.2.2.2.2.1
      have hle := saddleFourEndMin_le (fun p =>
        D.chronologicalSaddleOuterCriticalMargin t ht p -
          (dist (M.saddlePositiveBoundaryEnd p.1 p.2
              (D.chronologicalSaddleEndpointParamRadius t ht) b)
            (M.saddleCriticalBoundaryEnd p
              (D.chronologicalSaddleEndpointParamRadius t ht)) +
              2 * B * b ^ 2)) p
      have hfin : (0 : ℝ) <
          D.chronologicalSaddleOuterCriticalMargin t ht p -
            (dist (M.saddlePositiveBoundaryEnd p.1 p.2
                (D.chronologicalSaddleEndpointParamRadius t ht) b)
              (M.saddleCriticalBoundaryEnd p
                (D.chronologicalSaddleEndpointParamRadius t ht)) +
                2 * B * b ^ 2) :=
        lt_of_lt_of_le hgap' hle
      linarith
    · have hgap' : (0 : ℝ) < outerNegGap b := hbGood.2.2.2.2.2
      have hle := saddleFourEndMin_le (fun p =>
        D.chronologicalSaddleOuterCriticalMargin t ht p -
          (dist (M.saddleNegativeBoundaryEnd p.2 p.1
              (D.chronologicalSaddleEndpointParamRadius t ht) b)
            (M.saddleCriticalBoundaryEnd p
              (D.chronologicalSaddleEndpointParamRadius t ht)) +
              2 * B * b ^ 2)) p
      have hfin : (0 : ℝ) <
          D.chronologicalSaddleOuterCriticalMargin t ht p -
            (dist (M.saddleNegativeBoundaryEnd p.2 p.1
                (D.chronologicalSaddleEndpointParamRadius t ht) b)
              (M.saddleCriticalBoundaryEnd p
                (D.chronologicalSaddleEndpointParamRadius t ht)) +
                2 * B * b ^ 2) :=
        lt_of_lt_of_le hgap' hle
      linarith

/-- The canonical capture-compatible band scale. -/
def bandCaptureScale (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) : ℝ :=
  (D.exists_bandCaptureScale t ht).choose

theorem bandCaptureScale_pos (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) :
    0 < D.bandCaptureScale t ht :=
  (D.exists_bandCaptureScale t ht).choose_spec.1

theorem bandCaptureScale_lt_window (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) :
    D.bandCaptureScale t ht < D.chronologicalWindowRadius t ht :=
  (D.exists_bandCaptureScale t ht).choose_spec.2.1

theorem bandCaptureScale_sq_le_safeTime
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) :
    D.bandCaptureScale t ht ^ 2 ≤ (D.bandTimeField t ht).safeTime :=
  (D.exists_bandCaptureScale t ht).choose_spec.2.2.1

theorem bandCaptureScale_flowDistance_lt
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) :
    ((D.bandTimeField t ht).base.bound : ℝ) * D.bandCaptureScale t ht ^ 2 <
      D.bandCoverRadius t ht / 2 :=
  (D.exists_bandCaptureScale t ht).choose_spec.2.2.2.1

theorem bandCaptureScale_positive_close
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (p : SaddleBranch × SaddleBranch) :
    dist ((D.position.eventModel t ht).saddlePositiveBoundaryEnd p.1 p.2
        (D.chronologicalSaddleBoundaryRadius t ht) (D.bandCaptureScale t ht))
      ((D.position.eventModel t ht).saddleCriticalBoundaryEnd p
        (D.chronologicalSaddleBoundaryRadius t ht)) +
      2 * ((D.bandTimeField t ht).base.bound : ℝ) *
        D.bandCaptureScale t ht ^ 2 <
    D.chronologicalSaddleRecoveryMargin t ht
      (D.chronologicalSaddleEndpointLocalFiberCover t ht) p :=
  (D.exists_bandCaptureScale t ht).choose_spec.2.2.2.2.1 p

theorem bandCaptureScale_negative_close
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (p : SaddleBranch × SaddleBranch) :
    dist ((D.position.eventModel t ht).saddleNegativeBoundaryEnd p.2 p.1
        (D.chronologicalSaddleBoundaryRadius t ht) (D.bandCaptureScale t ht))
      ((D.position.eventModel t ht).saddleCriticalBoundaryEnd p
        (D.chronologicalSaddleBoundaryRadius t ht)) +
      2 * ((D.bandTimeField t ht).base.bound : ℝ) *
        D.bandCaptureScale t ht ^ 2 <
    D.chronologicalSaddleRecoveryMargin t ht
      (D.chronologicalSaddleEndpointLocalFiberCover t ht) p :=
  (D.exists_bandCaptureScale t ht).choose_spec.2.2.2.2.2.1 p

theorem bandCaptureScale_outerPositive_close
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (p : SaddleBranch × SaddleBranch) :
    dist ((D.position.eventModel t ht).saddlePositiveBoundaryEnd p.1 p.2
        (D.chronologicalSaddleEndpointParamRadius t ht)
        (D.bandCaptureScale t ht))
      ((D.position.eventModel t ht).saddleCriticalBoundaryEnd p
        (D.chronologicalSaddleEndpointParamRadius t ht)) +
      2 * ((D.bandTimeField t ht).base.bound : ℝ) *
        D.bandCaptureScale t ht ^ 2 <
    D.chronologicalSaddleOuterCriticalMargin t ht p :=
  ((D.exists_bandCaptureScale t ht).choose_spec.2.2.2.2.2.2 p).1

theorem bandCaptureScale_outerNegative_close
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (p : SaddleBranch × SaddleBranch) :
    dist ((D.position.eventModel t ht).saddleNegativeBoundaryEnd p.2 p.1
        (D.chronologicalSaddleEndpointParamRadius t ht)
        (D.bandCaptureScale t ht))
      ((D.position.eventModel t ht).saddleCriticalBoundaryEnd p
        (D.chronologicalSaddleEndpointParamRadius t ht)) +
      2 * ((D.bandTimeField t ht).base.bound : ℝ) *
        D.bandCaptureScale t ht ^ 2 <
    D.chronologicalSaddleOuterCriticalMargin t ht p :=
  ((D.exists_bandCaptureScale t ht).choose_spec.2.2.2.2.2.2 p).2

end ValueSeparatedSignedMorsePackage

end Submission
