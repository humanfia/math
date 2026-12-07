import Submission.ProductionMorseSaddleBandCaptureScale

/-!
# Discharging the two `hit` fields of the saddle band

`SaddleChartHitBand` asks, for each of the two marked exterior subarcs of the
after orbit, that *some* point of its slab transport lie on a prescribed
component of the before slice.  This file proves both, at the capture scale of
`ProductionMorseSaddleBandCaptureScale`.

The argument has three independent pieces.

* **Transport of a whole family** (`orbitIndex_eq_of_slabFlowFamily`).  The
  slab transport of a connected family of far points of the after slice is a
  connected family of points of the before-slice fiber, hence lies on a single
  component.  Applied to a whole cyclic cut this says: the two flowed marked
  endpoints of one exterior cut carry the *same* before component.
* **Capture at a marked end**
  (`flowedPositiveBoundaryEnd_mem_negativeBranchOrbit`).  A marked
  chart-boundary end at the capture scale is within the recovery margin of the
  critical end with the same label, even after being moved twice by the band
  field; so `exists_saddleEndpointLevelCapture` returns a chart parameter for
  its slab transport, whose quadrant signs identify the before component as the
  branch component labelled by the transverse coordinate of the end.
* **Label combinatorics** (`saddleFourLabel_snd_not_constant`).  The two
  exterior cyclic cuts of the four-mark common-orbit marking have, between
  them, all four end labels as endpoints.  Since only two of the four labels
  carry a given transverse sign, the two exterior cuts cannot both land on the
  same before component — which, with the merge hypothesis `O₁ ≠ O₂`, forces
  them onto the two distinct ones.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

open Set Function Metric Filter
open scoped Topology unitInterval

namespace Submission

/-! ## Transporting a whole family across the slab -/

section SlabFlowFamily

variable {n : ℕ} {C : FramedLevelCobordism n}
variable {center : EuclideanSpace ℝ (Fin (n + 2))}
variable {eps dbefore dafter tbefore tafter : ℝ}
variable {R : CompactTimeTamedField C.toLevelCobordismData
  (criticalSliceExteriorCore C.toLevelCobordismData center
    (tcoord center) (eps / 2))}

/-- **The backward flow of a far point of the after slice lands in the compact
core.** -/
theorem slabFlowBack_mem_core
    (hunit : ∀ x : EuclideanSpace ℝ (Fin (n + 2)), C.G x = 0 →
      tcoord x = tafter → eps / 2 ≤ dist x center →
      ∀ d : ℝ, |d| ≤ R.safeTime → tcoord (R.base.flow x d) = tcoord x + d)
    (htafter : tafter = tcoord center + dafter)
    (hdafter : |dafter| ≤ R.safeTime)
    {x : EuclideanSpace ℝ (Fin (n + 2))} (hfib : C.G x = 0)
    (htime : tcoord x = tafter)
    (hfar : eps / 2 + (R.base.bound : ℝ) * |dafter| ≤ dist x center) :
    R.base.flow x (-dafter) ∈
      criticalSliceExteriorCore C.toLevelCobordismData center
        (tcoord center) (eps / 2) := by
  have hbnn : (0 : ℝ) ≤ (R.base.bound : ℝ) * |dafter| :=
    mul_nonneg R.base.bound.coe_nonneg (abs_nonneg _)
  have hhalf : eps / 2 ≤ dist x center := by linarith
  have hneg : |(-dafter : ℝ)| ≤ R.safeTime := by rwa [abs_neg]
  have hunit' : tcoord (R.base.flow x (-dafter)) = tcoord x + -dafter :=
    hunit x hfib htime hhalf (-dafter) hneg
  exact flow_mem_criticalSliceExteriorCore_of_far R hfib
    (by rw [htime, htafter]) hunit' hfar

/-- **The slab transport of a far point of the after slice lands on the before
slice.** -/
theorem tcoord_slabFlow_across
    (hunit : ∀ x : EuclideanSpace ℝ (Fin (n + 2)), C.G x = 0 →
      tcoord x = tafter → eps / 2 ≤ dist x center →
      ∀ d : ℝ, |d| ≤ R.safeTime → tcoord (R.base.flow x d) = tcoord x + d)
    (htbefore : tbefore = tcoord center + dbefore)
    (htafter : tafter = tcoord center + dafter)
    (hdbefore : |dbefore| ≤ R.safeTime) (hdafter : |dafter| ≤ R.safeTime)
    {x : EuclideanSpace ℝ (Fin (n + 2))} (hfib : C.G x = 0)
    (htime : tcoord x = tafter)
    (hfar : eps / 2 + (R.base.bound : ℝ) * |dafter| ≤ dist x center) :
    tcoord (R.base.flow x (dbefore - dafter)) = tbefore :=
  tcoord_flow_sub_of_core
    (slabFlowBack_mem_core hunit htafter hdafter hfib htime hfar)
    hdbefore htbefore

variable {hbefore : sliceRegular C.G tbefore}
variable {Vbefore : TamedField
  (SlabTamedField.sliceFLSAt C.toLevelCobordismData tbefore hbefore)}

/-- **A connected family of far after-slice points is transported onto a single
before component.** -/
theorem orbitIndex_eq_of_slabFlowFamily
    (ξ : C(I, EuclideanSpace ℝ (Fin (n + 2))))
    (hfib : ∀ w : I, C.G (ξ w) = 0)
    (htime : ∀ w : I, tcoord (ξ w) = tafter)
    (hfar : ∀ w : I,
      eps / 2 + (R.base.bound : ℝ) * |dafter| ≤ dist (ξ w) center)
    (hunit : ∀ x : EuclideanSpace ℝ (Fin (n + 2)), C.G x = 0 →
      tcoord x = tafter → eps / 2 ≤ dist x center →
      ∀ d : ℝ, |d| ≤ R.safeTime → tcoord (R.base.flow x d) = tcoord x + d)
    (htbefore : tbefore = tcoord center + dbefore)
    (htafter : tafter = tcoord center + dafter)
    (hdbefore : |dbefore| ≤ R.safeTime) (hdafter : |dafter| ≤ R.safeTime)
    {O O' : Vbefore.OrbitIndex} {w w' : I}
    (hO : spacePart (R.base.flow (ξ w) (dbefore - dafter)) ∈
      (O : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hO' : spacePart (R.base.flow (ξ w') (dbefore - dafter)) ∈
      (O' : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    O = O' := by
  set γ : C(I, EuclideanSpace ℝ (Fin (n + 1))) :=
    ⟨fun w => spacePart (R.base.flow (ξ w) (dbefore - dafter)),
      continuous_spacePart.comp
        (R.flowShift ξ (dbefore - dafter)).continuous⟩ with hγ
  have hlevel : ∀ w : I,
      tcoord (R.base.flow (ξ w) (dbefore - dafter)) = tbefore := fun w =>
    tcoord_slabFlow_across hunit htbefore htafter hdbefore hdafter (hfib w)
      (htime w) (hfar w)
  have hmemfib : ∀ w : I, γ w ∈
      (SlabTamedField.sliceFLSAt C.toLevelCobordismData tbefore
        hbefore).fiber := by
    intro w
    rw [SlabTamedField.sliceFLSAt_fiber]
    show C.toLevelCobordismData.G (cobSpaceTime (γ w) tbefore) = 0
    have hst : cobSpaceTime (γ w) tbefore =
        R.base.flow (ξ w) (dbefore - dafter) := by
      rw [← hlevel w]
      exact spaceTime_spacePart _
    rw [hst]
    exact R.base.flow_mem_fiber (hfib w) _
  have hsame0 : γ w' ∈ Vbefore.orbit (γ w) :=
    Vbefore.mem_orbit_of_preconnected γ.continuous hmemfib w w'
  have hsame : spacePart (R.base.flow (ξ w') (dbefore - dafter)) ∈
      Vbefore.orbit (spacePart (R.base.flow (ξ w) (dbefore - dafter))) := hsame0
  apply Subtype.ext
  rw [Vbefore.orbitPoint_orbit O] at hO
  rw [Vbefore.orbitPoint_orbit O'] at hO'
  rw [Vbefore.orbitPoint_orbit O, Vbefore.orbitPoint_orbit O',
    ← Vbefore.orbit_eq_of_mem hO, ← Vbefore.orbit_eq_of_mem hO',
    Vbefore.orbit_eq_of_mem hsame]

end SlabFlowFamily

/-! ## Label combinatorics of the four chart-boundary ends -/

/-- **Four distinct end labels cannot share a transverse sign.** -/
theorem saddleFourLabel_snd_not_constant (e : SaddleBranch) :
    ∀ l₀ l₁ l₂ l₃ : Fin 4,
      l₀ ≠ l₁ → l₀ ≠ l₂ → l₀ ≠ l₃ → l₁ ≠ l₂ → l₁ ≠ l₃ → l₂ ≠ l₃ →
      (saddleBranchPairOfFinFour l₀).2 = e →
      (saddleBranchPairOfFinFour l₁).2 = e →
      (saddleBranchPairOfFinFour l₂).2 = e →
      (saddleBranchPairOfFinFour l₃).2 = e → False := by
  cases e <;> decide

/-- **Four distinct end labels cannot share a branch sign.** -/
theorem saddleFourLabel_fst_not_constant (e : SaddleBranch) :
    ∀ l₀ l₁ l₂ l₃ : Fin 4,
      l₀ ≠ l₁ → l₀ ≠ l₂ → l₀ ≠ l₃ → l₁ ≠ l₂ → l₁ ≠ l₃ → l₂ ≠ l₃ →
      (saddleBranchPairOfFinFour l₀).1 = e →
      (saddleBranchPairOfFinFour l₁).1 = e →
      (saddleBranchPairOfFinFour l₂).1 = e →
      (saddleBranchPairOfFinFour l₃).1 = e → False := by
  cases e <;> decide

/-! ## Capture at a marked chart-boundary end of the band -/

variable {n : ℕ}
variable {X₀ X₁ : FramedLevelSet n}
variable {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}
variable {SC : SignedFramedLevelCobordism S₀ S₁}

namespace ValueSeparatedSignedMorsePackage

/-- **Unit time speed of the band field on the upper short slice.** -/
theorem bandExterior_tcoord_flow_after
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    {s : ℝ} (hb : 0 < s) (hbw : s < D.chronologicalWindowRadius t ht)
    (x : EuclideanSpace ℝ (Fin (n + 2)))
    (hfib : D.signedOutput.cobordism.G x = 0)
    (htime : tcoord x = tcoord (D.position.eventCenter t ht) + s ^ 2)
    (hfar : D.bandCoverRadius t ht / 2 ≤
      dist x (D.position.eventCenter t ht))
    (d : ℝ) (hd : |d| ≤ (D.bandTimeField t ht).safeTime) :
    tcoord ((D.bandTimeField t ht).base.flow x d) = tcoord x + d :=
  D.eventExterior_tcoord_flow t ht (q := D.bandCoverRadius t ht / 2)
    (by have := D.bandCoverRadius_pos t ht; linarith) hb hbw x hfib
    (Or.inr htime) hfar d hd

/-- **Unit time speed of the band field on the lower short slice.** -/
theorem bandExterior_tcoord_flow_before
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    {s : ℝ} (hb : 0 < s) (hbw : s < D.chronologicalWindowRadius t ht)
    (x : EuclideanSpace ℝ (Fin (n + 2)))
    (hfib : D.signedOutput.cobordism.G x = 0)
    (htime : tcoord x = tcoord (D.position.eventCenter t ht) - s ^ 2)
    (hfar : D.bandCoverRadius t ht / 2 ≤
      dist x (D.position.eventCenter t ht))
    (d : ℝ) (hd : |d| ≤ (D.bandTimeField t ht).safeTime) :
    tcoord ((D.bandTimeField t ht).base.flow x d) = tcoord x + d :=
  D.eventExterior_tcoord_flow t ht (q := D.bandCoverRadius t ht / 2)
    (by have := D.bandCoverRadius_pos t ht; linarith) hb hbw x hfib
    (Or.inl htime) hfar d hd

/-- **The slab transport of a marked upper chart-boundary end lands on the
lower branch component labelled by its transverse sign.** -/
theorem flowedPositiveBoundaryEnd_mem_negativeBranchOrbit
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle)
    {s : ℝ} (hb : 0 < s) (hbw : s < D.chronologicalWindowRadius t ht)
    (Vneg : TamedField
      ((D.chronologicalEventEmbeddedShrink t ht).saddleNegativeSlice s
        (D.shortBeforeTimeAt_regular t ht hb hbw)))
    (p : SaddleBranch × SaddleBranch)
    (hsafe : s ^ 2 ≤ (D.bandTimeField t ht).safeTime)
    (hclose : dist
        ((D.position.eventModel t ht).saddlePositiveBoundaryEnd p.1 p.2
          (D.chronologicalSaddleBoundaryRadius t ht) s)
        ((D.position.eventModel t ht).saddleCriticalBoundaryEnd p
          (D.chronologicalSaddleBoundaryRadius t ht)) +
        2 * ((D.bandTimeField t ht).base.bound : ℝ) * s ^ 2 <
      D.chronologicalSaddleRecoveryMargin t ht
        (D.chronologicalSaddleEndpointLocalFiberCover t ht) p)
    (hfar : D.bandCoverRadius t ht / 2 +
        ((D.bandTimeField t ht).base.bound : ℝ) * s ^ 2 ≤
      dist ((D.position.eventModel t ht).saddlePositiveBoundaryEnd p.1 p.2
        (D.chronologicalSaddleBoundaryRadius t ht) s)
        (D.position.eventCenter t ht)) :
    spacePart ((D.bandTimeField t ht).base.flow
        ((D.position.eventModel t ht).saddlePositiveBoundaryEnd p.1 p.2
          (D.chronologicalSaddleBoundaryRadius t ht) s)
        (-(s ^ 2) - s ^ 2)) ∈
      (((D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchOrbitIndex
          hindex p.2 (D.chronologicalSaddleBoundaryRadius t ht) s
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortBeforeTimeAt_regular t ht hb hbw) Vneg : Vneg.OrbitIndex) :
        Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  have hρ : 0 < D.chronologicalSaddleBoundaryRadius t ht :=
    D.chronologicalSaddleBoundaryRadius_pos t ht
  have hs : s ^ 2 < D.chronologicalSaddleBoundaryRadius t ht ^ 2 :=
    D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw
  have hρrad : D.chronologicalSaddleBoundaryRadius t ht <
      (D.chronologicalEventEmbeddedShrink t ht).radius :=
    D.chronologicalSaddleBoundaryRadius_lt_embedded t ht
  have hρM : D.chronologicalSaddleBoundaryRadius t ht <
      (D.position.eventModel t ht).radius :=
    hρrad.trans_le (D.chronologicalEventEmbeddedShrink t ht).radius_le
  set x₀ := (D.position.eventModel t ht).saddlePositiveBoundaryEnd p.1 p.2
    (D.chronologicalSaddleBoundaryRadius t ht) s with hx₀
  have hfib : D.signedOutput.cobordism.G x₀ = 0 :=
    (D.position.eventModel t ht).saddlePositiveBoundaryEnd_fiber p.1 p.2
      hρ hs hρM
  have htime : tcoord x₀ = tcoord (D.position.eventCenter t ht) + s ^ 2 :=
    (D.position.eventModel t ht).saddlePositiveBoundaryEnd_time hindex p.1 p.2
      hρ hs hρM
  have habs : |s ^ 2| = s ^ 2 := abs_of_nonneg (sq_nonneg s)
  have hdafter : |s ^ 2| ≤ (D.bandTimeField t ht).safeTime := by
    rw [habs]; exact hsafe
  have hunit : ∀ x : EuclideanSpace ℝ (Fin (n + 2)),
      D.signedOutput.cobordism.G x = 0 →
      tcoord x = tcoord (D.position.eventCenter t ht) + s ^ 2 →
      D.bandCoverRadius t ht / 2 ≤ dist x (D.position.eventCenter t ht) →
      ∀ d : ℝ, |d| ≤ (D.bandTimeField t ht).safeTime →
        tcoord ((D.bandTimeField t ht).base.flow x d) = tcoord x + d :=
    fun x hx ht' hf d hd => D.bandExterior_tcoord_flow_after t ht hb hbw x hx
      ht' hf d hd
  have hfar' : D.bandCoverRadius t ht / 2 +
      ((D.bandTimeField t ht).base.bound : ℝ) * |s ^ 2| ≤
      dist x₀ (D.position.eventCenter t ht) := by
    rw [habs]; exact hfar
  have hcore := slabFlowBack_mem_core
    (R := D.bandTimeField t ht) (eps := D.bandCoverRadius t ht)
    (dafter := s ^ 2) (tafter := tcoord (D.position.eventCenter t ht) + s ^ 2)
    hunit rfl hdafter hfib htime hfar'
  have hcore' := hcore
  rw [mem_criticalSliceExteriorCore] at hcore'
  set w₁ := (D.bandTimeField t ht).base.flow x₀ (-(s ^ 2)) with hw₁
  have hmove : dist w₁ x₀ ≤ ((D.bandTimeField t ht).base.bound : ℝ) * s ^ 2 := by
    have h := (D.bandTimeField t ht).base.dist_flow_self_le x₀ (-(s ^ 2)) 0
    rw [(D.bandTimeField t ht).base.flow_zero, sub_zero, abs_neg, habs] at h
    exact h
  have hclose' : dist w₁
      ((D.position.eventModel t ht).saddleCriticalBoundaryEnd p
        (D.chronologicalSaddleBoundaryRadius t ht)) +
      ((D.bandTimeField t ht).base.bound : ℝ) * |(-(s ^ 2) : ℝ)| <
      D.chronologicalSaddleRecoveryMargin t ht
        (D.chronologicalSaddleEndpointLocalFiberCover t ht) p := by
    have htri := dist_triangle w₁ x₀
      ((D.position.eventModel t ht).saddleCriticalBoundaryEnd p
        (D.chronologicalSaddleBoundaryRadius t ht))
    rw [abs_neg, habs]
    linarith
  have hdneg : |(-(s ^ 2) : ℝ)| ≤ (D.bandTimeField t ht).safeTime := by
    rw [abs_neg, habs]; exact hsafe
  obtain ⟨u, huT, hup, _hu1, hu2, huq⟩ :=
    D.exists_saddleEndpointLevelCapture t ht hindex
      (D.chronologicalSaddleEndpointLocalFiberCover t ht)
      (D.bandTimeField t ht) p hcore
      ((D.bandTimeField t ht).flow_mem_fiber hfib (-(s ^ 2))) hdneg hclose'
  have hquad : morseQuadratic .saddle (u 0, u 1) = -(s ^ 2) := by
    rw [huq, hcore'.2.1]
    ring
  have hflowEq : (D.bandTimeField t ht).base.flow x₀ (-(s ^ 2) - s ^ 2) =
      (D.bandTimeField t ht).base.flow w₁ (-(s ^ 2)) :=
    flow_sub_eq_flow_flow x₀ (-(s ^ 2)) (s ^ 2)
  exact (D.chronologicalEventEmbeddedShrink t
      ht).mem_saddleNegativeBranchOrbit_of_chartParam
    (D.chronologicalEventFullRadiusSmooth t ht) hindex p.2
    (D.chronologicalSaddleBoundaryRadius t ht) s u hquad hu2 hρ hs hρrad
    (huT.trans_le (D.chronologicalEventEmbeddedShrink t ht).radius_le)
    (D.shortBeforeTimeAt_regular t ht hb hbw) Vneg
    (by rw [hup, ← hflowEq])

/-- **The slab transport of a marked lower chart-boundary end lands on the
upper branch component labelled by its branch sign.** -/
theorem flowedNegativeBoundaryEnd_mem_positiveBranchOrbit
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle)
    {s : ℝ} (hb : 0 < s) (hbw : s < D.chronologicalWindowRadius t ht)
    (Vpos : TamedField
      ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveSlice s
        (D.shortAfterTimeAt_regular t ht hb hbw)))
    (p : SaddleBranch × SaddleBranch)
    (hsafe : s ^ 2 ≤ (D.bandTimeField t ht).safeTime)
    (hclose : dist
        ((D.position.eventModel t ht).saddleNegativeBoundaryEnd p.2 p.1
          (D.chronologicalSaddleBoundaryRadius t ht) s)
        ((D.position.eventModel t ht).saddleCriticalBoundaryEnd p
          (D.chronologicalSaddleBoundaryRadius t ht)) +
        2 * ((D.bandTimeField t ht).base.bound : ℝ) * s ^ 2 <
      D.chronologicalSaddleRecoveryMargin t ht
        (D.chronologicalSaddleEndpointLocalFiberCover t ht) p)
    (hfar : D.bandCoverRadius t ht / 2 +
        ((D.bandTimeField t ht).base.bound : ℝ) * s ^ 2 ≤
      dist ((D.position.eventModel t ht).saddleNegativeBoundaryEnd p.2 p.1
        (D.chronologicalSaddleBoundaryRadius t ht) s)
        (D.position.eventCenter t ht)) :
    spacePart ((D.bandTimeField t ht).base.flow
        ((D.position.eventModel t ht).saddleNegativeBoundaryEnd p.2 p.1
          (D.chronologicalSaddleBoundaryRadius t ht) s)
        (s ^ 2 - -(s ^ 2))) ∈
      (((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchOrbitIndex
          hindex p.1 (D.chronologicalSaddleBoundaryRadius t ht) s
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortAfterTimeAt_regular t ht hb hbw) Vpos : Vpos.OrbitIndex) :
        Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  have hρ : 0 < D.chronologicalSaddleBoundaryRadius t ht :=
    D.chronologicalSaddleBoundaryRadius_pos t ht
  have hs : s ^ 2 < D.chronologicalSaddleBoundaryRadius t ht ^ 2 :=
    D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw
  have hρrad : D.chronologicalSaddleBoundaryRadius t ht <
      (D.chronologicalEventEmbeddedShrink t ht).radius :=
    D.chronologicalSaddleBoundaryRadius_lt_embedded t ht
  have hρM : D.chronologicalSaddleBoundaryRadius t ht <
      (D.position.eventModel t ht).radius :=
    hρrad.trans_le (D.chronologicalEventEmbeddedShrink t ht).radius_le
  set x₀ := (D.position.eventModel t ht).saddleNegativeBoundaryEnd p.2 p.1
    (D.chronologicalSaddleBoundaryRadius t ht) s with hx₀
  have hfib : D.signedOutput.cobordism.G x₀ = 0 :=
    (D.position.eventModel t ht).saddleNegativeBoundaryEnd_fiber p.2 p.1
      hρ hs hρM
  have htime : tcoord x₀ = tcoord (D.position.eventCenter t ht) - s ^ 2 :=
    (D.position.eventModel t ht).saddleNegativeBoundaryEnd_time hindex p.2 p.1
      hρ hs hρM
  have habs : |s ^ 2| = s ^ 2 := abs_of_nonneg (sq_nonneg s)
  have habsn : |(-(s ^ 2) : ℝ)| = s ^ 2 := by rw [abs_neg, habs]
  have hdafter : |(-(s ^ 2) : ℝ)| ≤ (D.bandTimeField t ht).safeTime := by
    rw [habsn]; exact hsafe
  have hunit : ∀ x : EuclideanSpace ℝ (Fin (n + 2)),
      D.signedOutput.cobordism.G x = 0 →
      tcoord x = tcoord (D.position.eventCenter t ht) - s ^ 2 →
      D.bandCoverRadius t ht / 2 ≤ dist x (D.position.eventCenter t ht) →
      ∀ d : ℝ, |d| ≤ (D.bandTimeField t ht).safeTime →
        tcoord ((D.bandTimeField t ht).base.flow x d) = tcoord x + d :=
    fun x hx ht' hf d hd => D.bandExterior_tcoord_flow_before t ht hb hbw x hx
      ht' hf d hd
  have hfar' : D.bandCoverRadius t ht / 2 +
      ((D.bandTimeField t ht).base.bound : ℝ) * |(-(s ^ 2) : ℝ)| ≤
      dist x₀ (D.position.eventCenter t ht) := by
    rw [habsn]; exact hfar
  have hcore := slabFlowBack_mem_core
    (R := D.bandTimeField t ht) (eps := D.bandCoverRadius t ht)
    (dafter := -(s ^ 2)) (tafter := tcoord (D.position.eventCenter t ht) - s ^ 2)
    hunit (by ring) hdafter hfib htime hfar'
  have hcore' := hcore
  rw [mem_criticalSliceExteriorCore] at hcore'
  set w₁ := (D.bandTimeField t ht).base.flow x₀ (-(-(s ^ 2))) with hw₁
  have hmove : dist w₁ x₀ ≤ ((D.bandTimeField t ht).base.bound : ℝ) * s ^ 2 := by
    have h := (D.bandTimeField t ht).base.dist_flow_self_le x₀ (-(-(s ^ 2))) 0
    rw [(D.bandTimeField t ht).base.flow_zero, sub_zero, abs_neg, habsn] at h
    exact h
  have hclose' : dist w₁
      ((D.position.eventModel t ht).saddleCriticalBoundaryEnd p
        (D.chronologicalSaddleBoundaryRadius t ht)) +
      ((D.bandTimeField t ht).base.bound : ℝ) * |(s ^ 2 : ℝ)| <
      D.chronologicalSaddleRecoveryMargin t ht
        (D.chronologicalSaddleEndpointLocalFiberCover t ht) p := by
    have htri := dist_triangle w₁ x₀
      ((D.position.eventModel t ht).saddleCriticalBoundaryEnd p
        (D.chronologicalSaddleBoundaryRadius t ht))
    rw [habs]
    linarith
  have hdpos : |(s ^ 2 : ℝ)| ≤ (D.bandTimeField t ht).safeTime := by
    rw [habs]; exact hsafe
  obtain ⟨u, huT, hup, hu1, _hu2, huq⟩ :=
    D.exists_saddleEndpointLevelCapture t ht hindex
      (D.chronologicalSaddleEndpointLocalFiberCover t ht)
      (D.bandTimeField t ht) p hcore
      ((D.bandTimeField t ht).flow_mem_fiber hfib (-(-(s ^ 2)))) hdpos hclose'
  have hquad : morseQuadratic .saddle (u 0, u 1) = s ^ 2 := by
    rw [huq, hcore'.2.1]
    ring
  have hflowEq : (D.bandTimeField t ht).base.flow x₀ (s ^ 2 - -(s ^ 2)) =
      (D.bandTimeField t ht).base.flow w₁ (s ^ 2) :=
    flow_sub_eq_flow_flow x₀ (s ^ 2) (-(s ^ 2))
  exact (D.chronologicalEventEmbeddedShrink t
      ht).mem_saddlePositiveBranchOrbit_of_chartParam
    (D.chronologicalEventFullRadiusSmooth t ht) hindex p.1
    (D.chronologicalSaddleBoundaryRadius t ht) s u hquad hu1 hρ hs hρrad
    (huT.trans_le (D.chronologicalEventEmbeddedShrink t ht).radius_le)
    (D.shortAfterTimeAt_regular t ht hb hbw) Vpos
    (by rw [hup, ← hflowEq])

end ValueSeparatedSignedMorsePackage

end Submission
