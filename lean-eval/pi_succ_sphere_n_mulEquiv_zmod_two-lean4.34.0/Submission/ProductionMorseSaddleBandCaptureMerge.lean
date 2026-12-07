import Submission.ProductionMorseSaddleBandCaptureHits

/-!
# The merge-side band with both hits discharged

On the merge side the band runs from the upper (after) slice, where the two
local branches share one orbit, down to the lower (before) slice, where they
lie on the two distinct components `O₁` and `O₂`.  The two marked subarcs are
the two *exterior* cyclic cuts of the four-mark common-orbit marking, and this
file proves that their slab transports hit `O₁` and `O₂` respectively.

Everything here is local to one standard Morse event: the only input coming
from the chronological package is the endpoint capture, abstracted as the
hypothesis `hcap`, which says that the slab transport of a marked
chart-boundary end lies on the branch component labelled by the transverse
sign of that end.  `ProductionMorseSaddleBandCaptureHits` supplies it at the
capture scale.

The argument:

* every point of an exterior cut is at distance `≥ eps` from the event centre,
  since it is not a chart point of the upper level (`hcover`);
* hence the whole cut flows across the slab and lands, connectedly, on one
  component of the before slice (`orbitIndex_eq_of_slabFlowFamily`);
* each of its two endpoints is a marked chart-boundary end, so `hcap`
  identifies the component by the transverse label — and the two labels of one
  exterior cut must therefore agree, else `O₁ = O₂`;
* the four endpoint labels of the two exterior cuts exhaust all four ends
  (`saddleFourLabel_snd_not_constant`), so the two exterior cuts carry the two
  *distinct* components, in one of the two orders.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

noncomputable section

open Set Function Metric Filter
open scoped Topology unitInterval

namespace Submission

namespace StandardMorseEventAt.EmbeddedShrink

variable {n : ℕ} {C : FramedLevelCobordism n}
variable {center : EuclideanSpace ℝ (Fin (n + 2))}
variable {M : StandardMorseEventAt (n := n) C center}

/-- **The merge-side cut-and-hit band, from the endpoint capture alone.** -/
theorem exists_mergeHitBand_of_endCapture
    (T : M.EmbeddedShrink) (hindex : M.index = .saddle)
    {ρ eps s : ℝ} (hρ : 0 < ρ) (hb : 0 < s) (hs : s ^ 2 < ρ ^ 2)
    (hρrad : ρ < T.radius)
    (hregneg : sliceRegular C.G (tcoord center - s ^ 2))
    (hregpos : sliceRegular C.G (tcoord center + s ^ 2))
    (Vneg : TamedField (T.saddleNegativeSlice s hregneg))
    (Vpos : TamedField (T.saddlePositiveSlice s hregpos))
    (R : CompactTimeTamedField C.toLevelCobordismData
      (criticalSliceExteriorCore C.toLevelCobordismData center
        (tcoord center) (eps / 2)))
    (hsafe : s ^ 2 ≤ R.safeTime)
    (hflowlt : ((R.base.bound : ℝ)) * s ^ 2 < eps / 2)
    (hcover : ∀ v : EuclideanSpace ℝ (Fin (n + 2)),
      dist v center < eps → C.G v = 0 →
      ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ < ρ ∧ M.param u = v)
    (hunit : ∀ x : EuclideanSpace ℝ (Fin (n + 2)), C.G x = 0 →
      tcoord x = tcoord center + s ^ 2 → eps / 2 ≤ dist x center →
      ∀ d : ℝ, |d| ≤ R.safeTime → tcoord (R.base.flow x d) = tcoord x + d)
    (hcap : ∀ p : SaddleBranch × SaddleBranch,
      eps / 2 + ((R.base.bound : ℝ)) * s ^ 2 ≤
        dist (M.saddlePositiveBoundaryEnd p.1 p.2 ρ s) center →
      spacePart (R.base.flow (M.saddlePositiveBoundaryEnd p.1 p.2 ρ s)
          (-(s ^ 2) - s ^ 2)) ∈
        ((T.saddleNegativeBranchOrbitIndex hindex p.2 ρ s hρ hs hρrad
          hregneg Vneg : Vneg.OrbitIndex) :
          Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hne : T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
        hregneg Vneg ≠
      T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
        hregneg Vneg)
    (heq : T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
        hregpos Vpos =
      T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
        hregpos Vpos) :
    ∃ B : SaddleChartHitBand M ρ eps (-(s ^ 2)) (s ^ 2) R hregneg hregpos
        Vneg Vpos
        (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregneg Vneg)
        (T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
          hregneg Vneg)
        (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregpos Vpos),
      ∃ iloc jloc r₁ r₂ : Fin 4,
        Set.range (T.saddlePositiveSpatialSegment .negative ρ s hρ hs hρrad) =
          (T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
            hregpos Vpos heq).cyclicCutRange iloc ∧
        Set.range (T.saddlePositiveSpatialSegment .positive ρ s hρ hs hρrad) =
          (T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
            hregpos Vpos heq).cyclicCutRange jloc ∧
        iloc ≠ jloc ∧ r₁ ≠ r₂ ∧
        r₁ ≠ iloc ∧ r₁ ≠ jloc ∧ r₂ ≠ iloc ∧ r₂ ≠ jloc ∧
        (∀ q : I, (T.saddlePositiveBranchOrbitParam hindex .negative ρ s hρ hs
            hρrad hregpos Vpos).curve (Set.Icc.convexComb B.cut₀ B.cut₁ q) ∈
          (T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
            hregpos Vpos heq).cyclicCutRange r₁) ∧
        (∀ q : I, (T.saddlePositiveBranchOrbitParam hindex .negative ρ s hρ hs
            hρrad hregpos Vpos).curve (Set.Icc.convexComb B.cut₂ B.cut₃ q) ∈
          (T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
            hregpos Vpos heq).cyclicCutRange r₂) := by
  classical
  have hρM : ρ < M.radius := hρrad.trans_le T.radius_le
  have hbound : (0 : ℝ) ≤ (R.base.bound : ℝ) := R.base.bound.coe_nonneg
  have habs : |s ^ 2| = s ^ 2 := abs_of_nonneg (sq_nonneg s)
  have habsn : |(-(s ^ 2) : ℝ)| = s ^ 2 := by rw [abs_neg, habs]
  obtain ⟨iloc, jloc, hijloc, hiloc, hjloc, hother⟩ :=
    T.saddlePositiveCommonOrbit_exists_uniformExteriorCuts hindex ρ s hρ hb hs
      hρrad hregpos Vpos heq
  -- every point of a non-local cut is far from the centre
  have hcutFib : ∀ (r : Fin 4) (y : EuclideanSpace ℝ (Fin (n + 1))),
      y ∈ (T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
        hregpos Vpos heq).cyclicCutRange r →
      C.G (cobSpaceTime y (tcoord center + s ^ 2)) = 0 := by
    intro r y hy
    rw [← (T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
      hregpos Vpos heq).range_cyclicCutPath r] at hy
    obtain ⟨w, rfl⟩ := hy
    exact (T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
      hregpos Vpos heq).cyclicCutAmbientPath_fiber r w
  have hcutFar : ∀ (r : Fin 4), r ≠ iloc → r ≠ jloc →
      ∀ y : EuclideanSpace ℝ (Fin (n + 1)),
      y ∈ (T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
        hregpos Vpos heq).cyclicCutRange r →
      eps / 2 + ((R.base.bound : ℝ)) * s ^ 2 ≤
        dist (cobSpaceTime y (tcoord center + s ^ 2)) center := by
    intro r hri hrj y hy
    have h : eps ≤ dist (cobSpaceTime y (tcoord center + s ^ 2)) center := by
      refine le_dist_center_of_saddleChart_avoid hindex hρM hcover
        (hcutFib r y hy) (by rw [tcoord_spaceTime]) ?_
      intro u hquad hnorm hEq
      rw [spacePart_spaceTime] at hEq
      exact hother r hri hrj u hquad hnorm (hEq ▸ hy)
    linarith
  -- the four marks as ambient chart-boundary ends
  have hmarkAmb : ∀ l : Fin 4,
      cobSpaceTime ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs
          hρrad hregpos Vpos heq).point l) (tcoord center + s ^ 2) =
        M.saddlePositiveBoundaryEnd (saddleBranchPairOfFinFour l).1
          (saddleBranchPairOfFinFour l).2 ρ s := by
    intro l
    have hpt : (T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
        hregpos Vpos heq).point l =
        spacePart (M.saddlePositiveBoundaryEnd
          (saddleBranchPairOfFinFour l).1
          (saddleBranchPairOfFinFour l).2 ρ s) := rfl
    have htX : tcoord (M.saddlePositiveBoundaryEnd
        (saddleBranchPairOfFinFour l).1 (saddleBranchPairOfFinFour l).2 ρ s) =
        tcoord center + s ^ 2 :=
      M.saddlePositiveBoundaryEnd_time hindex _ _ hρ hs hρM
    rw [hpt, ← htX, spaceTime_spacePart]
  -- marks are endpoints of their own cut
  have hsrcMem : ∀ r : Fin 4,
      (T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregpos Vpos heq).point
        ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregpos Vpos heq).cyclicCutSourceLabel r) ∈
      (T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
        hregpos Vpos heq).cyclicCutRange r := by
    intro r
    rw [← (T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
      hregpos Vpos heq).range_cyclicCutPath r]
    exact ⟨0, ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
      hregpos Vpos heq).cyclicCutPath r).source⟩
  have htgtMem : ∀ r : Fin 4,
      (T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregpos Vpos heq).point
        ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregpos Vpos heq).cyclicCutTargetLabel r) ∈
      (T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
        hregpos Vpos heq).cyclicCutRange r := by
    intro r
    rw [← (T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
      hregpos Vpos heq).range_cyclicCutPath r]
    exact ⟨1, ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
      hregpos Vpos heq).cyclicCutPath r).target⟩
  -- the flowed mark lies on the branch component of its transverse label
  have hlabelOrbit : ∀ (r : Fin 4), r ≠ iloc → r ≠ jloc → ∀ l : Fin 4,
      (T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
        hregpos Vpos heq).point l ∈
        (T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregpos Vpos heq).cyclicCutRange r →
      spacePart (R.base.flow
        (cobSpaceTime ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ
          hs hρrad hregpos Vpos heq).point l) (tcoord center + s ^ 2))
        (-(s ^ 2) - s ^ 2)) ∈
        ((T.saddleNegativeBranchOrbitIndex hindex
          (saddleBranchPairOfFinFour l).2 ρ s hρ hs hρrad hregneg Vneg :
          Vneg.OrbitIndex) : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    intro r hri hrj l hl
    have hfar := hcutFar r hri hrj _ hl
    rw [hmarkAmb l] at hfar ⊢
    exact hcap (saddleBranchPairOfFinFour l) hfar
  have hmemEq : ∀ {x y : EuclideanSpace ℝ (Fin (n + 1))}
      {S : Set (EuclideanSpace ℝ (Fin (n + 1)))}, x = y → y ∈ S → x ∈ S :=
    fun h hy => h ▸ hy
  have hlabelOrbit' : ∀ (r : Fin 4), r ≠ iloc → r ≠ jloc →
      ∀ (l : Fin 4) (e : SaddleBranch), (saddleBranchPairOfFinFour l).2 = e →
      (T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
        hregpos Vpos heq).point l ∈
        (T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregpos Vpos heq).cyclicCutRange r →
      spacePart (R.base.flow
        (cobSpaceTime ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ
          hs hρrad hregpos Vpos heq).point l) (tcoord center + s ^ 2))
        (-(s ^ 2) - s ^ 2)) ∈
        ((T.saddleNegativeBranchOrbitIndex hindex e ρ s hρ hs hρrad hregneg
          Vneg : Vneg.OrbitIndex) :
          Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    intro r hri hrj l e he hl
    subst he
    exact hlabelOrbit r hri hrj l hl
  -- the two endpoint labels of an exterior cut have equal transverse sign
  have hlabelEq : ∀ (r : Fin 4), r ≠ iloc → r ≠ jloc →
      (saddleBranchPairOfFinFour
        ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregpos Vpos heq).cyclicCutSourceLabel r)).2 =
      (saddleBranchPairOfFinFour
        ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregpos Vpos heq).cyclicCutTargetLabel r)).2 := by
    intro r hri hrj
    by_contra hlab
    have hO := orbitIndex_eq_of_slabFlowFamily
      (R := R) (eps := eps) (dbefore := -(s ^ 2)) (dafter := s ^ 2)
      (tbefore := tcoord center - s ^ 2)
      (tafter := tcoord center + s ^ 2)
      (hbefore := hregneg) (Vbefore := Vneg)
      ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
        hregpos Vpos heq).cyclicCutAmbientPath r).toContinuousMap
      (fun w => (T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs
        hρrad hregpos Vpos heq).cyclicCutAmbientPath_fiber r w)
      (fun w => by
        show tcoord (cobSpaceTime
          ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
            hregpos Vpos heq).cyclicCutPath r w)
          (tcoord center + s ^ 2)) = tcoord center + s ^ 2
        rw [tcoord_spaceTime])
      (fun w => by
        have h := hcutFar r hri hrj
          ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
            hregpos Vpos heq).cyclicCutPath r w)
          (by
            rw [← (T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs
              hρrad hregpos Vpos heq).range_cyclicCutPath r]
            exact ⟨w, rfl⟩)
        rw [habs]
        exact h)
      hunit (by ring) rfl (by rw [habsn]; exact hsafe)
      (by rw [habs]; exact hsafe)
      (O := T.saddleNegativeBranchOrbitIndex hindex
        (saddleBranchPairOfFinFour
          ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
            hregpos Vpos heq).cyclicCutSourceLabel r)).2 ρ s hρ hs hρrad
        hregneg Vneg)
      (O' := T.saddleNegativeBranchOrbitIndex hindex
        (saddleBranchPairOfFinFour
          ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
            hregpos Vpos heq).cyclicCutTargetLabel r)).2 ρ s hρ hs hρrad
        hregneg Vneg)
      (w := 0) (w' := 1)
      (hmemEq
        (congrArg (fun z => spacePart (R.base.flow z (-(s ^ 2) - s ^ 2)))
          ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
            hregpos Vpos heq).cyclicCutAmbientPath r).source)
        (hlabelOrbit r hri hrj _ (hsrcMem r)))
      (hmemEq
        (congrArg (fun z => spacePart (R.base.flow z (-(s ^ 2) - s ^ 2)))
          ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
            hregpos Vpos heq).cyclicCutAmbientPath r).target)
        (hlabelOrbit r hri hrj _ (htgtMem r)))
    apply hne
    rcases hp : (saddleBranchPairOfFinFour
      ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
        hregpos Vpos heq).cyclicCutSourceLabel r)).2 with _ | _ <;>
      rcases hq : (saddleBranchPairOfFinFour
        ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregpos Vpos heq).cyclicCutTargetLabel r)).2 with _ | _ <;>
      rw [hp, hq] at hO hlab
    · exact absurd rfl hlab
    · exact hO.symm
    · exact hO
    · exact absurd rfl hlab
  -- assembling a band from a labelled pair of exterior cuts
  have hassemble : ∀ (r₁ r₂ : Fin 4), r₁ ≠ iloc → r₁ ≠ jloc → r₂ ≠ iloc →
      r₂ ≠ jloc →
      ∀ c₀ c₁ c₂ c₃ : I, c₀ ≠ c₁ → ¬(c₀ = 0 ∧ c₁ = 1) → ¬(c₀ = 1 ∧ c₁ = 0) →
      c₂ ≠ c₃ → ¬(c₂ = 0 ∧ c₃ = 1) → ¬(c₂ = 1 ∧ c₃ = 0) →
      (∀ q : I, (T.saddlePositiveBranchOrbitParam hindex .negative ρ s hρ hs
          hρrad hregpos Vpos).curve (Set.Icc.convexComb c₀ c₁ q) ∈
        (T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregpos Vpos heq).cyclicCutRange r₁) →
      (∀ q : I, (T.saddlePositiveBranchOrbitParam hindex .negative ρ s hρ hs
          hρrad hregpos Vpos).curve (Set.Icc.convexComb c₂ c₃ q) ∈
        (T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregpos Vpos heq).cyclicCutRange r₂) →
      (T.saddlePositiveBranchOrbitParam hindex .negative ρ s hρ hs hρrad
          hregpos Vpos).curve c₀ =
        (T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
            hregpos Vpos heq).point
          ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
            hregpos Vpos heq).cyclicCutSourceLabel r₁) →
      (T.saddlePositiveBranchOrbitParam hindex .negative ρ s hρ hs hρrad
          hregpos Vpos).curve c₂ =
        (T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
            hregpos Vpos heq).point
          ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
            hregpos Vpos heq).cyclicCutSourceLabel r₂) →
      (saddleBranchPairOfFinFour
        ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregpos Vpos heq).cyclicCutSourceLabel r₁)).2 =
          SaddleBranch.negative →
      (saddleBranchPairOfFinFour
        ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregpos Vpos heq).cyclicCutSourceLabel r₂)).2 =
          SaddleBranch.positive →
      ∃ B : SaddleChartHitBand M ρ eps (-(s ^ 2)) (s ^ 2) R hregneg hregpos
          Vneg Vpos
          (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
            hregneg Vneg)
          (T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
            hregneg Vneg)
          (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
            hregpos Vpos),
        (∀ q : I, (T.saddlePositiveBranchOrbitParam hindex .negative ρ s hρ hs
            hρrad hregpos Vpos).curve (Set.Icc.convexComb B.cut₀ B.cut₁ q) ∈
          (T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
            hregpos Vpos heq).cyclicCutRange r₁) ∧
        (∀ q : I, (T.saddlePositiveBranchOrbitParam hindex .negative ρ s hρ hs
            hρrad hregpos Vpos).curve (Set.Icc.convexComb B.cut₂ B.cut₃ q) ∈
          (T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
            hregpos Vpos heq).cyclicCutRange r₂) := by
    intro r₁ r₂ hr₁i hr₁j hr₂i hr₂j c₀ c₁ c₂ c₃ hc01 hc01a hc01b hc23
      hc23a hc23b hin₁ hin₂ hp₀ hp₂ he₁ he₂
    refine ⟨{
      cut₀ := c₀
      cut₁ := c₁
      cut₂ := c₂
      cut₃ := c₃
      cut₀_ne := hc01
      cut₀_ne_ends := hc01a
      cut₁_ne_ends := hc01b
      cut₂_ne := hc23
      cut₂_ne_ends := hc23a
      cut₃_ne_ends := hc23b
      avoid₁ := fun q u hquad hnorm hEq =>
        hother r₁ hr₁i hr₁j u hquad hnorm (hEq ▸ hin₁ q)
      avoid₂ := fun q u hquad hnorm hEq =>
        hother r₂ hr₂i hr₂j u hquad hnorm (hEq ▸ hin₂ q)
      hit₁ := ?_
      hit₂ := ?_
      hindex := hindex
      hρM := hρM
      htbefore := by ring
      htafter := rfl
      hdbefore := by rw [habsn]; exact hsafe
      hdafter := by rw [habs]; exact hsafe
      hcover := hcover
      hflow := by rw [habs]; exact hflowlt
      hunit := hunit }, hin₁, hin₂⟩
    · refine ⟨0, ?_⟩
      have hval : transportedSubarc R
          (Vpos.intrinsicSimpleClosedOrbitParam
            (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
              hregpos Vpos)) c₀ c₁ (-(s ^ 2) - s ^ 2) 0 =
          spacePart (R.base.flow
            (cobSpaceTime ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s
              hρ hs hρrad hregpos Vpos heq).point
              ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
                hregpos Vpos heq).cyclicCutSourceLabel r₁))
              (tcoord center + s ^ 2)) (-(s ^ 2) - s ^ 2)) := by
        have happly : transportedSubarc R
            (Vpos.intrinsicSimpleClosedOrbitParam
              (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
                hregpos Vpos)) c₀ c₁ (-(s ^ 2) - s ^ 2) 0 =
            spacePart (R.base.flow (cobSpaceTime
              ((T.saddlePositiveBranchOrbitParam hindex .negative ρ s hρ hs
                hρrad hregpos Vpos).curve (Set.Icc.convexComb c₀ c₁ 0))
              (tcoord center + s ^ 2)) (-(s ^ 2) - s ^ 2)) := rfl
        rw [happly, Set.Icc.convexComb_zero]
        exact congrArg (fun y => spacePart (R.base.flow
          (cobSpaceTime y (tcoord center + s ^ 2)) (-(s ^ 2) - s ^ 2))) hp₀
      exact hmemEq hval
        (hlabelOrbit' r₁ hr₁i hr₁j _ SaddleBranch.negative he₁ (hsrcMem r₁))
    · refine ⟨0, ?_⟩
      have hval : transportedSubarc R
          (Vpos.intrinsicSimpleClosedOrbitParam
            (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
              hregpos Vpos)) c₂ c₃ (-(s ^ 2) - s ^ 2) 0 =
          spacePart (R.base.flow
            (cobSpaceTime ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s
              hρ hs hρrad hregpos Vpos heq).point
              ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
                hregpos Vpos heq).cyclicCutSourceLabel r₂))
              (tcoord center + s ^ 2)) (-(s ^ 2) - s ^ 2)) := by
        have happly : transportedSubarc R
            (Vpos.intrinsicSimpleClosedOrbitParam
              (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
                hregpos Vpos)) c₂ c₃ (-(s ^ 2) - s ^ 2) 0 =
            spacePart (R.base.flow (cobSpaceTime
              ((T.saddlePositiveBranchOrbitParam hindex .negative ρ s hρ hs
                hρrad hregpos Vpos).curve (Set.Icc.convexComb c₂ c₃ 0))
              (tcoord center + s ^ 2)) (-(s ^ 2) - s ^ 2)) := rfl
        rw [happly, Set.Icc.convexComb_zero]
        exact congrArg (fun y => spacePart (R.base.flow
          (cobSpaceTime y (tcoord center + s ^ 2)) (-(s ^ 2) - s ^ 2))) hp₂
      exact hmemEq hval
        (hlabelOrbit' r₂ hr₂i hr₂j _ SaddleBranch.positive he₂ (hsrcMem r₂))
  -- ordering the two exterior cuts by their transverse label
  have horder : ∀ (r₁ r₂ : Fin 4), r₁ ≠ iloc → r₁ ≠ jloc → r₂ ≠ iloc →
      r₂ ≠ jloc → r₁ ≠ r₂ →
      ∀ c₀ c₁ c₂ c₃ : I, c₀ ≠ c₁ → ¬(c₀ = 0 ∧ c₁ = 1) → ¬(c₀ = 1 ∧ c₁ = 0) →
      c₂ ≠ c₃ → ¬(c₂ = 0 ∧ c₃ = 1) → ¬(c₂ = 1 ∧ c₃ = 0) →
      (∀ q : I, (T.saddlePositiveBranchOrbitParam hindex .negative ρ s hρ hs
          hρrad hregpos Vpos).curve (Set.Icc.convexComb c₀ c₁ q) ∈
        (T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregpos Vpos heq).cyclicCutRange r₁) →
      (∀ q : I, (T.saddlePositiveBranchOrbitParam hindex .negative ρ s hρ hs
          hρrad hregpos Vpos).curve (Set.Icc.convexComb c₂ c₃ q) ∈
        (T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregpos Vpos heq).cyclicCutRange r₂) →
      (T.saddlePositiveBranchOrbitParam hindex .negative ρ s hρ hs hρrad
          hregpos Vpos).curve c₀ =
        (T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
            hregpos Vpos heq).point
          ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
            hregpos Vpos heq).cyclicCutSourceLabel r₁) →
      (T.saddlePositiveBranchOrbitParam hindex .negative ρ s hρ hs hρrad
          hregpos Vpos).curve c₂ =
        (T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
            hregpos Vpos heq).point
          ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
            hregpos Vpos heq).cyclicCutSourceLabel r₂) →
      (saddleBranchPairOfFinFour
        ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregpos Vpos heq).cyclicCutSourceLabel r₁)).2 ≠
      (saddleBranchPairOfFinFour
        ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregpos Vpos heq).cyclicCutSourceLabel r₂)).2 →
      ∃ B : SaddleChartHitBand M ρ eps (-(s ^ 2)) (s ^ 2) R hregneg hregpos
          Vneg Vpos
          (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
            hregneg Vneg)
          (T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
            hregneg Vneg)
          (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
            hregpos Vpos),
        ∃ ra rb : Fin 4, ra ≠ rb ∧ ra ≠ iloc ∧ ra ≠ jloc ∧ rb ≠ iloc ∧
          rb ≠ jloc ∧
          (∀ q : I, (T.saddlePositiveBranchOrbitParam hindex .negative ρ s hρ
              hs hρrad hregpos Vpos).curve
              (Set.Icc.convexComb B.cut₀ B.cut₁ q) ∈
            (T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
              hregpos Vpos heq).cyclicCutRange ra) ∧
          (∀ q : I, (T.saddlePositiveBranchOrbitParam hindex .negative ρ s hρ
              hs hρrad hregpos Vpos).curve
              (Set.Icc.convexComb B.cut₂ B.cut₃ q) ∈
            (T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
              hregpos Vpos heq).cyclicCutRange rb) := by
    intro r₁ r₂ hr₁i hr₁j hr₂i hr₂j hr c₀ c₁ c₂ c₃ hc01 hc01a hc01b hc23
      hc23a hc23b hin₁ hin₂ hp₀ hp₂ hlab
    rcases hx : (saddleBranchPairOfFinFour
      ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
        hregpos Vpos heq).cyclicCutSourceLabel r₁)).2 with _ | _
    · have hy : (saddleBranchPairOfFinFour
          ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
            hregpos Vpos heq).cyclicCutSourceLabel r₂)).2 =
          SaddleBranch.negative := by
        rcases hz : (saddleBranchPairOfFinFour
          ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
            hregpos Vpos heq).cyclicCutSourceLabel r₂)).2 with _ | _
        · exact absurd (hx.trans hz.symm) hlab
        · rfl
      obtain ⟨B, hB₁, hB₂⟩ := hassemble r₂ r₁ hr₂i hr₂j hr₁i hr₁j
        c₂ c₃ c₀ c₁ hc23 hc23a hc23b hc01 hc01a hc01b hin₂ hin₁ hp₂ hp₀ hy hx
      exact ⟨B, r₂, r₁, Ne.symm hr, hr₂i, hr₂j, hr₁i, hr₁j, hB₁, hB₂⟩
    · have hy : (saddleBranchPairOfFinFour
          ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
            hregpos Vpos heq).cyclicCutSourceLabel r₂)).2 =
          SaddleBranch.positive := by
        rcases hz : (saddleBranchPairOfFinFour
          ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
            hregpos Vpos heq).cyclicCutSourceLabel r₂)).2 with _ | _
        · rfl
        · exact absurd (hx.trans hz.symm) hlab
      obtain ⟨B, hB₁, hB₂⟩ := hassemble r₁ r₂ hr₁i hr₁j hr₂i hr₂j
        c₀ c₁ c₂ c₃ hc01 hc01a hc01b hc23 hc23a hc23b hin₁ hin₂ hp₀ hp₂ hx hy
      exact ⟨B, r₁, r₂, hr, hr₁i, hr₁j, hr₂i, hr₂j, hB₁, hB₂⟩
  -- the two exterior cuts, by the four-mark cut classification
  have hdisj : Disjoint
      ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
        hregpos Vpos heq).cyclicCutRange iloc)
      ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
        hregpos Vpos heq).cyclicCutRange jloc) := by
    rw [← hiloc, ← hjloc]
    exact T.saddlePositiveSpatialSegments_disjoint hindex ρ s hρ hb hs hρrad
  have hsortSrc : ∀ i : Fin 3,
      (T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregpos Vpos heq).cyclicCutSourceLabel i.castSucc =
        (T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregpos Vpos heq).sortedLabel i.castSucc := by
    intro i
    simp only [SimpleClosedOrbitParam.CyclicMarking.cyclicCutSourceLabel,
      Fin.lastCases_castSucc]
  have hsortTgt : ∀ i : Fin 3,
      (T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregpos Vpos heq).cyclicCutTargetLabel i.castSucc =
        (T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregpos Vpos heq).sortedLabel i.succ := by
    intro i
    simp only [SimpleClosedOrbitParam.CyclicMarking.cyclicCutTargetLabel,
      Fin.lastCases_castSucc]
  have hsortSrcLast :
      (T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregpos Vpos heq).cyclicCutSourceLabel (Fin.last 3) =
        (T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregpos Vpos heq).sortedLabel (Fin.last 3) := by
    simp only [SimpleClosedOrbitParam.CyclicMarking.cyclicCutSourceLabel,
      Fin.lastCases_last]
  have hsortTgtLast :
      (T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregpos Vpos heq).cyclicCutTargetLabel (Fin.last 3) =
        (T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregpos Vpos heq).sortedLabel 0 := by
    simp only [SimpleClosedOrbitParam.CyclicMarking.cyclicCutTargetLabel,
      Fin.lastCases_last]
  have hcurveMark : ∀ i : Fin 4,
      (T.saddlePositiveBranchOrbitParam hindex .negative ρ s hρ hs hρrad
          hregpos Vpos).curve
        ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregpos Vpos heq).sortedMark i) =
      (T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregpos Vpos heq).point
        ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregpos Vpos heq).sortedLabel i) := fun i =>
    (T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
      hregpos Vpos heq).curve_mark _
  rcases (T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
    hregpos Vpos heq).exterior_pair_of_disjoint_cyclicCutRange hdisj with
    ⟨h0i, h0j, h2i, h2j⟩ | ⟨h1i, h1j, h3i, h3j⟩
  · have hlab : (saddleBranchPairOfFinFour
        ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregpos Vpos heq).cyclicCutSourceLabel ((0 : Fin 3).castSucc))).2 ≠
        (saddleBranchPairOfFinFour
          ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
            hregpos Vpos heq).cyclicCutSourceLabel
            ((2 : Fin 3).castSucc))).2 := by
      intro hEq
      have h1 := hlabelEq ((0 : Fin 3).castSucc) h0i h0j
      have h2 := hlabelEq ((2 : Fin 3).castSucc) h2i h2j
      refine saddleFourLabel_snd_not_constant
        (saddleBranchPairOfFinFour
          ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
            hregpos Vpos heq).cyclicCutSourceLabel ((0 : Fin 3).castSucc))).2
        ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregpos Vpos heq).sortedLabel ((0 : Fin 3).castSucc))
        ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregpos Vpos heq).sortedLabel ((0 : Fin 3).succ))
        ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregpos Vpos heq).sortedLabel ((2 : Fin 3).castSucc))
        ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregpos Vpos heq).sortedLabel ((2 : Fin 3).succ))
        (fun h => absurd ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s
          hρ hs hρrad hregpos Vpos heq).sortedLabel.injective h) (by decide))
        (fun h => absurd ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s
          hρ hs hρrad hregpos Vpos heq).sortedLabel.injective h) (by decide))
        (fun h => absurd ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s
          hρ hs hρrad hregpos Vpos heq).sortedLabel.injective h) (by decide))
        (fun h => absurd ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s
          hρ hs hρrad hregpos Vpos heq).sortedLabel.injective h) (by decide))
        (fun h => absurd ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s
          hρ hs hρrad hregpos Vpos heq).sortedLabel.injective h) (by decide))
        (fun h => absurd ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s
          hρ hs hρrad hregpos Vpos heq).sortedLabel.injective h) (by decide))
        ?_ ?_ ?_ ?_
      · rw [← hsortSrc (0 : Fin 3)]
      · rw [← hsortTgt (0 : Fin 3), ← h1]
      · rw [← hsortSrc (2 : Fin 3), ← hEq]
      · rw [← hsortTgt (2 : Fin 3), ← h2, ← hEq]
    obtain ⟨B, ra, rb, hrab, hrai, hraj, hrbi, hrbj, hB₁, hB₂⟩ :=
      horder ((0 : Fin 3).castSucc) ((2 : Fin 3).castSucc) h0i h0j h2i h2j
        (by decide)
        ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregpos Vpos heq).sortedMark ((0 : Fin 3).castSucc))
        ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregpos Vpos heq).sortedMark ((0 : Fin 3).succ))
        ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregpos Vpos heq).sortedMark ((2 : Fin 3).castSucc))
        ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregpos Vpos heq).sortedMark ((2 : Fin 3).succ))
        ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregpos Vpos heq).sortedMark_cut_conditions (0 : Fin 3)).1
        ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregpos Vpos heq).sortedMark_cut_conditions (0 : Fin 3)).2.1
        ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregpos Vpos heq).sortedMark_cut_conditions (0 : Fin 3)).2.2
        ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregpos Vpos heq).sortedMark_cut_conditions (2 : Fin 3)).1
        ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregpos Vpos heq).sortedMark_cut_conditions (2 : Fin 3)).2.1
        ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregpos Vpos heq).sortedMark_cut_conditions (2 : Fin 3)).2.2
        ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregpos Vpos heq).curve_convexComb_mem_cyclicCutRange (0 : Fin 3))
        ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregpos Vpos heq).curve_convexComb_mem_cyclicCutRange (2 : Fin 3))
        (by rw [hcurveMark, hsortSrc (0 : Fin 3)])
        (by rw [hcurveMark, hsortSrc (2 : Fin 3)])
        hlab
    exact ⟨B, iloc, jloc, ra, rb, hiloc, hjloc, hijloc, hrab, hrai, hraj,
      hrbi, hrbj, hB₁, hB₂⟩
  · have hlab : (saddleBranchPairOfFinFour
        ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregpos Vpos heq).cyclicCutSourceLabel ((1 : Fin 3).castSucc))).2 ≠
        (saddleBranchPairOfFinFour
          ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
            hregpos Vpos heq).cyclicCutSourceLabel (Fin.last 3))).2 := by
      intro hEq
      have h1 := hlabelEq ((1 : Fin 3).castSucc) h1i h1j
      have h2 := hlabelEq (Fin.last 3) h3i h3j
      refine saddleFourLabel_snd_not_constant
        (saddleBranchPairOfFinFour
          ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
            hregpos Vpos heq).cyclicCutSourceLabel ((1 : Fin 3).castSucc))).2
        ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregpos Vpos heq).sortedLabel ((1 : Fin 3).castSucc))
        ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregpos Vpos heq).sortedLabel ((1 : Fin 3).succ))
        ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregpos Vpos heq).sortedLabel (Fin.last 3))
        ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregpos Vpos heq).sortedLabel 0)
        (fun h => absurd ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s
          hρ hs hρrad hregpos Vpos heq).sortedLabel.injective h) (by decide))
        (fun h => absurd ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s
          hρ hs hρrad hregpos Vpos heq).sortedLabel.injective h) (by decide))
        (fun h => absurd ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s
          hρ hs hρrad hregpos Vpos heq).sortedLabel.injective h) (by decide))
        (fun h => absurd ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s
          hρ hs hρrad hregpos Vpos heq).sortedLabel.injective h) (by decide))
        (fun h => absurd ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s
          hρ hs hρrad hregpos Vpos heq).sortedLabel.injective h) (by decide))
        (fun h => absurd ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s
          hρ hs hρrad hregpos Vpos heq).sortedLabel.injective h) (by decide))
        ?_ ?_ ?_ ?_
      · rw [← hsortSrc (1 : Fin 3)]
      · rw [← hsortTgt (1 : Fin 3), ← h1]
      · rw [← hsortSrcLast, ← hEq]
      · rw [← hsortTgtLast, ← h2, ← hEq]
    obtain ⟨B, ra, rb, hrab, hrai, hraj, hrbi, hrbj, hB₁, hB₂⟩ :=
      horder ((1 : Fin 3).castSucc) (Fin.last 3) h1i h1j h3i h3j
        (by decide)
        ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregpos Vpos heq).sortedMark ((1 : Fin 3).castSucc))
        ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregpos Vpos heq).sortedMark ((1 : Fin 3).succ))
        ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregpos Vpos heq).sortedMark (Fin.last 3)) 1
        ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregpos Vpos heq).sortedMark_cut_conditions (1 : Fin 3)).1
        ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregpos Vpos heq).sortedMark_cut_conditions (1 : Fin 3)).2.1
        ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregpos Vpos heq).sortedMark_cut_conditions (1 : Fin 3)).2.2
        ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregpos Vpos heq).sortedMark_ne_one (Fin.last 3))
        (by
          rintro ⟨h, -⟩
          exact (T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs
            hρrad hregpos Vpos heq).sortedMark_last_ne_zero h)
        (by rintro ⟨-, h⟩; simp at h)
        ((T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregpos Vpos heq).curve_convexComb_mem_cyclicCutRange (1 : Fin 3))
        (fun q => (T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs
          hρrad hregpos Vpos heq).curve_convexComb_last_mem_cyclicCutRange q)
        (by rw [hcurveMark, hsortSrc (1 : Fin 3)])
        (by rw [hcurveMark, hsortSrcLast])
        hlab
    exact ⟨B, iloc, jloc, ra, rb, hiloc, hjloc, hijloc, hrab, hrai, hraj,
      hrbi, hrbj, hB₁, hB₂⟩

end StandardMorseEventAt.EmbeddedShrink

end Submission
