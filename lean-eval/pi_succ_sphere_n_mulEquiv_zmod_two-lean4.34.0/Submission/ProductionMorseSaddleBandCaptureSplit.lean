import Submission.ProductionMorseSaddleBandCaptureMerge

/-!
# The split-side band with both hits discharged

The mirror image of `ProductionMorseSaddleBandCaptureMerge`: on the split side
the band runs from the lower (before-in-time, after-in-band) slice, where the
two local branches share one orbit, up to the upper slice, where they lie on
the two distinct components.  The transverse label of a marked lower
chart-boundary end is its *first* coordinate, because
`saddleNegativeCommonOrbitCyclicMarking` marks the end `p` by
`M.saddleNegativeBoundaryEnd p.2 p.1`.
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

/-- **The split-side cut-and-hit band, from the endpoint capture alone.** -/
theorem exists_splitHitBand_of_endCapture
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
      tcoord x = tcoord center - s ^ 2 → eps / 2 ≤ dist x center →
      ∀ d : ℝ, |d| ≤ R.safeTime → tcoord (R.base.flow x d) = tcoord x + d)
    (hcap : ∀ p : SaddleBranch × SaddleBranch,
      eps / 2 + ((R.base.bound : ℝ)) * s ^ 2 ≤
        dist (M.saddleNegativeBoundaryEnd p.2 p.1 ρ s) center →
      spacePart (R.base.flow (M.saddleNegativeBoundaryEnd p.2 p.1 ρ s)
          (s ^ 2 - -(s ^ 2))) ∈
        ((T.saddlePositiveBranchOrbitIndex hindex p.1 ρ s hρ hs hρrad
          hregpos Vpos : Vpos.OrbitIndex) :
          Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hne : T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
        hregpos Vpos ≠
      T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
        hregpos Vpos)
    (heq : T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
        hregneg Vneg =
      T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
        hregneg Vneg) :
    ∃ B : SaddleChartHitBand M ρ eps (s ^ 2) (-(s ^ 2)) R hregpos hregneg
        Vpos Vneg
        (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregpos Vpos)
        (T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
          hregpos Vpos)
        (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregneg Vneg),
      ∃ iloc jloc r₁ r₂ : Fin 4,
        Set.range (T.saddleNegativeSpatialSegment .negative ρ s hρ hs hρrad) =
          (T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
            hregneg Vneg heq).cyclicCutRange iloc ∧
        Set.range (T.saddleNegativeSpatialSegment .positive ρ s hρ hs hρrad) =
          (T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
            hregneg Vneg heq).cyclicCutRange jloc ∧
        iloc ≠ jloc ∧ r₁ ≠ r₂ ∧
        r₁ ≠ iloc ∧ r₁ ≠ jloc ∧ r₂ ≠ iloc ∧ r₂ ≠ jloc ∧
        (∀ q : I, (T.saddleNegativeBranchOrbitParam hindex .negative ρ s hρ hs
            hρrad hregneg Vneg).curve (Set.Icc.convexComb B.cut₀ B.cut₁ q) ∈
          (T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
            hregneg Vneg heq).cyclicCutRange r₁) ∧
        (∀ q : I, (T.saddleNegativeBranchOrbitParam hindex .negative ρ s hρ hs
            hρrad hregneg Vneg).curve (Set.Icc.convexComb B.cut₂ B.cut₃ q) ∈
          (T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
            hregneg Vneg heq).cyclicCutRange r₂) := by
  classical
  have hρM : ρ < M.radius := hρrad.trans_le T.radius_le
  have hbound : (0 : ℝ) ≤ (R.base.bound : ℝ) := R.base.bound.coe_nonneg
  have habs : |s ^ 2| = s ^ 2 := abs_of_nonneg (sq_nonneg s)
  have habsn : |(-(s ^ 2) : ℝ)| = s ^ 2 := by rw [abs_neg, habs]
  obtain ⟨iloc, jloc, hijloc, hiloc, hjloc, hother⟩ :=
    T.saddleNegativeCommonOrbit_exists_uniformExteriorCuts hindex ρ s hρ hb hs
      hρrad hregneg Vneg heq
  have hcutFib : ∀ (r : Fin 4) (y : EuclideanSpace ℝ (Fin (n + 1))),
      y ∈ (T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
        hregneg Vneg heq).cyclicCutRange r →
      C.G (cobSpaceTime y (tcoord center - s ^ 2)) = 0 := by
    intro r y hy
    rw [← (T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
      hregneg Vneg heq).range_cyclicCutPath r] at hy
    obtain ⟨w, rfl⟩ := hy
    exact (T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
      hregneg Vneg heq).cyclicCutAmbientPath_fiber r w
  have hcutFar : ∀ (r : Fin 4), r ≠ iloc → r ≠ jloc →
      ∀ y : EuclideanSpace ℝ (Fin (n + 1)),
      y ∈ (T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
        hregneg Vneg heq).cyclicCutRange r →
      eps / 2 + ((R.base.bound : ℝ)) * s ^ 2 ≤
        dist (cobSpaceTime y (tcoord center - s ^ 2)) center := by
    intro r hri hrj y hy
    have h : eps ≤ dist (cobSpaceTime y (tcoord center - s ^ 2)) center := by
      refine le_dist_center_of_saddleChart_avoid (w := -(s ^ 2)) hindex hρM
        hcover (hcutFib r y hy) (by rw [tcoord_spaceTime]; ring) ?_
      intro u hquad hnorm hEq
      rw [spacePart_spaceTime] at hEq
      exact hother r hri hrj u hquad hnorm (hEq ▸ hy)
    linarith
  have hmarkAmb : ∀ l : Fin 4,
      cobSpaceTime ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs
          hρrad hregneg Vneg heq).point l) (tcoord center - s ^ 2) =
        M.saddleNegativeBoundaryEnd (saddleBranchPairOfFinFour l).2
          (saddleBranchPairOfFinFour l).1 ρ s := by
    intro l
    have hpt : (T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
        hregneg Vneg heq).point l =
        spacePart (M.saddleNegativeBoundaryEnd
          (saddleBranchPairOfFinFour l).2
          (saddleBranchPairOfFinFour l).1 ρ s) := rfl
    have htX : tcoord (M.saddleNegativeBoundaryEnd
        (saddleBranchPairOfFinFour l).2 (saddleBranchPairOfFinFour l).1 ρ s) =
        tcoord center - s ^ 2 :=
      M.saddleNegativeBoundaryEnd_time hindex _ _ hρ hs hρM
    rw [hpt, ← htX, spaceTime_spacePart]
  have hsrcMem : ∀ r : Fin 4,
      (T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregneg Vneg heq).point
        ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregneg Vneg heq).cyclicCutSourceLabel r) ∈
      (T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
        hregneg Vneg heq).cyclicCutRange r := by
    intro r
    rw [← (T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
      hregneg Vneg heq).range_cyclicCutPath r]
    exact ⟨0, ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
      hregneg Vneg heq).cyclicCutPath r).source⟩
  have htgtMem : ∀ r : Fin 4,
      (T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregneg Vneg heq).point
        ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregneg Vneg heq).cyclicCutTargetLabel r) ∈
      (T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
        hregneg Vneg heq).cyclicCutRange r := by
    intro r
    rw [← (T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
      hregneg Vneg heq).range_cyclicCutPath r]
    exact ⟨1, ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
      hregneg Vneg heq).cyclicCutPath r).target⟩
  have hlabelOrbit : ∀ (r : Fin 4), r ≠ iloc → r ≠ jloc → ∀ l : Fin 4,
      (T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
        hregneg Vneg heq).point l ∈
        (T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregneg Vneg heq).cyclicCutRange r →
      spacePart (R.base.flow
        (cobSpaceTime ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ
          hs hρrad hregneg Vneg heq).point l) (tcoord center - s ^ 2))
        (s ^ 2 - -(s ^ 2))) ∈
        ((T.saddlePositiveBranchOrbitIndex hindex
          (saddleBranchPairOfFinFour l).1 ρ s hρ hs hρrad hregpos Vpos :
          Vpos.OrbitIndex) : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    intro r hri hrj l hl
    have hfar := hcutFar r hri hrj _ hl
    rw [hmarkAmb l] at hfar ⊢
    exact hcap (saddleBranchPairOfFinFour l) hfar
  have hmemEq : ∀ {x y : EuclideanSpace ℝ (Fin (n + 1))}
      {S : Set (EuclideanSpace ℝ (Fin (n + 1)))}, x = y → y ∈ S → x ∈ S :=
    fun h hy => h ▸ hy
  have hlabelOrbit' : ∀ (r : Fin 4), r ≠ iloc → r ≠ jloc →
      ∀ (l : Fin 4) (e : SaddleBranch), (saddleBranchPairOfFinFour l).1 = e →
      (T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
        hregneg Vneg heq).point l ∈
        (T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregneg Vneg heq).cyclicCutRange r →
      spacePart (R.base.flow
        (cobSpaceTime ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ
          hs hρrad hregneg Vneg heq).point l) (tcoord center - s ^ 2))
        (s ^ 2 - -(s ^ 2))) ∈
        ((T.saddlePositiveBranchOrbitIndex hindex e ρ s hρ hs hρrad hregpos
          Vpos : Vpos.OrbitIndex) :
          Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    intro r hri hrj l e he hl
    subst he
    exact hlabelOrbit r hri hrj l hl
  have hlabelEq : ∀ (r : Fin 4), r ≠ iloc → r ≠ jloc →
      (saddleBranchPairOfFinFour
        ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregneg Vneg heq).cyclicCutSourceLabel r)).1 =
      (saddleBranchPairOfFinFour
        ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregneg Vneg heq).cyclicCutTargetLabel r)).1 := by
    intro r hri hrj
    by_contra hlab
    have hO := orbitIndex_eq_of_slabFlowFamily
      (R := R) (eps := eps) (dbefore := s ^ 2) (dafter := -(s ^ 2))
      (tbefore := tcoord center + s ^ 2)
      (tafter := tcoord center - s ^ 2)
      (hbefore := hregpos) (Vbefore := Vpos)
      ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
        hregneg Vneg heq).cyclicCutAmbientPath r).toContinuousMap
      (fun w => (T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs
        hρrad hregneg Vneg heq).cyclicCutAmbientPath_fiber r w)
      (fun w => by
        show tcoord (cobSpaceTime
          ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
            hregneg Vneg heq).cyclicCutPath r w)
          (tcoord center - s ^ 2)) = tcoord center - s ^ 2
        rw [tcoord_spaceTime])
      (fun w => by
        have h := hcutFar r hri hrj
          ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
            hregneg Vneg heq).cyclicCutPath r w)
          (by
            rw [← (T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs
              hρrad hregneg Vneg heq).range_cyclicCutPath r]
            exact ⟨w, rfl⟩)
        rw [habsn]
        exact h)
      hunit rfl (by ring) (by rw [habs]; exact hsafe)
      (by rw [habsn]; exact hsafe)
      (O := T.saddlePositiveBranchOrbitIndex hindex
        (saddleBranchPairOfFinFour
          ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
            hregneg Vneg heq).cyclicCutSourceLabel r)).1 ρ s hρ hs hρrad
        hregpos Vpos)
      (O' := T.saddlePositiveBranchOrbitIndex hindex
        (saddleBranchPairOfFinFour
          ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
            hregneg Vneg heq).cyclicCutTargetLabel r)).1 ρ s hρ hs hρrad
        hregpos Vpos)
      (w := 0) (w' := 1)
      (hmemEq
        (congrArg (fun z => spacePart (R.base.flow z (s ^ 2 - -(s ^ 2))))
          ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
            hregneg Vneg heq).cyclicCutAmbientPath r).source)
        (hlabelOrbit r hri hrj _ (hsrcMem r)))
      (hmemEq
        (congrArg (fun z => spacePart (R.base.flow z (s ^ 2 - -(s ^ 2))))
          ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
            hregneg Vneg heq).cyclicCutAmbientPath r).target)
        (hlabelOrbit r hri hrj _ (htgtMem r)))
    apply hne
    rcases hp : (saddleBranchPairOfFinFour
      ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
        hregneg Vneg heq).cyclicCutSourceLabel r)).1 with _ | _ <;>
      rcases hq : (saddleBranchPairOfFinFour
        ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregneg Vneg heq).cyclicCutTargetLabel r)).1 with _ | _ <;>
      rw [hp, hq] at hO hlab
    · exact absurd rfl hlab
    · exact hO.symm
    · exact hO
    · exact absurd rfl hlab
  have hassemble : ∀ (r₁ r₂ : Fin 4), r₁ ≠ iloc → r₁ ≠ jloc → r₂ ≠ iloc →
      r₂ ≠ jloc →
      ∀ c₀ c₁ c₂ c₃ : I, c₀ ≠ c₁ → ¬(c₀ = 0 ∧ c₁ = 1) → ¬(c₀ = 1 ∧ c₁ = 0) →
      c₂ ≠ c₃ → ¬(c₂ = 0 ∧ c₃ = 1) → ¬(c₂ = 1 ∧ c₃ = 0) →
      (∀ q : I, (T.saddleNegativeBranchOrbitParam hindex .negative ρ s hρ hs
          hρrad hregneg Vneg).curve (Set.Icc.convexComb c₀ c₁ q) ∈
        (T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregneg Vneg heq).cyclicCutRange r₁) →
      (∀ q : I, (T.saddleNegativeBranchOrbitParam hindex .negative ρ s hρ hs
          hρrad hregneg Vneg).curve (Set.Icc.convexComb c₂ c₃ q) ∈
        (T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregneg Vneg heq).cyclicCutRange r₂) →
      (T.saddleNegativeBranchOrbitParam hindex .negative ρ s hρ hs hρrad
          hregneg Vneg).curve c₀ =
        (T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
            hregneg Vneg heq).point
          ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
            hregneg Vneg heq).cyclicCutSourceLabel r₁) →
      (T.saddleNegativeBranchOrbitParam hindex .negative ρ s hρ hs hρrad
          hregneg Vneg).curve c₂ =
        (T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
            hregneg Vneg heq).point
          ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
            hregneg Vneg heq).cyclicCutSourceLabel r₂) →
      (saddleBranchPairOfFinFour
        ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregneg Vneg heq).cyclicCutSourceLabel r₁)).1 =
          SaddleBranch.negative →
      (saddleBranchPairOfFinFour
        ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregneg Vneg heq).cyclicCutSourceLabel r₂)).1 =
          SaddleBranch.positive →
      ∃ B : SaddleChartHitBand M ρ eps (s ^ 2) (-(s ^ 2)) R hregpos hregneg
          Vpos Vneg
          (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
            hregpos Vpos)
          (T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
            hregpos Vpos)
          (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
            hregneg Vneg),
        (∀ q : I, (T.saddleNegativeBranchOrbitParam hindex .negative ρ s hρ hs
            hρrad hregneg Vneg).curve (Set.Icc.convexComb B.cut₀ B.cut₁ q) ∈
          (T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
            hregneg Vneg heq).cyclicCutRange r₁) ∧
        (∀ q : I, (T.saddleNegativeBranchOrbitParam hindex .negative ρ s hρ hs
            hρrad hregneg Vneg).curve (Set.Icc.convexComb B.cut₂ B.cut₃ q) ∈
          (T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
            hregneg Vneg heq).cyclicCutRange r₂) := by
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
      htbefore := rfl
      htafter := by ring
      hdbefore := by rw [habs]; exact hsafe
      hdafter := by rw [habsn]; exact hsafe
      hcover := hcover
      hflow := by rw [habsn]; exact hflowlt
      hunit := hunit }, hin₁, hin₂⟩
    · refine ⟨0, ?_⟩
      have hval : transportedSubarc R
          (Vneg.intrinsicSimpleClosedOrbitParam
            (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
              hregneg Vneg)) c₀ c₁ (s ^ 2 - -(s ^ 2)) 0 =
          spacePart (R.base.flow
            (cobSpaceTime ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s
              hρ hs hρrad hregneg Vneg heq).point
              ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
                hregneg Vneg heq).cyclicCutSourceLabel r₁))
              (tcoord center - s ^ 2)) (s ^ 2 - -(s ^ 2))) := by
        have happly : transportedSubarc R
            (Vneg.intrinsicSimpleClosedOrbitParam
              (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
                hregneg Vneg)) c₀ c₁ (s ^ 2 - -(s ^ 2)) 0 =
            spacePart (R.base.flow (cobSpaceTime
              ((T.saddleNegativeBranchOrbitParam hindex .negative ρ s hρ hs
                hρrad hregneg Vneg).curve (Set.Icc.convexComb c₀ c₁ 0))
              (tcoord center - s ^ 2)) (s ^ 2 - -(s ^ 2))) := rfl
        rw [happly, Set.Icc.convexComb_zero]
        exact congrArg (fun y => spacePart (R.base.flow
          (cobSpaceTime y (tcoord center - s ^ 2)) (s ^ 2 - -(s ^ 2)))) hp₀
      exact hmemEq hval
        (hlabelOrbit' r₁ hr₁i hr₁j _ SaddleBranch.negative he₁ (hsrcMem r₁))
    · refine ⟨0, ?_⟩
      have hval : transportedSubarc R
          (Vneg.intrinsicSimpleClosedOrbitParam
            (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
              hregneg Vneg)) c₂ c₃ (s ^ 2 - -(s ^ 2)) 0 =
          spacePart (R.base.flow
            (cobSpaceTime ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s
              hρ hs hρrad hregneg Vneg heq).point
              ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
                hregneg Vneg heq).cyclicCutSourceLabel r₂))
              (tcoord center - s ^ 2)) (s ^ 2 - -(s ^ 2))) := by
        have happly : transportedSubarc R
            (Vneg.intrinsicSimpleClosedOrbitParam
              (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
                hregneg Vneg)) c₂ c₃ (s ^ 2 - -(s ^ 2)) 0 =
            spacePart (R.base.flow (cobSpaceTime
              ((T.saddleNegativeBranchOrbitParam hindex .negative ρ s hρ hs
                hρrad hregneg Vneg).curve (Set.Icc.convexComb c₂ c₃ 0))
              (tcoord center - s ^ 2)) (s ^ 2 - -(s ^ 2))) := rfl
        rw [happly, Set.Icc.convexComb_zero]
        exact congrArg (fun y => spacePart (R.base.flow
          (cobSpaceTime y (tcoord center - s ^ 2)) (s ^ 2 - -(s ^ 2)))) hp₂
      exact hmemEq hval
        (hlabelOrbit' r₂ hr₂i hr₂j _ SaddleBranch.positive he₂ (hsrcMem r₂))
  have horder : ∀ (r₁ r₂ : Fin 4), r₁ ≠ iloc → r₁ ≠ jloc → r₂ ≠ iloc →
      r₂ ≠ jloc → r₁ ≠ r₂ →
      ∀ c₀ c₁ c₂ c₃ : I, c₀ ≠ c₁ → ¬(c₀ = 0 ∧ c₁ = 1) → ¬(c₀ = 1 ∧ c₁ = 0) →
      c₂ ≠ c₃ → ¬(c₂ = 0 ∧ c₃ = 1) → ¬(c₂ = 1 ∧ c₃ = 0) →
      (∀ q : I, (T.saddleNegativeBranchOrbitParam hindex .negative ρ s hρ hs
          hρrad hregneg Vneg).curve (Set.Icc.convexComb c₀ c₁ q) ∈
        (T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregneg Vneg heq).cyclicCutRange r₁) →
      (∀ q : I, (T.saddleNegativeBranchOrbitParam hindex .negative ρ s hρ hs
          hρrad hregneg Vneg).curve (Set.Icc.convexComb c₂ c₃ q) ∈
        (T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregneg Vneg heq).cyclicCutRange r₂) →
      (T.saddleNegativeBranchOrbitParam hindex .negative ρ s hρ hs hρrad
          hregneg Vneg).curve c₀ =
        (T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
            hregneg Vneg heq).point
          ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
            hregneg Vneg heq).cyclicCutSourceLabel r₁) →
      (T.saddleNegativeBranchOrbitParam hindex .negative ρ s hρ hs hρrad
          hregneg Vneg).curve c₂ =
        (T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
            hregneg Vneg heq).point
          ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
            hregneg Vneg heq).cyclicCutSourceLabel r₂) →
      (saddleBranchPairOfFinFour
        ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregneg Vneg heq).cyclicCutSourceLabel r₁)).1 ≠
      (saddleBranchPairOfFinFour
        ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregneg Vneg heq).cyclicCutSourceLabel r₂)).1 →
      ∃ B : SaddleChartHitBand M ρ eps (s ^ 2) (-(s ^ 2)) R hregpos hregneg
          Vpos Vneg
          (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
            hregpos Vpos)
          (T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
            hregpos Vpos)
          (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
            hregneg Vneg),
        ∃ ra rb : Fin 4, ra ≠ rb ∧ ra ≠ iloc ∧ ra ≠ jloc ∧ rb ≠ iloc ∧
          rb ≠ jloc ∧
          (∀ q : I, (T.saddleNegativeBranchOrbitParam hindex .negative ρ s hρ
              hs hρrad hregneg Vneg).curve
              (Set.Icc.convexComb B.cut₀ B.cut₁ q) ∈
            (T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
              hregneg Vneg heq).cyclicCutRange ra) ∧
          (∀ q : I, (T.saddleNegativeBranchOrbitParam hindex .negative ρ s hρ
              hs hρrad hregneg Vneg).curve
              (Set.Icc.convexComb B.cut₂ B.cut₃ q) ∈
            (T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
              hregneg Vneg heq).cyclicCutRange rb) := by
    intro r₁ r₂ hr₁i hr₁j hr₂i hr₂j hr c₀ c₁ c₂ c₃ hc01 hc01a hc01b hc23
      hc23a hc23b hin₁ hin₂ hp₀ hp₂ hlab
    rcases hx : (saddleBranchPairOfFinFour
      ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
        hregneg Vneg heq).cyclicCutSourceLabel r₁)).1 with _ | _
    · have hy : (saddleBranchPairOfFinFour
          ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
            hregneg Vneg heq).cyclicCutSourceLabel r₂)).1 =
          SaddleBranch.negative := by
        rcases hz : (saddleBranchPairOfFinFour
          ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
            hregneg Vneg heq).cyclicCutSourceLabel r₂)).1 with _ | _
        · exact absurd (hx.trans hz.symm) hlab
        · rfl
      obtain ⟨B, hB₁, hB₂⟩ := hassemble r₂ r₁ hr₂i hr₂j hr₁i hr₁j
        c₂ c₃ c₀ c₁ hc23 hc23a hc23b hc01 hc01a hc01b hin₂ hin₁ hp₂ hp₀ hy hx
      exact ⟨B, r₂, r₁, Ne.symm hr, hr₂i, hr₂j, hr₁i, hr₁j, hB₁, hB₂⟩
    · have hy : (saddleBranchPairOfFinFour
          ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
            hregneg Vneg heq).cyclicCutSourceLabel r₂)).1 =
          SaddleBranch.positive := by
        rcases hz : (saddleBranchPairOfFinFour
          ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
            hregneg Vneg heq).cyclicCutSourceLabel r₂)).1 with _ | _
        · rfl
        · exact absurd (hx.trans hz.symm) hlab
      obtain ⟨B, hB₁, hB₂⟩ := hassemble r₁ r₂ hr₁i hr₁j hr₂i hr₂j
        c₀ c₁ c₂ c₃ hc01 hc01a hc01b hc23 hc23a hc23b hin₁ hin₂ hp₀ hp₂ hx hy
      exact ⟨B, r₁, r₂, hr, hr₁i, hr₁j, hr₂i, hr₂j, hB₁, hB₂⟩
  have hdisj : Disjoint
      ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
        hregneg Vneg heq).cyclicCutRange iloc)
      ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
        hregneg Vneg heq).cyclicCutRange jloc) := by
    rw [← hiloc, ← hjloc]
    exact T.saddleNegativeSpatialSegments_disjoint hindex ρ s hρ hb hs hρrad
  have hsortSrc : ∀ i : Fin 3,
      (T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregneg Vneg heq).cyclicCutSourceLabel i.castSucc =
        (T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregneg Vneg heq).sortedLabel i.castSucc := by
    intro i
    simp only [SimpleClosedOrbitParam.CyclicMarking.cyclicCutSourceLabel,
      Fin.lastCases_castSucc]
  have hsortTgt : ∀ i : Fin 3,
      (T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregneg Vneg heq).cyclicCutTargetLabel i.castSucc =
        (T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregneg Vneg heq).sortedLabel i.succ := by
    intro i
    simp only [SimpleClosedOrbitParam.CyclicMarking.cyclicCutTargetLabel,
      Fin.lastCases_castSucc]
  have hsortSrcLast :
      (T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregneg Vneg heq).cyclicCutSourceLabel (Fin.last 3) =
        (T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregneg Vneg heq).sortedLabel (Fin.last 3) := by
    simp only [SimpleClosedOrbitParam.CyclicMarking.cyclicCutSourceLabel,
      Fin.lastCases_last]
  have hsortTgtLast :
      (T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregneg Vneg heq).cyclicCutTargetLabel (Fin.last 3) =
        (T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregneg Vneg heq).sortedLabel 0 := by
    simp only [SimpleClosedOrbitParam.CyclicMarking.cyclicCutTargetLabel,
      Fin.lastCases_last]
  have hcurveMark : ∀ i : Fin 4,
      (T.saddleNegativeBranchOrbitParam hindex .negative ρ s hρ hs hρrad
          hregneg Vneg).curve
        ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregneg Vneg heq).sortedMark i) =
      (T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregneg Vneg heq).point
        ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregneg Vneg heq).sortedLabel i) := fun i =>
    (T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
      hregneg Vneg heq).curve_mark _
  rcases (T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
    hregneg Vneg heq).exterior_pair_of_disjoint_cyclicCutRange hdisj with
    ⟨h0i, h0j, h2i, h2j⟩ | ⟨h1i, h1j, h3i, h3j⟩
  · have hlab : (saddleBranchPairOfFinFour
        ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregneg Vneg heq).cyclicCutSourceLabel ((0 : Fin 3).castSucc))).1 ≠
        (saddleBranchPairOfFinFour
          ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
            hregneg Vneg heq).cyclicCutSourceLabel
            ((2 : Fin 3).castSucc))).1 := by
      intro hEq
      have h1 := hlabelEq ((0 : Fin 3).castSucc) h0i h0j
      have h2 := hlabelEq ((2 : Fin 3).castSucc) h2i h2j
      refine saddleFourLabel_fst_not_constant
        (saddleBranchPairOfFinFour
          ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
            hregneg Vneg heq).cyclicCutSourceLabel ((0 : Fin 3).castSucc))).1
        ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregneg Vneg heq).sortedLabel ((0 : Fin 3).castSucc))
        ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregneg Vneg heq).sortedLabel ((0 : Fin 3).succ))
        ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregneg Vneg heq).sortedLabel ((2 : Fin 3).castSucc))
        ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregneg Vneg heq).sortedLabel ((2 : Fin 3).succ))
        (fun h => absurd ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s
          hρ hs hρrad hregneg Vneg heq).sortedLabel.injective h) (by decide))
        (fun h => absurd ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s
          hρ hs hρrad hregneg Vneg heq).sortedLabel.injective h) (by decide))
        (fun h => absurd ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s
          hρ hs hρrad hregneg Vneg heq).sortedLabel.injective h) (by decide))
        (fun h => absurd ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s
          hρ hs hρrad hregneg Vneg heq).sortedLabel.injective h) (by decide))
        (fun h => absurd ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s
          hρ hs hρrad hregneg Vneg heq).sortedLabel.injective h) (by decide))
        (fun h => absurd ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s
          hρ hs hρrad hregneg Vneg heq).sortedLabel.injective h) (by decide))
        ?_ ?_ ?_ ?_
      · rw [← hsortSrc (0 : Fin 3)]
      · rw [← hsortTgt (0 : Fin 3), ← h1]
      · rw [← hsortSrc (2 : Fin 3), ← hEq]
      · rw [← hsortTgt (2 : Fin 3), ← h2, ← hEq]
    obtain ⟨B, ra, rb, hrab, hrai, hraj, hrbi, hrbj, hB₁, hB₂⟩ :=
      horder ((0 : Fin 3).castSucc) ((2 : Fin 3).castSucc) h0i h0j h2i h2j
        (by decide)
        ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregneg Vneg heq).sortedMark ((0 : Fin 3).castSucc))
        ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregneg Vneg heq).sortedMark ((0 : Fin 3).succ))
        ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregneg Vneg heq).sortedMark ((2 : Fin 3).castSucc))
        ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregneg Vneg heq).sortedMark ((2 : Fin 3).succ))
        ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregneg Vneg heq).sortedMark_cut_conditions (0 : Fin 3)).1
        ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregneg Vneg heq).sortedMark_cut_conditions (0 : Fin 3)).2.1
        ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregneg Vneg heq).sortedMark_cut_conditions (0 : Fin 3)).2.2
        ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregneg Vneg heq).sortedMark_cut_conditions (2 : Fin 3)).1
        ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregneg Vneg heq).sortedMark_cut_conditions (2 : Fin 3)).2.1
        ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregneg Vneg heq).sortedMark_cut_conditions (2 : Fin 3)).2.2
        ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregneg Vneg heq).curve_convexComb_mem_cyclicCutRange (0 : Fin 3))
        ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregneg Vneg heq).curve_convexComb_mem_cyclicCutRange (2 : Fin 3))
        (by rw [hcurveMark, hsortSrc (0 : Fin 3)])
        (by rw [hcurveMark, hsortSrc (2 : Fin 3)])
        hlab
    exact ⟨B, iloc, jloc, ra, rb, hiloc, hjloc, hijloc, hrab, hrai, hraj,
      hrbi, hrbj, hB₁, hB₂⟩
  · have hlab : (saddleBranchPairOfFinFour
        ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregneg Vneg heq).cyclicCutSourceLabel ((1 : Fin 3).castSucc))).1 ≠
        (saddleBranchPairOfFinFour
          ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
            hregneg Vneg heq).cyclicCutSourceLabel (Fin.last 3))).1 := by
      intro hEq
      have h1 := hlabelEq ((1 : Fin 3).castSucc) h1i h1j
      have h2 := hlabelEq (Fin.last 3) h3i h3j
      refine saddleFourLabel_fst_not_constant
        (saddleBranchPairOfFinFour
          ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
            hregneg Vneg heq).cyclicCutSourceLabel ((1 : Fin 3).castSucc))).1
        ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregneg Vneg heq).sortedLabel ((1 : Fin 3).castSucc))
        ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregneg Vneg heq).sortedLabel ((1 : Fin 3).succ))
        ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregneg Vneg heq).sortedLabel (Fin.last 3))
        ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregneg Vneg heq).sortedLabel 0)
        (fun h => absurd ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s
          hρ hs hρrad hregneg Vneg heq).sortedLabel.injective h) (by decide))
        (fun h => absurd ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s
          hρ hs hρrad hregneg Vneg heq).sortedLabel.injective h) (by decide))
        (fun h => absurd ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s
          hρ hs hρrad hregneg Vneg heq).sortedLabel.injective h) (by decide))
        (fun h => absurd ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s
          hρ hs hρrad hregneg Vneg heq).sortedLabel.injective h) (by decide))
        (fun h => absurd ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s
          hρ hs hρrad hregneg Vneg heq).sortedLabel.injective h) (by decide))
        (fun h => absurd ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s
          hρ hs hρrad hregneg Vneg heq).sortedLabel.injective h) (by decide))
        ?_ ?_ ?_ ?_
      · rw [← hsortSrc (1 : Fin 3)]
      · rw [← hsortTgt (1 : Fin 3), ← h1]
      · rw [← hsortSrcLast, ← hEq]
      · rw [← hsortTgtLast, ← h2, ← hEq]
    obtain ⟨B, ra, rb, hrab, hrai, hraj, hrbi, hrbj, hB₁, hB₂⟩ :=
      horder ((1 : Fin 3).castSucc) (Fin.last 3) h1i h1j h3i h3j
        (by decide)
        ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregneg Vneg heq).sortedMark ((1 : Fin 3).castSucc))
        ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregneg Vneg heq).sortedMark ((1 : Fin 3).succ))
        ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregneg Vneg heq).sortedMark (Fin.last 3)) 1
        ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregneg Vneg heq).sortedMark_cut_conditions (1 : Fin 3)).1
        ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregneg Vneg heq).sortedMark_cut_conditions (1 : Fin 3)).2.1
        ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregneg Vneg heq).sortedMark_cut_conditions (1 : Fin 3)).2.2
        ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregneg Vneg heq).sortedMark_ne_one (Fin.last 3))
        (by
          rintro ⟨h, -⟩
          exact (T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs
            hρrad hregneg Vneg heq).sortedMark_last_ne_zero h)
        (by rintro ⟨-, h⟩; simp at h)
        ((T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
          hregneg Vneg heq).curve_convexComb_mem_cyclicCutRange (1 : Fin 3))
        (fun q => (T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs
          hρrad hregneg Vneg heq).curve_convexComb_last_mem_cyclicCutRange q)
        (by rw [hcurveMark, hsortSrc (1 : Fin 3)])
        (by rw [hcurveMark, hsortSrcLast])
        hlab
    exact ⟨B, iloc, jloc, ra, rb, hiloc, hjloc, hijloc, hrab, hrai, hraj,
      hrbi, hrbj, hB₁, hB₂⟩

end StandardMorseEventAt.EmbeddedShrink

end Submission
