import Submission.ProductionMorseSaddleBeforeArcSegments

/-!
# The pinned band with its two before cut parameters exposed

`ProductionMorseSaddleRebasedBand` / `…RebasedSplitBand` build their band with
`SaddleFlowBandMarking.ofAfterArcsFreeBefore`, which *constructs* the two before
parametrizations out of the two transported after exterior cuts by
`TamedField.arcClosedOrbitParam`, with the four before cut parameters

```
before₁Cut₀ = before₂Cut₀ = 0,   before₁Cut₁ = before₂Cut₁ = halfI
```

Those four identities are true by `rfl`, but they are *hidden* behind the
existential quantifier of `exists_rebasedMergeBandMarking` /
`exists_rebasedSplitBandMarking`, so no consumer of those theorems can use
them.  This file re-proves the two constructions — the proofs are verbatim
those of `ProductionMorseSaddleRebasedBand` and `…RebasedSplitBand`, with the
four identities appended to the conclusion — and repackages them as

`exists_rebasedMergeBand_pinned` / `exists_rebasedSplitBand_pinned`,

whose conclusion is the full `Rebased*BandProvenance` **together with**
`SaddleBandBeforeCutsPinned`.

## Why this matters

With the cuts exposed, the two before complementary arcs `bandArc₁ F`,
`bandArc₅ F` of the band become explicit:

* `Set.Icc.convexComb F.before₁Cut₀ F.before₁Cut₁ = Set.Icc.convexComb 0 halfI`
  is `halfPoint`, so `F.before₁Param.curve ∘ halfPoint` is *exactly* the
  transported exterior cut `psi₁` (`arcClosedOrbitParam_curve_convexComb`);
* the second half of the before wrap is `Set.Icc.convexComb 0 F.before₁Cut₀ =
  Set.Icc.convexComb 0 0`, i.e. the single point `F.before₁Param.curve 0 =
  psi₁ 0`;
* the first half of the before wrap is
  `Set.Icc.convexComb F.before₁Cut₁ 1 = Set.Icc.convexComb halfI 1`, the
  **closing half** of the once-around parametrization — the complement of
  `psi₁` in the orbit.

So `SaddleBandBeforeArcsInRange` for this band is precisely the covering
statement

> the transported exterior cut covers all of its before component outside the
> chart:
> `(O₁ : Set _) \ Set.range (saddleNegativeSpatialSegment e₁ ρ s) ⊆
>    Set.range psi₁`

(`ProductionMorseSaddleBeforeArcCovering` performs that reduction).
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

noncomputable section

open Set Function Metric Filter
open scoped Topology unitInterval

namespace Submission

/-! ## The pinned before cut parameters -/

section Pinned

variable {n : ℕ} {C : LevelCobordismData n}
variable {K : Set (EuclideanSpace ℝ (Fin (n + 2)))}
variable {R : CompactTimeTamedField C K} {tbefore tafter : ℝ}
variable {hbefore : sliceRegular C.G tbefore}
variable {hafter : sliceRegular C.G tafter}
variable {Vbefore : TamedField (SlabTamedField.sliceFLSAt C tbefore hbefore)}
variable {Vafter : TamedField (SlabTamedField.sliceFLSAt C tafter hafter)}
variable {O₁ O₂ : Vbefore.OrbitIndex} {Ohat : Vafter.OrbitIndex}

/-- **The four before cut parameters of a band built by
`ofAfterArcsFreeBefore`.** -/
def SaddleBandBeforeCutsPinned
    (F : SaddleFlowBandMarking R hbefore hafter Vbefore Vafter O₁ O₂ Ohat) :
    Prop :=
  F.before₁Cut₀ = 0 ∧ F.before₁Cut₁ = halfI ∧
    F.before₂Cut₀ = 0 ∧ F.before₂Cut₁ = halfI

end Pinned

namespace StandardMorseEventAt.EmbeddedShrink

variable {n : ℕ} {C : FramedLevelCobordism n}
variable {center : EuclideanSpace ℝ (Fin (n + 2))}
variable {M : StandardMorseEventAt (n := n) C center}

/-- **The pinned merge-side band, from an abstract rebased marking.**

`P` is any once-around parametrization of the common after orbit and `A` any
four-mark cyclic marking on it by the four chart-boundary ends, whose smallest
sorted mark is `0` and whose cuts `0` and `2` are the two local branch
segments.  `ProductionMorseSaddleRebasedAfterParam` supplies exactly such a
pair. -/
theorem exists_rebasedMergeBandMarking_of_marking_pinned
    (T : M.EmbeddedShrink) (hindex : M.index = .saddle)
    {ρ eps s : ℝ} (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2)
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
    (P : SimpleClosedOrbitParam (T.saddlePositiveSlice s hregpos) Vpos)
    (A : P.CyclicMarking 3)
    (hpoint : ∀ l : Fin 4, A.point l =
      spacePart (M.saddlePositiveBoundaryEnd (saddleBranchPairOfFinFour l).1
        (saddleBranchPairOfFinFour l).2 ρ s))
    (hsort0 : A.sortedMark 0 = 0)
    (hcut0 : A.cyclicCutRange 0 =
      Set.range (T.saddlePositiveSpatialSegment .negative ρ s hρ hs hρrad))
    (hcut2 : A.cyclicCutRange 2 =
      Set.range (T.saddlePositiveSpatialSegment .positive ρ s hρ hs hρrad))
    (hother : ∀ r : Fin 4, r ≠ 0 → r ≠ 2 → ∀ u : EuclideanSpace ℝ (Fin 2),
      morseQuadratic .saddle (u 0, u 1) = s ^ 2 → ‖u‖ < ρ →
      spacePart (M.param u) ∉ A.cyclicCutRange r)
    (hafterOrbit : Vpos.orbitPoint
      (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
        hregpos Vpos) ∈ Vpos.orbit P.p) :
    ∃ e₁ e₂ : SaddleBranch, e₁ ≠ e₂ ∧
      ∃ F : SaddleFlowBandMarking R hregneg hregpos Vneg Vpos
          (T.saddleNegativeBranchOrbitIndex hindex e₁ ρ s hρ hs hρrad
            hregneg Vneg)
          (T.saddleNegativeBranchOrbitIndex hindex e₂ ρ s hρ hs hρrad
            hregneg Vneg)
          (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
            hregpos Vpos),
        F.dbefore = -(s ^ 2) ∧ F.dafter = s ^ 2 ∧ F.afterCut₃ = 1 ∧
        F.afterParam = P ∧
        (∀ q : I, F.afterParam.curve
            (Set.Icc.convexComb F.afterCut₁ F.afterCut₂ q) ∈
          Set.range (T.saddlePositiveSpatialSegment .positive ρ s hρ hs
            hρrad)) ∧
        (∀ q : I, F.afterParam.curve
            (Set.Icc.convexComb (0 : I) F.afterCut₀ q) ∈
          Set.range (T.saddlePositiveSpatialSegment .negative ρ s hρ hs
            hρrad)) ∧
        F.afterParam.curve 1 ∈
          Set.range (T.saddlePositiveSpatialSegment .negative ρ s hρ hs
            hρrad) ∧
        (∃ p : SaddleBranch × SaddleBranch, F.coreArc₁ 0 =
          R.base.flow (M.saddlePositiveBoundaryEnd p.1 p.2 ρ s) (-(s ^ 2))) ∧
        (∃ p : SaddleBranch × SaddleBranch, F.coreArc₁ 1 =
          R.base.flow (M.saddlePositiveBoundaryEnd p.1 p.2 ρ s) (-(s ^ 2))) ∧
        (∃ p : SaddleBranch × SaddleBranch, F.coreArc₂ 0 =
          R.base.flow (M.saddlePositiveBoundaryEnd p.1 p.2 ρ s) (-(s ^ 2))) ∧
        (∃ p : SaddleBranch × SaddleBranch, F.coreArc₂ 1 =
          R.base.flow (M.saddlePositiveBoundaryEnd p.1 p.2 ρ s)
            (-(s ^ 2))) ∧
        F.before₁Cut₀ = 0 ∧ F.before₁Cut₁ = halfI ∧
        F.before₂Cut₀ = 0 ∧ F.before₂Cut₁ = halfI := by
  classical
  have hρM : ρ < M.radius := hρrad.trans_le T.radius_le
  have habs : |s ^ 2| = s ^ 2 := abs_of_nonneg (sq_nonneg s)
  have habsn : |(-(s ^ 2) : ℝ)| = s ^ 2 := by rw [abs_neg, habs]
  -- index bookkeeping
  have e1c : ((1 : Fin 3).castSucc) = (1 : Fin 4) := by decide
  have e1s : ((1 : Fin 3).succ) = (2 : Fin 4) := by decide
  have e2c : ((2 : Fin 3).castSucc) = (2 : Fin 4) := by decide
  have e2s : ((2 : Fin 3).succ) = (3 : Fin 4) := by decide
  have e0c : ((0 : Fin 3).castSucc) = (0 : Fin 4) := by decide
  have e0s : ((0 : Fin 3).succ) = (1 : Fin 4) := by decide
  have elast : (Fin.last 3) = (3 : Fin 4) := by decide
  -- every point of a cut lies on the after level
  have hcutFib : ∀ (r : Fin 4) (y : EuclideanSpace ℝ (Fin (n + 1))),
      y ∈ A.cyclicCutRange r →
      C.G (cobSpaceTime y (tcoord center + s ^ 2)) = 0 := by
    intro r y hy
    rw [← A.range_cyclicCutPath r] at hy
    obtain ⟨w, rfl⟩ := hy
    exact A.cyclicCutAmbientPath_fiber r w
  -- every point of an exterior cut is far from the centre
  have hcutFar : ∀ (r : Fin 4), r ≠ 0 → r ≠ 2 →
      ∀ y : EuclideanSpace ℝ (Fin (n + 1)), y ∈ A.cyclicCutRange r →
      eps / 2 + ((R.base.bound : ℝ)) * s ^ 2 ≤
        dist (cobSpaceTime y (tcoord center + s ^ 2)) center := by
    intro r hr0 hr2 y hy
    have h : eps ≤ dist (cobSpaceTime y (tcoord center + s ^ 2)) center := by
      refine le_dist_center_of_saddleChart_avoid hindex hρM hcover
        (hcutFib r y hy) (by rw [tcoord_spaceTime]) ?_
      intro u hquad hnorm hEq
      rw [spacePart_spaceTime] at hEq
      exact hother r hr0 hr2 u hquad hnorm (hEq ▸ hy)
    linarith
  -- the marks as ambient chart-boundary ends
  have hmarkAmb : ∀ l : Fin 4,
      cobSpaceTime (A.point l) (tcoord center + s ^ 2) =
        M.saddlePositiveBoundaryEnd (saddleBranchPairOfFinFour l).1
          (saddleBranchPairOfFinFour l).2 ρ s := by
    intro l
    have htX : tcoord (M.saddlePositiveBoundaryEnd
        (saddleBranchPairOfFinFour l).1 (saddleBranchPairOfFinFour l).2 ρ s) =
        tcoord center + s ^ 2 :=
      M.saddlePositiveBoundaryEnd_time hindex _ _ hρ hs hρM
    rw [hpoint l, ← htX, spaceTime_spacePart]
  -- the flowed mark lies on the branch component of its transverse label
  have hlabelOrbit : ∀ (r : Fin 4), r ≠ 0 → r ≠ 2 → ∀ l : Fin 4,
      A.point l ∈ A.cyclicCutRange r →
      spacePart (R.base.flow
        (cobSpaceTime (A.point l) (tcoord center + s ^ 2))
        (-(s ^ 2) - s ^ 2)) ∈
        ((T.saddleNegativeBranchOrbitIndex hindex
          (saddleBranchPairOfFinFour l).2 ρ s hρ hs hρrad hregneg Vneg :
          Vneg.OrbitIndex) : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    intro r hr0 hr2 l hl
    have hfar := hcutFar r hr0 hr2 _ hl
    rw [hmarkAmb l] at hfar ⊢
    exact hcap (saddleBranchPairOfFinFour l) hfar
  have hmemEq : ∀ {x y : EuclideanSpace ℝ (Fin (n + 1))}
      {S : Set (EuclideanSpace ℝ (Fin (n + 1)))}, x = y → y ∈ S → x ∈ S :=
    fun h hy => h ▸ hy
  -- the two endpoint labels of an exterior cut have equal transverse sign
  have hlabelEq : ∀ (r : Fin 4), r ≠ 0 → r ≠ 2 →
      (saddleBranchPairOfFinFour (A.cyclicCutSourceLabel r)).2 =
      (saddleBranchPairOfFinFour (A.cyclicCutTargetLabel r)).2 := by
    intro r hr0 hr2
    by_contra hlab
    have hsrcMem : A.point (A.cyclicCutSourceLabel r) ∈ A.cyclicCutRange r := by
      rw [← A.range_cyclicCutPath r]
      exact ⟨0, (A.cyclicCutPath r).source⟩
    have htgtMem : A.point (A.cyclicCutTargetLabel r) ∈ A.cyclicCutRange r := by
      rw [← A.range_cyclicCutPath r]
      exact ⟨1, (A.cyclicCutPath r).target⟩
    have hO := orbitIndex_eq_of_slabFlowFamily
      (R := R) (eps := eps) (dbefore := -(s ^ 2)) (dafter := s ^ 2)
      (tbefore := tcoord center - s ^ 2)
      (tafter := tcoord center + s ^ 2)
      (hbefore := hregneg) (Vbefore := Vneg)
      (A.cyclicCutAmbientPath r).toContinuousMap
      (fun w => A.cyclicCutAmbientPath_fiber r w)
      (fun w => by
        show tcoord (cobSpaceTime (A.cyclicCutPath r w)
          (tcoord center + s ^ 2)) = tcoord center + s ^ 2
        rw [tcoord_spaceTime])
      (fun w => by
        have h := hcutFar r hr0 hr2 (A.cyclicCutPath r w)
          (by rw [← A.range_cyclicCutPath r]; exact ⟨w, rfl⟩)
        rw [habs]
        exact h)
      hunit (by ring) rfl (by rw [habsn]; exact hsafe)
      (by rw [habs]; exact hsafe)
      (O := T.saddleNegativeBranchOrbitIndex hindex
        (saddleBranchPairOfFinFour (A.cyclicCutSourceLabel r)).2 ρ s hρ hs
        hρrad hregneg Vneg)
      (O' := T.saddleNegativeBranchOrbitIndex hindex
        (saddleBranchPairOfFinFour (A.cyclicCutTargetLabel r)).2 ρ s hρ hs
        hρrad hregneg Vneg)
      (w := 0) (w' := 1)
      (hmemEq
        (congrArg (fun z => spacePart (R.base.flow z (-(s ^ 2) - s ^ 2)))
          (A.cyclicCutAmbientPath r).source)
        (hlabelOrbit r hr0 hr2 _ hsrcMem))
      (hmemEq
        (congrArg (fun z => spacePart (R.base.flow z (-(s ^ 2) - s ^ 2)))
          (A.cyclicCutAmbientPath r).target)
        (hlabelOrbit r hr0 hr2 _ htgtMem))
    apply hne
    rcases hp : (saddleBranchPairOfFinFour (A.cyclicCutSourceLabel r)).2 with
      _ | _ <;>
      rcases hq : (saddleBranchPairOfFinFour (A.cyclicCutTargetLabel r)).2 with
        _ | _ <;> rw [hp, hq] at hO hlab
    · exact absurd rfl hlab
    · exact hO.symm
    · exact hO
    · exact absurd rfl hlab
  -- the source labels of the two exterior cuts
  have hsrcLab1 : A.cyclicCutSourceLabel 1 = A.sortedLabel 1 := by
    rw [← e1c]
    simp only [SimpleClosedOrbitParam.CyclicMarking.cyclicCutSourceLabel,
      Fin.lastCases_castSucc]
  have htgtLab1 : A.cyclicCutTargetLabel 1 = A.sortedLabel 2 := by
    rw [← e1c, ← e1s]
    simp only [SimpleClosedOrbitParam.CyclicMarking.cyclicCutTargetLabel,
      Fin.lastCases_castSucc]
  have hsrcLab3 : A.cyclicCutSourceLabel (Fin.last 3) =
      A.sortedLabel (Fin.last 3) := by
    simp only [SimpleClosedOrbitParam.CyclicMarking.cyclicCutSourceLabel,
      Fin.lastCases_last]
  have htgtLab3 : A.cyclicCutTargetLabel (Fin.last 3) = A.sortedLabel 0 := by
    simp only [SimpleClosedOrbitParam.CyclicMarking.cyclicCutTargetLabel,
      Fin.lastCases_last]
  rw [elast] at hsrcLab3 htgtLab3
  have hlabels :
      (saddleBranchPairOfFinFour (A.sortedLabel 1)).2 ≠
        (saddleBranchPairOfFinFour (A.sortedLabel 3)).2 := by
    intro hEq
    have h1 := hlabelEq 1 (by decide) (by decide)
    have h3 := hlabelEq 3 (by decide) (by decide)
    rw [hsrcLab1, htgtLab1] at h1
    rw [hsrcLab3, htgtLab3] at h3
    refine saddleFourLabel_snd_not_constant
      (saddleBranchPairOfFinFour (A.sortedLabel 1)).2
      (A.sortedLabel 1) (A.sortedLabel 2) (A.sortedLabel 3) (A.sortedLabel 0)
      (fun h => absurd (A.sortedLabel.injective h) (by decide))
      (fun h => absurd (A.sortedLabel.injective h) (by decide))
      (fun h => absurd (A.sortedLabel.injective h) (by decide))
      (fun h => absurd (A.sortedLabel.injective h) (by decide))
      (fun h => absurd (A.sortedLabel.injective h) (by decide))
      (fun h => absurd (A.sortedLabel.injective h) (by decide))
      rfl h1.symm hEq.symm ?_
    rw [← h3, ← hEq]
  refine ⟨_, _, hlabels, ?_⟩
  -- membership of the marked subarcs in the two exterior cuts
  have hin₁ : ∀ q : I,
      P.curve (Set.Icc.convexComb (A.sortedMark 1) (A.sortedMark 2) q) ∈
      A.cyclicCutRange 1 := by
    intro q
    have h := A.curve_convexComb_mem_cyclicCutRange (1 : Fin 3) q
    rw [e1c, e1s] at h
    exact h
  have hin₂ : ∀ q : I,
      P.curve (Set.Icc.convexComb (A.sortedMark 3) (1 : I) q) ∈
      A.cyclicCutRange 3 := by
    intro q
    have h := A.curve_convexComb_last_mem_cyclicCutRange q
    rw [elast] at h
    exact h
  -- the two complementary arcs are the two local branch segments
  have hcomp₁ : ∀ q : I,
      P.curve (Set.Icc.convexComb (A.sortedMark 2) (A.sortedMark 3) q) ∈
      Set.range (T.saddlePositiveSpatialSegment .positive ρ s hρ hs hρrad) := by
    intro q
    rw [← hcut2]
    have h := A.curve_convexComb_mem_cyclicCutRange (2 : Fin 3) q
    rw [e2c, e2s] at h
    exact h
  have hcomp₀ : ∀ q : I,
      P.curve (Set.Icc.convexComb (0 : I) (A.sortedMark 1) q) ∈
      Set.range (T.saddlePositiveSpatialSegment .negative ρ s hρ hs hρrad) := by
    intro q
    rw [← hcut0]
    have h := A.curve_convexComb_mem_cyclicCutRange (0 : Fin 3) q
    rw [e0c, e0s, hsort0] at h
    exact h
  have hcurveMark : ∀ i : Fin 4, P.curve (A.sortedMark i) =
      A.point (A.sortedLabel i) := fun i => A.curve_mark (A.sortedLabel i)
  have hzeroMark : P.curve 1 = A.point (A.sortedLabel 0) := by
    have h := hcurveMark 0
    rw [hsort0] at h
    rw [← P.curve_closed]
    exact h
  have hcompEnd : P.curve 1 ∈
      Set.range (T.saddlePositiveSpatialSegment .negative ρ s hρ hs hρrad) := by
    rw [← hcut0, hzeroMark, ← hcurveMark 0]
    have h := A.curve_sortedMark_castSucc_mem (0 : Fin 3)
    rw [e0c] at h
    exact h
  -- the cut conditions
  obtain ⟨hne₁, hz₁, ho₁⟩ := A.sortedMark_cut_conditions (1 : Fin 3)
  rw [e1c, e1s] at hne₁ hz₁ ho₁
  have hlastne : A.sortedMark 3 ≠ 1 := by
    have h := A.sortedMark_ne_one (Fin.last 3)
    rw [elast] at h
    exact h
  have hlastnz : A.sortedMark 3 ≠ 0 := by
    have h := A.sortedMark_last_ne_zero
    rw [elast] at h
    exact h
  have hzeroone : (0 : I) ≠ 1 := by
    intro h
    have := congrArg Subtype.val h
    norm_num at this
  -- injectivity of the two marked subarcs
  have hinj₁ : Function.Injective
      (fun q : I =>
        P.curve (Set.Icc.convexComb (A.sortedMark 1) (A.sortedMark 2) q)) :=
    injective_curve_convexComb P hne₁ hz₁ ho₁
  have hinj₂ : Function.Injective
      (fun q : I => P.curve (Set.Icc.convexComb (A.sortedMark 3) (1 : I) q)) :=
    injective_curve_convexComb P hlastne (by rintro ⟨h, -⟩; exact hlastnz h)
      (by rintro ⟨-, h⟩; exact hzeroone h.symm)
  -- the backward flow of a marked subarc lands in the compact core
  have hstep : ∀ (r : Fin 4) (a b : I), r ≠ 0 → r ≠ 2 →
      (∀ q : I, P.curve (Set.Icc.convexComb a b q) ∈ A.cyclicCutRange r) →
      (∀ q : I, R.base.flow (P.sliceAmbientSubarc a b q) (-(s ^ 2)) ∈
        criticalSliceExteriorCore C.toLevelCobordismData center
          (tcoord center) (eps / 2)) := by
    intro r a b hr0 hr2 hmem q
    have hfib : C.G (P.sliceAmbientSubarc a b q) = 0 :=
      sliceAmbientSubarc_mem_fiber P a b q
    have htime : tcoord (P.sliceAmbientSubarc a b q) =
        tcoord center + s ^ 2 := by
      show tcoord (cobSpaceTime (P.curve (Set.Icc.convexComb a b q))
        (tcoord center + s ^ 2)) = _
      rw [tcoord_spaceTime]
    have hfar : eps / 2 + (R.base.bound : ℝ) * |(s ^ 2 : ℝ)| ≤
        dist (P.sliceAmbientSubarc a b q) center := by
      rw [habs]
      exact hcutFar r hr0 hr2 _ (hmem q)
    exact slabFlowBack_mem_core (R := R) hunit rfl (by rw [habs]; exact hsafe)
      hfib htime hfar
  have hcore₁ := hstep 1 (A.sortedMark 1) (A.sortedMark 2) (by decide)
    (by decide) hin₁
  have hcore₂ := hstep 3 (A.sortedMark 3) (1 : I) (by decide) (by decide) hin₂
  -- the two hits
  have hhit₁ : transportedSubarc R P (A.sortedMark 1) (A.sortedMark 2)
      (-(s ^ 2) - s ^ 2) 0 ∈
      ((T.saddleNegativeBranchOrbitIndex hindex
        (saddleBranchPairOfFinFour (A.sortedLabel 1)).2 ρ s hρ hs hρrad
        hregneg Vneg : Vneg.OrbitIndex) :
        Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    have hval : transportedSubarc R P (A.sortedMark 1) (A.sortedMark 2)
        (-(s ^ 2) - s ^ 2) 0 =
        spacePart (R.base.flow
          (cobSpaceTime (A.point (A.sortedLabel 1)) (tcoord center + s ^ 2))
          (-(s ^ 2) - s ^ 2)) := by
      have happly : transportedSubarc R P (A.sortedMark 1) (A.sortedMark 2)
          (-(s ^ 2) - s ^ 2) 0 =
          spacePart (R.base.flow (cobSpaceTime
            (P.curve (Set.Icc.convexComb (A.sortedMark 1) (A.sortedMark 2) 0))
            (tcoord center + s ^ 2)) (-(s ^ 2) - s ^ 2)) := rfl
      rw [happly, Set.Icc.convexComb_zero]
      exact congrArg (fun y => spacePart (R.base.flow
        (cobSpaceTime y (tcoord center + s ^ 2)) (-(s ^ 2) - s ^ 2)))
        (hcurveMark 1)
    refine hmemEq hval ?_
    have hmemcut : A.point (A.sortedLabel 1) ∈ A.cyclicCutRange 1 := by
      rw [← hcurveMark 1]
      have h := A.curve_sortedMark_castSucc_mem (1 : Fin 3)
      rw [e1c] at h
      exact h
    exact hlabelOrbit 1 (by decide) (by decide) _ hmemcut
  have hhit₂ : transportedSubarc R P (A.sortedMark 3) (1 : I)
      (-(s ^ 2) - s ^ 2) 0 ∈
      ((T.saddleNegativeBranchOrbitIndex hindex
        (saddleBranchPairOfFinFour (A.sortedLabel 3)).2 ρ s hρ hs hρrad
        hregneg Vneg : Vneg.OrbitIndex) :
        Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    have hval : transportedSubarc R P (A.sortedMark 3) (1 : I)
        (-(s ^ 2) - s ^ 2) 0 =
        spacePart (R.base.flow
          (cobSpaceTime (A.point (A.sortedLabel 3)) (tcoord center + s ^ 2))
          (-(s ^ 2) - s ^ 2)) := by
      have happly : transportedSubarc R P (A.sortedMark 3) (1 : I)
          (-(s ^ 2) - s ^ 2) 0 =
          spacePart (R.base.flow (cobSpaceTime
            (P.curve (Set.Icc.convexComb (A.sortedMark 3) (1 : I) 0))
            (tcoord center + s ^ 2)) (-(s ^ 2) - s ^ 2)) := rfl
      rw [happly, Set.Icc.convexComb_zero]
      exact congrArg (fun y => spacePart (R.base.flow
        (cobSpaceTime y (tcoord center + s ^ 2)) (-(s ^ 2) - s ^ 2)))
        (hcurveMark 3)
    refine hmemEq hval ?_
    have hmemcut : A.point (A.sortedLabel 3) ∈ A.cyclicCutRange 3 := by
      rw [← hcurveMark 3]
      have h := A.curve_sortedMark_last_mem_last
      rw [elast] at h
      exact h
    exact hlabelOrbit 3 (by decide) (by decide) _ hmemcut
  refine ⟨SaddleFlowBandMarking.ofAfterArcsFreeBefore (-(s ^ 2)) (s ^ 2)
      (by rw [habsn]; exact hsafe) (by rw [habs]; exact hsafe) P hafterOrbit
      (A.sortedMark 1) (A.sortedMark 2) (A.sortedMark 3) (1 : I)
      hcore₁ hcore₂
      (coreTime_criticalSliceExteriorCore_merge C.toLevelCobordismData center
        (eps / 2) s)
      hinj₁ hinj₂ (orbitPoint_mem_orbit_of_mem hhit₁)
      (orbitPoint_mem_orbit_of_mem hhit₂),
    rfl, rfl, rfl, rfl, hcomp₁, hcomp₀, hcompEnd, ?_, ?_, ?_, ?_,
    rfl, rfl, rfl, rfl⟩
  · refine ⟨saddleBranchPairOfFinFour (A.sortedLabel 1), ?_⟩
    show R.base.flow
      (P.sliceAmbientSubarc (A.sortedMark 1) (A.sortedMark 2) 0)
      (-(s ^ 2)) = _
    have happly : R.base.flow
        (P.sliceAmbientSubarc (A.sortedMark 1) (A.sortedMark 2) 0)
        (-(s ^ 2)) =
        R.base.flow (cobSpaceTime
          (P.curve (Set.Icc.convexComb (A.sortedMark 1) (A.sortedMark 2) 0))
          (tcoord center + s ^ 2)) (-(s ^ 2)) := rfl
    rw [happly, Set.Icc.convexComb_zero, hcurveMark 1, hmarkAmb]
  · refine ⟨saddleBranchPairOfFinFour (A.sortedLabel 2), ?_⟩
    show R.base.flow
      (P.sliceAmbientSubarc (A.sortedMark 1) (A.sortedMark 2) 1)
      (-(s ^ 2)) = _
    have happly : R.base.flow
        (P.sliceAmbientSubarc (A.sortedMark 1) (A.sortedMark 2) 1)
        (-(s ^ 2)) =
        R.base.flow (cobSpaceTime
          (P.curve (Set.Icc.convexComb (A.sortedMark 1) (A.sortedMark 2) 1))
          (tcoord center + s ^ 2)) (-(s ^ 2)) := rfl
    rw [happly, Set.Icc.convexComb_one, hcurveMark 2, hmarkAmb]
  · refine ⟨saddleBranchPairOfFinFour (A.sortedLabel 3), ?_⟩
    show R.base.flow (P.sliceAmbientSubarc (A.sortedMark 3) (1 : I) 0)
      (-(s ^ 2)) = _
    have happly : R.base.flow
        (P.sliceAmbientSubarc (A.sortedMark 3) (1 : I) 0) (-(s ^ 2)) =
        R.base.flow (cobSpaceTime
          (P.curve (Set.Icc.convexComb (A.sortedMark 3) (1 : I) 0))
          (tcoord center + s ^ 2)) (-(s ^ 2)) := rfl
    rw [happly, Set.Icc.convexComb_zero, hcurveMark 3, hmarkAmb]
  · refine ⟨saddleBranchPairOfFinFour (A.sortedLabel 0), ?_⟩
    show R.base.flow (P.sliceAmbientSubarc (A.sortedMark 3) (1 : I) 1)
      (-(s ^ 2)) = _
    have happly : R.base.flow
        (P.sliceAmbientSubarc (A.sortedMark 3) (1 : I) 1) (-(s ^ 2)) =
        R.base.flow (cobSpaceTime
          (P.curve (Set.Icc.convexComb (A.sortedMark 3) (1 : I) 1))
          (tcoord center + s ^ 2)) (-(s ^ 2)) := rfl
    rw [happly, Set.Icc.convexComb_one, hzeroMark, hmarkAmb]

/-- **The pinned merge-side band with the before cuts exposed.** -/
theorem exists_rebasedMergeBand_pinned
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
    ∃ e₁ e₂ : SaddleBranch, e₁ ≠ e₂ ∧
      ∃ F : SaddleFlowBandMarking R hregneg hregpos Vneg Vpos
          (T.saddleNegativeBranchOrbitIndex hindex e₁ ρ s hρ hs hρrad
            hregneg Vneg)
          (T.saddleNegativeBranchOrbitIndex hindex e₂ ρ s hρ hs hρrad
            hregneg Vneg)
          (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
            hregpos Vpos),
        T.RebasedMergeBandProvenance hindex hρ hs hρrad hregneg hregpos
            Vneg Vpos R F ∧
          SaddleBandBeforeCutsPinned F := by
  obtain ⟨hcut0, hcut2, hother⟩ :=
    T.saddlePositiveRebased_exteriorCuts hindex hρ hb hs hρrad hregpos Vpos heq
  obtain ⟨hsort0, -, -⟩ :=
    T.saddlePositiveRebased_structure hindex hρ hs hρrad hregpos Vpos heq
  have hafterOrbit : Vpos.orbitPoint
      (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
        hregpos Vpos) ∈
      Vpos.orbit
        (T.saddlePositiveRebasedParam hindex hρ hs hρrad hregpos Vpos heq).p := by
    have hbase :
        (T.saddlePositiveRebasedParam hindex hρ hs hρrad hregpos Vpos heq).p =
          T.saddlePositiveSpatialSegment .negative ρ s hρ hs hρrad 0 := rfl
    rw [hbase, Vpos.orbit_eq_of_mem
      (T.saddlePositiveSpatialSegment_mem_commonParamOrbit hindex ρ s hρ hs
        hρrad hregpos Vpos heq .negative 0)]
    exact Vpos.mem_orbit_self _
  obtain ⟨e₁, e₂, hlab, F, h1, h2, h3, -, h5, h6, h7, h8, h9, h10, h11,
    c1, c2, c3, c4⟩ :=
    T.exists_rebasedMergeBandMarking_of_marking_pinned hindex hρ hs hρrad
      hregneg hregpos Vneg Vpos R hsafe hflowlt hcover hunit hcap hne
      (T.saddlePositiveRebasedParam hindex hρ hs hρrad hregpos Vpos heq)
      (T.saddlePositiveRebasedMarking hindex hρ hs hρrad hregpos Vpos heq)
      (fun l => rfl) hsort0 hcut0 hcut2 hother hafterOrbit
  exact ⟨e₁, e₂, hlab, F,
    ⟨h1, h2, h3, h5, h6, h7, h8, h9, h10, h11⟩, ⟨c1, c2, c3, c4⟩⟩


/-- **The pinned merge-side band, from an abstract rebased marking.**

`P` is any once-around parametrization of the common after orbit and `A` any
four-mark cyclic marking on it by the four chart-boundary ends, whose smallest
sorted mark is `0` and whose cuts `0` and `2` are the two local branch
segments.  `ProductionMorseSaddleRebasedAfterParam` supplies exactly such a
pair. -/
theorem exists_rebasedSplitBandMarking_of_marking_pinned
    (T : M.EmbeddedShrink) (hindex : M.index = .saddle)
    {ρ eps s : ℝ} (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2)
    (hρrad : ρ < T.radius)
    (hregpos : sliceRegular C.G (tcoord center + s ^ 2))
    (hregneg : sliceRegular C.G (tcoord center - s ^ 2))
    (Vpos : TamedField (T.saddlePositiveSlice s hregpos))
    (Vneg : TamedField (T.saddleNegativeSlice s hregneg))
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
    (P : SimpleClosedOrbitParam (T.saddleNegativeSlice s hregneg) Vneg)
    (A : P.CyclicMarking 3)
    (hpoint : ∀ l : Fin 4, A.point l =
      spacePart (M.saddleNegativeBoundaryEnd (saddleBranchPairOfFinFour l).2
        (saddleBranchPairOfFinFour l).1 ρ s))
    (hsort0 : A.sortedMark 0 = 0)
    (hcut0 : A.cyclicCutRange 0 =
      Set.range (T.saddleNegativeSpatialSegment .negative ρ s hρ hs hρrad))
    (hcut2 : A.cyclicCutRange 2 =
      Set.range (T.saddleNegativeSpatialSegment .positive ρ s hρ hs hρrad))
    (hother : ∀ r : Fin 4, r ≠ 0 → r ≠ 2 → ∀ u : EuclideanSpace ℝ (Fin 2),
      morseQuadratic .saddle (u 0, u 1) = -(s ^ 2) → ‖u‖ < ρ →
      spacePart (M.param u) ∉ A.cyclicCutRange r)
    (hafterOrbit : Vneg.orbitPoint
      (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
        hregneg Vneg) ∈ Vneg.orbit P.p) :
    ∃ e₁ e₂ : SaddleBranch, e₁ ≠ e₂ ∧
      ∃ F : SaddleFlowBandMarking R hregpos hregneg Vpos Vneg
          (T.saddlePositiveBranchOrbitIndex hindex e₁ ρ s hρ hs hρrad
            hregpos Vpos)
          (T.saddlePositiveBranchOrbitIndex hindex e₂ ρ s hρ hs hρrad
            hregpos Vpos)
          (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
            hregneg Vneg),
        F.dbefore = s ^ 2 ∧ F.dafter = -(s ^ 2) ∧ F.afterCut₃ = 1 ∧
        F.afterParam = P ∧
        (∀ q : I, F.afterParam.curve
            (Set.Icc.convexComb F.afterCut₁ F.afterCut₂ q) ∈
          Set.range (T.saddleNegativeSpatialSegment .positive ρ s hρ hs
            hρrad)) ∧
        (∀ q : I, F.afterParam.curve
            (Set.Icc.convexComb (0 : I) F.afterCut₀ q) ∈
          Set.range (T.saddleNegativeSpatialSegment .negative ρ s hρ hs
            hρrad)) ∧
        F.afterParam.curve 1 ∈
          Set.range (T.saddleNegativeSpatialSegment .negative ρ s hρ hs
            hρrad) ∧
        (∃ p : SaddleBranch × SaddleBranch, F.coreArc₁ 0 =
          R.base.flow (M.saddleNegativeBoundaryEnd p.2 p.1 ρ s) (-(-(s ^ 2)))) ∧
        (∃ p : SaddleBranch × SaddleBranch, F.coreArc₁ 1 =
          R.base.flow (M.saddleNegativeBoundaryEnd p.2 p.1 ρ s) (-(-(s ^ 2)))) ∧
        (∃ p : SaddleBranch × SaddleBranch, F.coreArc₂ 0 =
          R.base.flow (M.saddleNegativeBoundaryEnd p.2 p.1 ρ s) (-(-(s ^ 2)))) ∧
        (∃ p : SaddleBranch × SaddleBranch, F.coreArc₂ 1 =
          R.base.flow (M.saddleNegativeBoundaryEnd p.2 p.1 ρ s)
            (-(-(s ^ 2)))) ∧
        F.before₁Cut₀ = 0 ∧ F.before₁Cut₁ = halfI ∧
        F.before₂Cut₀ = 0 ∧ F.before₂Cut₁ = halfI := by
  classical
  have hρM : ρ < M.radius := hρrad.trans_le T.radius_le
  have habs : |s ^ 2| = s ^ 2 := abs_of_nonneg (sq_nonneg s)
  have habsn : |(-(s ^ 2) : ℝ)| = s ^ 2 := by rw [abs_neg, habs]
  -- index bookkeeping
  have e1c : ((1 : Fin 3).castSucc) = (1 : Fin 4) := by decide
  have e1s : ((1 : Fin 3).succ) = (2 : Fin 4) := by decide
  have e2c : ((2 : Fin 3).castSucc) = (2 : Fin 4) := by decide
  have e2s : ((2 : Fin 3).succ) = (3 : Fin 4) := by decide
  have e0c : ((0 : Fin 3).castSucc) = (0 : Fin 4) := by decide
  have e0s : ((0 : Fin 3).succ) = (1 : Fin 4) := by decide
  have elast : (Fin.last 3) = (3 : Fin 4) := by decide
  -- every point of a cut lies on the after level
  have hcutFib : ∀ (r : Fin 4) (y : EuclideanSpace ℝ (Fin (n + 1))),
      y ∈ A.cyclicCutRange r →
      C.G (cobSpaceTime y (tcoord center - s ^ 2)) = 0 := by
    intro r y hy
    rw [← A.range_cyclicCutPath r] at hy
    obtain ⟨w, rfl⟩ := hy
    exact A.cyclicCutAmbientPath_fiber r w
  -- every point of an exterior cut is far from the centre
  have hcutFar : ∀ (r : Fin 4), r ≠ 0 → r ≠ 2 →
      ∀ y : EuclideanSpace ℝ (Fin (n + 1)), y ∈ A.cyclicCutRange r →
      eps / 2 + ((R.base.bound : ℝ)) * s ^ 2 ≤
        dist (cobSpaceTime y (tcoord center - s ^ 2)) center := by
    intro r hr0 hr2 y hy
    have h : eps ≤ dist (cobSpaceTime y (tcoord center - s ^ 2)) center := by
      refine le_dist_center_of_saddleChart_avoid (w := -(s ^ 2)) hindex hρM
        hcover (hcutFib r y hy) (by rw [tcoord_spaceTime]; ring) ?_
      intro u hquad hnorm hEq
      rw [spacePart_spaceTime] at hEq
      exact hother r hr0 hr2 u hquad hnorm (hEq ▸ hy)
    linarith
  -- the marks as ambient chart-boundary ends
  have hmarkAmb : ∀ l : Fin 4,
      cobSpaceTime (A.point l) (tcoord center - s ^ 2) =
        M.saddleNegativeBoundaryEnd (saddleBranchPairOfFinFour l).2
          (saddleBranchPairOfFinFour l).1 ρ s := by
    intro l
    have htX : tcoord (M.saddleNegativeBoundaryEnd
        (saddleBranchPairOfFinFour l).2 (saddleBranchPairOfFinFour l).1 ρ s) =
        tcoord center - s ^ 2 :=
      M.saddleNegativeBoundaryEnd_time hindex _ _ hρ hs hρM
    rw [hpoint l, ← htX, spaceTime_spacePart]
  -- the flowed mark lies on the branch component of its transverse label
  have hlabelOrbit : ∀ (r : Fin 4), r ≠ 0 → r ≠ 2 → ∀ l : Fin 4,
      A.point l ∈ A.cyclicCutRange r →
      spacePart (R.base.flow
        (cobSpaceTime (A.point l) (tcoord center - s ^ 2))
        (s ^ 2 - -(s ^ 2))) ∈
        ((T.saddlePositiveBranchOrbitIndex hindex
          (saddleBranchPairOfFinFour l).1 ρ s hρ hs hρrad hregpos Vpos :
          Vpos.OrbitIndex) : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    intro r hr0 hr2 l hl
    have hfar := hcutFar r hr0 hr2 _ hl
    rw [hmarkAmb l] at hfar ⊢
    exact hcap (saddleBranchPairOfFinFour l) hfar
  have hmemEq : ∀ {x y : EuclideanSpace ℝ (Fin (n + 1))}
      {S : Set (EuclideanSpace ℝ (Fin (n + 1)))}, x = y → y ∈ S → x ∈ S :=
    fun h hy => h ▸ hy
  -- the two endpoint labels of an exterior cut have equal transverse sign
  have hlabelEq : ∀ (r : Fin 4), r ≠ 0 → r ≠ 2 →
      (saddleBranchPairOfFinFour (A.cyclicCutSourceLabel r)).1 =
      (saddleBranchPairOfFinFour (A.cyclicCutTargetLabel r)).1 := by
    intro r hr0 hr2
    by_contra hlab
    have hsrcMem : A.point (A.cyclicCutSourceLabel r) ∈ A.cyclicCutRange r := by
      rw [← A.range_cyclicCutPath r]
      exact ⟨0, (A.cyclicCutPath r).source⟩
    have htgtMem : A.point (A.cyclicCutTargetLabel r) ∈ A.cyclicCutRange r := by
      rw [← A.range_cyclicCutPath r]
      exact ⟨1, (A.cyclicCutPath r).target⟩
    have hO := orbitIndex_eq_of_slabFlowFamily
      (R := R) (eps := eps) (dbefore := s ^ 2) (dafter := -(s ^ 2))
      (tbefore := tcoord center + s ^ 2)
      (tafter := tcoord center - s ^ 2)
      (hbefore := hregpos) (Vbefore := Vpos)
      (A.cyclicCutAmbientPath r).toContinuousMap
      (fun w => A.cyclicCutAmbientPath_fiber r w)
      (fun w => by
        show tcoord (cobSpaceTime (A.cyclicCutPath r w)
          (tcoord center - s ^ 2)) = tcoord center - s ^ 2
        rw [tcoord_spaceTime])
      (fun w => by
        have h := hcutFar r hr0 hr2 (A.cyclicCutPath r w)
          (by rw [← A.range_cyclicCutPath r]; exact ⟨w, rfl⟩)
        rw [habsn]
        exact h)
      hunit rfl (by ring) (by rw [habs]; exact hsafe)
      (by rw [habsn]; exact hsafe)
      (O := T.saddlePositiveBranchOrbitIndex hindex
        (saddleBranchPairOfFinFour (A.cyclicCutSourceLabel r)).1 ρ s hρ hs
        hρrad hregpos Vpos)
      (O' := T.saddlePositiveBranchOrbitIndex hindex
        (saddleBranchPairOfFinFour (A.cyclicCutTargetLabel r)).1 ρ s hρ hs
        hρrad hregpos Vpos)
      (w := 0) (w' := 1)
      (hmemEq
        (congrArg (fun z => spacePart (R.base.flow z (s ^ 2 - -(s ^ 2))))
          (A.cyclicCutAmbientPath r).source)
        (hlabelOrbit r hr0 hr2 _ hsrcMem))
      (hmemEq
        (congrArg (fun z => spacePart (R.base.flow z (s ^ 2 - -(s ^ 2))))
          (A.cyclicCutAmbientPath r).target)
        (hlabelOrbit r hr0 hr2 _ htgtMem))
    apply hne
    rcases hp : (saddleBranchPairOfFinFour (A.cyclicCutSourceLabel r)).1 with
      _ | _ <;>
      rcases hq : (saddleBranchPairOfFinFour (A.cyclicCutTargetLabel r)).1 with
        _ | _ <;> rw [hp, hq] at hO hlab
    · exact absurd rfl hlab
    · exact hO.symm
    · exact hO
    · exact absurd rfl hlab
  -- the source labels of the two exterior cuts
  have hsrcLab1 : A.cyclicCutSourceLabel 1 = A.sortedLabel 1 := by
    rw [← e1c]
    simp only [SimpleClosedOrbitParam.CyclicMarking.cyclicCutSourceLabel,
      Fin.lastCases_castSucc]
  have htgtLab1 : A.cyclicCutTargetLabel 1 = A.sortedLabel 2 := by
    rw [← e1c, ← e1s]
    simp only [SimpleClosedOrbitParam.CyclicMarking.cyclicCutTargetLabel,
      Fin.lastCases_castSucc]
  have hsrcLab3 : A.cyclicCutSourceLabel (Fin.last 3) =
      A.sortedLabel (Fin.last 3) := by
    simp only [SimpleClosedOrbitParam.CyclicMarking.cyclicCutSourceLabel,
      Fin.lastCases_last]
  have htgtLab3 : A.cyclicCutTargetLabel (Fin.last 3) = A.sortedLabel 0 := by
    simp only [SimpleClosedOrbitParam.CyclicMarking.cyclicCutTargetLabel,
      Fin.lastCases_last]
  rw [elast] at hsrcLab3 htgtLab3
  have hlabels :
      (saddleBranchPairOfFinFour (A.sortedLabel 1)).1 ≠
        (saddleBranchPairOfFinFour (A.sortedLabel 3)).1 := by
    intro hEq
    have h1 := hlabelEq 1 (by decide) (by decide)
    have h3 := hlabelEq 3 (by decide) (by decide)
    rw [hsrcLab1, htgtLab1] at h1
    rw [hsrcLab3, htgtLab3] at h3
    refine saddleFourLabel_fst_not_constant
      (saddleBranchPairOfFinFour (A.sortedLabel 1)).1
      (A.sortedLabel 1) (A.sortedLabel 2) (A.sortedLabel 3) (A.sortedLabel 0)
      (fun h => absurd (A.sortedLabel.injective h) (by decide))
      (fun h => absurd (A.sortedLabel.injective h) (by decide))
      (fun h => absurd (A.sortedLabel.injective h) (by decide))
      (fun h => absurd (A.sortedLabel.injective h) (by decide))
      (fun h => absurd (A.sortedLabel.injective h) (by decide))
      (fun h => absurd (A.sortedLabel.injective h) (by decide))
      rfl h1.symm hEq.symm ?_
    rw [← h3, ← hEq]
  refine ⟨_, _, hlabels, ?_⟩
  -- membership of the marked subarcs in the two exterior cuts
  have hin₁ : ∀ q : I,
      P.curve (Set.Icc.convexComb (A.sortedMark 1) (A.sortedMark 2) q) ∈
      A.cyclicCutRange 1 := by
    intro q
    have h := A.curve_convexComb_mem_cyclicCutRange (1 : Fin 3) q
    rw [e1c, e1s] at h
    exact h
  have hin₂ : ∀ q : I,
      P.curve (Set.Icc.convexComb (A.sortedMark 3) (1 : I) q) ∈
      A.cyclicCutRange 3 := by
    intro q
    have h := A.curve_convexComb_last_mem_cyclicCutRange q
    rw [elast] at h
    exact h
  -- the two complementary arcs are the two local branch segments
  have hcomp₁ : ∀ q : I,
      P.curve (Set.Icc.convexComb (A.sortedMark 2) (A.sortedMark 3) q) ∈
      Set.range (T.saddleNegativeSpatialSegment .positive ρ s hρ hs hρrad) := by
    intro q
    rw [← hcut2]
    have h := A.curve_convexComb_mem_cyclicCutRange (2 : Fin 3) q
    rw [e2c, e2s] at h
    exact h
  have hcomp₀ : ∀ q : I,
      P.curve (Set.Icc.convexComb (0 : I) (A.sortedMark 1) q) ∈
      Set.range (T.saddleNegativeSpatialSegment .negative ρ s hρ hs hρrad) := by
    intro q
    rw [← hcut0]
    have h := A.curve_convexComb_mem_cyclicCutRange (0 : Fin 3) q
    rw [e0c, e0s, hsort0] at h
    exact h
  have hcurveMark : ∀ i : Fin 4, P.curve (A.sortedMark i) =
      A.point (A.sortedLabel i) := fun i => A.curve_mark (A.sortedLabel i)
  have hzeroMark : P.curve 1 = A.point (A.sortedLabel 0) := by
    have h := hcurveMark 0
    rw [hsort0] at h
    rw [← P.curve_closed]
    exact h
  have hcompEnd : P.curve 1 ∈
      Set.range (T.saddleNegativeSpatialSegment .negative ρ s hρ hs hρrad) := by
    rw [← hcut0, hzeroMark, ← hcurveMark 0]
    have h := A.curve_sortedMark_castSucc_mem (0 : Fin 3)
    rw [e0c] at h
    exact h
  -- the cut conditions
  obtain ⟨hne₁, hz₁, ho₁⟩ := A.sortedMark_cut_conditions (1 : Fin 3)
  rw [e1c, e1s] at hne₁ hz₁ ho₁
  have hlastne : A.sortedMark 3 ≠ 1 := by
    have h := A.sortedMark_ne_one (Fin.last 3)
    rw [elast] at h
    exact h
  have hlastnz : A.sortedMark 3 ≠ 0 := by
    have h := A.sortedMark_last_ne_zero
    rw [elast] at h
    exact h
  have hzeroone : (0 : I) ≠ 1 := by
    intro h
    have := congrArg Subtype.val h
    norm_num at this
  -- injectivity of the two marked subarcs
  have hinj₁ : Function.Injective
      (fun q : I =>
        P.curve (Set.Icc.convexComb (A.sortedMark 1) (A.sortedMark 2) q)) :=
    injective_curve_convexComb P hne₁ hz₁ ho₁
  have hinj₂ : Function.Injective
      (fun q : I => P.curve (Set.Icc.convexComb (A.sortedMark 3) (1 : I) q)) :=
    injective_curve_convexComb P hlastne (by rintro ⟨h, -⟩; exact hlastnz h)
      (by rintro ⟨-, h⟩; exact hzeroone h.symm)
  -- the backward flow of a marked subarc lands in the compact core
  have hstep : ∀ (r : Fin 4) (a b : I), r ≠ 0 → r ≠ 2 →
      (∀ q : I, P.curve (Set.Icc.convexComb a b q) ∈ A.cyclicCutRange r) →
      (∀ q : I, R.base.flow (P.sliceAmbientSubarc a b q) (-(-(s ^ 2))) ∈
        criticalSliceExteriorCore C.toLevelCobordismData center
          (tcoord center) (eps / 2)) := by
    intro r a b hr0 hr2 hmem q
    have hfib : C.G (P.sliceAmbientSubarc a b q) = 0 :=
      sliceAmbientSubarc_mem_fiber P a b q
    have htime : tcoord (P.sliceAmbientSubarc a b q) =
        tcoord center - s ^ 2 := by
      show tcoord (cobSpaceTime (P.curve (Set.Icc.convexComb a b q))
        (tcoord center - s ^ 2)) = _
      rw [tcoord_spaceTime]
    have hfar : eps / 2 + (R.base.bound : ℝ) * |(-(s ^ 2) : ℝ)| ≤
        dist (P.sliceAmbientSubarc a b q) center := by
      rw [habsn]
      exact hcutFar r hr0 hr2 _ (hmem q)
    exact slabFlowBack_mem_core (R := R) hunit (by ring)
      (by rw [habsn]; exact hsafe) hfib htime hfar
  have hcore₁ := hstep 1 (A.sortedMark 1) (A.sortedMark 2) (by decide)
    (by decide) hin₁
  have hcore₂ := hstep 3 (A.sortedMark 3) (1 : I) (by decide) (by decide) hin₂
  -- the two hits
  have hhit₁ : transportedSubarc R P (A.sortedMark 1) (A.sortedMark 2)
      (s ^ 2 - -(s ^ 2)) 0 ∈
      ((T.saddlePositiveBranchOrbitIndex hindex
        (saddleBranchPairOfFinFour (A.sortedLabel 1)).1 ρ s hρ hs hρrad
        hregpos Vpos : Vpos.OrbitIndex) :
        Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    have hval : transportedSubarc R P (A.sortedMark 1) (A.sortedMark 2)
        (s ^ 2 - -(s ^ 2)) 0 =
        spacePart (R.base.flow
          (cobSpaceTime (A.point (A.sortedLabel 1)) (tcoord center - s ^ 2))
          (s ^ 2 - -(s ^ 2))) := by
      have happly : transportedSubarc R P (A.sortedMark 1) (A.sortedMark 2)
          (s ^ 2 - -(s ^ 2)) 0 =
          spacePart (R.base.flow (cobSpaceTime
            (P.curve (Set.Icc.convexComb (A.sortedMark 1) (A.sortedMark 2) 0))
            (tcoord center - s ^ 2)) (s ^ 2 - -(s ^ 2))) := rfl
      rw [happly, Set.Icc.convexComb_zero]
      exact congrArg (fun y => spacePart (R.base.flow
        (cobSpaceTime y (tcoord center - s ^ 2)) (s ^ 2 - -(s ^ 2))))
        (hcurveMark 1)
    refine hmemEq hval ?_
    have hmemcut : A.point (A.sortedLabel 1) ∈ A.cyclicCutRange 1 := by
      rw [← hcurveMark 1]
      have h := A.curve_sortedMark_castSucc_mem (1 : Fin 3)
      rw [e1c] at h
      exact h
    exact hlabelOrbit 1 (by decide) (by decide) _ hmemcut
  have hhit₂ : transportedSubarc R P (A.sortedMark 3) (1 : I)
      (s ^ 2 - -(s ^ 2)) 0 ∈
      ((T.saddlePositiveBranchOrbitIndex hindex
        (saddleBranchPairOfFinFour (A.sortedLabel 3)).1 ρ s hρ hs hρrad
        hregpos Vpos : Vpos.OrbitIndex) :
        Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    have hval : transportedSubarc R P (A.sortedMark 3) (1 : I)
        (s ^ 2 - -(s ^ 2)) 0 =
        spacePart (R.base.flow
          (cobSpaceTime (A.point (A.sortedLabel 3)) (tcoord center - s ^ 2))
          (s ^ 2 - -(s ^ 2))) := by
      have happly : transportedSubarc R P (A.sortedMark 3) (1 : I)
          (s ^ 2 - -(s ^ 2)) 0 =
          spacePart (R.base.flow (cobSpaceTime
            (P.curve (Set.Icc.convexComb (A.sortedMark 3) (1 : I) 0))
            (tcoord center - s ^ 2)) (s ^ 2 - -(s ^ 2))) := rfl
      rw [happly, Set.Icc.convexComb_zero]
      exact congrArg (fun y => spacePart (R.base.flow
        (cobSpaceTime y (tcoord center - s ^ 2)) (s ^ 2 - -(s ^ 2))))
        (hcurveMark 3)
    refine hmemEq hval ?_
    have hmemcut : A.point (A.sortedLabel 3) ∈ A.cyclicCutRange 3 := by
      rw [← hcurveMark 3]
      have h := A.curve_sortedMark_last_mem_last
      rw [elast] at h
      exact h
    exact hlabelOrbit 3 (by decide) (by decide) _ hmemcut
  refine ⟨SaddleFlowBandMarking.ofAfterArcsFreeBefore (s ^ 2) (-(s ^ 2))
      (by rw [habs]; exact hsafe) (by rw [habsn]; exact hsafe) P hafterOrbit
      (A.sortedMark 1) (A.sortedMark 2) (A.sortedMark 3) (1 : I)
      hcore₁ hcore₂
      (coreTime_criticalSliceExteriorCore_split C.toLevelCobordismData center
        (eps / 2) s)
      hinj₁ hinj₂ (orbitPoint_mem_orbit_of_mem hhit₁)
      (orbitPoint_mem_orbit_of_mem hhit₂),
    rfl, rfl, rfl, rfl, hcomp₁, hcomp₀, hcompEnd, ?_, ?_, ?_, ?_,
    rfl, rfl, rfl, rfl⟩
  · refine ⟨saddleBranchPairOfFinFour (A.sortedLabel 1), ?_⟩
    show R.base.flow
      (P.sliceAmbientSubarc (A.sortedMark 1) (A.sortedMark 2) 0)
      (-(-(s ^ 2))) = _
    have happly : R.base.flow
        (P.sliceAmbientSubarc (A.sortedMark 1) (A.sortedMark 2) 0)
        (-(-(s ^ 2))) =
        R.base.flow (cobSpaceTime
          (P.curve (Set.Icc.convexComb (A.sortedMark 1) (A.sortedMark 2) 0))
          (tcoord center - s ^ 2)) (-(-(s ^ 2))) := rfl
    rw [happly, Set.Icc.convexComb_zero, hcurveMark 1, hmarkAmb]
  · refine ⟨saddleBranchPairOfFinFour (A.sortedLabel 2), ?_⟩
    show R.base.flow
      (P.sliceAmbientSubarc (A.sortedMark 1) (A.sortedMark 2) 1)
      (-(-(s ^ 2))) = _
    have happly : R.base.flow
        (P.sliceAmbientSubarc (A.sortedMark 1) (A.sortedMark 2) 1)
        (-(-(s ^ 2))) =
        R.base.flow (cobSpaceTime
          (P.curve (Set.Icc.convexComb (A.sortedMark 1) (A.sortedMark 2) 1))
          (tcoord center - s ^ 2)) (-(-(s ^ 2))) := rfl
    rw [happly, Set.Icc.convexComb_one, hcurveMark 2, hmarkAmb]
  · refine ⟨saddleBranchPairOfFinFour (A.sortedLabel 3), ?_⟩
    show R.base.flow (P.sliceAmbientSubarc (A.sortedMark 3) (1 : I) 0)
      (-(-(s ^ 2))) = _
    have happly : R.base.flow
        (P.sliceAmbientSubarc (A.sortedMark 3) (1 : I) 0) (-(-(s ^ 2))) =
        R.base.flow (cobSpaceTime
          (P.curve (Set.Icc.convexComb (A.sortedMark 3) (1 : I) 0))
          (tcoord center - s ^ 2)) (-(-(s ^ 2))) := rfl
    rw [happly, Set.Icc.convexComb_zero, hcurveMark 3, hmarkAmb]
  · refine ⟨saddleBranchPairOfFinFour (A.sortedLabel 0), ?_⟩
    show R.base.flow (P.sliceAmbientSubarc (A.sortedMark 3) (1 : I) 1)
      (-(-(s ^ 2))) = _
    have happly : R.base.flow
        (P.sliceAmbientSubarc (A.sortedMark 3) (1 : I) 1) (-(-(s ^ 2))) =
        R.base.flow (cobSpaceTime
          (P.curve (Set.Icc.convexComb (A.sortedMark 3) (1 : I) 1))
          (tcoord center - s ^ 2)) (-(-(s ^ 2))) := rfl
    rw [happly, Set.Icc.convexComb_one, hzeroMark, hmarkAmb]

/-- **The pinned split-side band with the before cuts exposed.** -/
theorem exists_rebasedSplitBand_pinned
    (T : M.EmbeddedShrink) (hindex : M.index = .saddle)
    {ρ eps s : ℝ} (hρ : 0 < ρ) (hb : 0 < s) (hs : s ^ 2 < ρ ^ 2)
    (hρrad : ρ < T.radius)
    (hregpos : sliceRegular C.G (tcoord center + s ^ 2))
    (hregneg : sliceRegular C.G (tcoord center - s ^ 2))
    (Vpos : TamedField (T.saddlePositiveSlice s hregpos))
    (Vneg : TamedField (T.saddleNegativeSlice s hregneg))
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
    ∃ e₁ e₂ : SaddleBranch, e₁ ≠ e₂ ∧
      ∃ F : SaddleFlowBandMarking R hregpos hregneg Vpos Vneg
          (T.saddlePositiveBranchOrbitIndex hindex e₁ ρ s hρ hs hρrad
            hregpos Vpos)
          (T.saddlePositiveBranchOrbitIndex hindex e₂ ρ s hρ hs hρrad
            hregpos Vpos)
          (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
            hregneg Vneg),
        T.RebasedSplitBandProvenance hindex hρ hs hρrad hregneg hregpos
            Vneg Vpos R F ∧
          SaddleBandBeforeCutsPinned F := by
  obtain ⟨hcut0, hcut2, hother⟩ :=
    T.saddleNegativeRebased_exteriorCuts hindex hρ hb hs hρrad hregneg Vneg heq
  obtain ⟨hsort0, -, -⟩ :=
    T.saddleNegativeRebased_structure hindex hρ hs hρrad hregneg Vneg heq
  have hafterOrbit : Vneg.orbitPoint
      (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
        hregneg Vneg) ∈
      Vneg.orbit
        (T.saddleNegativeRebasedParam hindex hρ hs hρrad hregneg Vneg heq).p := by
    have hbase :
        (T.saddleNegativeRebasedParam hindex hρ hs hρrad hregneg Vneg heq).p =
          T.saddleNegativeSpatialSegment .negative ρ s hρ hs hρrad 0 := rfl
    rw [hbase, Vneg.orbit_eq_of_mem
      (T.saddleNegativeSpatialSegment_mem_commonParamOrbit hindex ρ s hρ hs
        hρrad hregneg Vneg heq .negative 0)]
    exact Vneg.mem_orbit_self _
  obtain ⟨e₁, e₂, hlab, F, h1, h2, h3, -, h5, h6, h7, h8, h9, h10, h11,
    c1, c2, c3, c4⟩ :=
    T.exists_rebasedSplitBandMarking_of_marking_pinned hindex hρ hs hρrad
      hregpos hregneg Vpos Vneg R hsafe hflowlt hcover hunit hcap hne
      (T.saddleNegativeRebasedParam hindex hρ hs hρrad hregneg Vneg heq)
      (T.saddleNegativeRebasedMarking hindex hρ hs hρrad hregneg Vneg heq)
      (fun l => rfl) hsort0 hcut0 hcut2 hother hafterOrbit
  exact ⟨e₁, e₂, hlab, F,
    ⟨h1, h2, h3, h5, h6, h7, h8, h9, h10, h11⟩, ⟨c1, c2, c3, c4⟩⟩

end StandardMorseEventAt.EmbeddedShrink

end Submission
