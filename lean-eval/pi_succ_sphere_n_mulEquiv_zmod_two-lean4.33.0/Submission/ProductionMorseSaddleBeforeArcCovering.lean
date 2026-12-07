import Submission.ProductionMorseSaddleBeforeArcPinnedCuts

/-!
# The last gap as one covering statement

With the four before cut parameters of the pinned band exposed
(`ProductionMorseSaddleBeforeArcPinnedCuts`) the set-level residual
`SaddleBandBeforeArcsInRange` of `ProductionMorseSaddleBeforeArcSegments`
becomes literally

> **the transported exterior cut covers all of its before component outside the
> chart**:
> `(O₁ : Set _) \ Set.range (saddleNegativeSpatialSegment e₁ ρ s) ⊆
>    Set.range (F.before₁Param.curve ∘ Set.Icc.convexComb 0 F.before₁Cut₁)`

and dually for `O₂`, `e₂`.  For the pinned band `F.before₁Cut₁ = halfI` and
`F.before₁Param.curve ∘ halfPoint` is the transported exterior cut `psi₁`
itself, so the right-hand side is `Set.range psi₁`.

## The reduction

`closingHalf_subset_of_covering` is the whole argument, and it is a statement
about a once-around parametrization and nothing else.  Write
`P = F.before₁Param`, so that `P.curve` restricted to `[0, 1/2]` is `psi₁` and
the *closing half* is `P.curve` restricted to `[1/2, 1]`.

* Every point of `P.curve` lies on `O₁`, because `P.curve u ∈ V.orbit P.p` and
  `V.orbitPoint O₁ ∈ V.orbit P.p`.
* Let `1/2 < c < 1`.  If `P.curve c ∉ S` then the covering hypothesis puts
  `P.curve c = P.curve c'` for some `c' ∈ [0, 1/2]`, and
  `SimpleClosedOrbitParam.curve_eq_cases` leaves only `c = c'` (impossible,
  `c' ≤ 1/2 < c`), `c = 1` or `c' = 1` (both impossible).  So `P.curve c ∈ S`.
* The two endpoints `c = 1/2` and `c = 1` follow because `S` is **closed** and
  `P.curve` is continuous: the preimage of `S` is a closed subset of `[0,1]`
  containing `(0,1)`, hence all of `[0,1]`.  No endpoint capture is needed.
* `P.curve 0 = P.curve 1` closes the degenerate second half
  `Set.Icc.convexComb 0 F.before₁Cut₀ = Set.Icc.convexComb 0 0`.

The ranges of the two local branch segments are closed because they are
continuous images of `I`.

## Status

`ChronologicalSaddleBeforeArcCoveringBand` is the committed residual in its
most reduced form: existential in the band, carrying `e₁ ≠ e₂`, the full
`Rebased*BandProvenance` **and** `SaddleBandBeforeCutsPinned`, so that the band
an implementer has to exhibit is *exactly* the one
`exists_rebasedMergeBand_pinned` / `exists_rebasedSplitBand_pinned` construct —
those two theorems supply everything except the two covering inclusions.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

noncomputable section

open Set Function Metric Filter
open scoped Topology unitInterval

namespace Submission

/-! ## A closed set met on the open interval is met everywhere -/

/-- A continuous map into a closed set on the *open* unit interval takes values
in that set on all of `I`. -/
theorem mem_of_isClosed_of_Ioo {Y : Type*} [TopologicalSpace Y]
    (g : C(I, Y)) {S : Set Y} (hS : IsClosed S)
    (h : ∀ w : I, (0 : ℝ) < (w : ℝ) → (w : ℝ) < 1 → g w ∈ S) (q : I) :
    g q ∈ S := by
  have hcont : Continuous
      (fun x : ℝ => g (Set.projIcc (0 : ℝ) 1 zero_le_one x)) :=
    g.continuous.comp continuous_projIcc
  have hclosed : IsClosed
      ((fun x : ℝ => g (Set.projIcc (0 : ℝ) 1 zero_le_one x)) ⁻¹' S) :=
    hS.preimage hcont
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆
      (fun x : ℝ => g (Set.projIcc (0 : ℝ) 1 zero_le_one x)) ⁻¹' S := by
    intro x hx
    have hmem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
    show g (Set.projIcc (0 : ℝ) 1 zero_le_one x) ∈ S
    rw [Set.projIcc_of_mem _ hmem]
    exact h ⟨x, hmem⟩ hx.1 hx.2
  have hIcc : Set.Icc (0 : ℝ) 1 ⊆
      (fun x : ℝ => g (Set.projIcc (0 : ℝ) 1 zero_le_one x)) ⁻¹' S := by
    have h1 := closure_mono hsub
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1), hclosed.closure_eq] at h1
    exact h1
  have hq : (q : ℝ) ∈ Set.Icc (0 : ℝ) 1 := q.2
  have h2 : g (Set.projIcc (0 : ℝ) 1 zero_le_one ((q : I) : ℝ)) ∈ S := hIcc hq
  rwa [Set.projIcc_val] at h2

/-! ## The closing half of a once-around parametrization -/

section ClosingHalf

variable {n : ℕ} {X : FramedLevelSet n} {V : TamedField X}

/-- **The covering statement forces the closing half into the prescribed closed
set.** -/
theorem closingHalf_subset_of_covering (P : SimpleClosedOrbitParam X V)
    {O : V.OrbitIndex} (hO : V.orbitPoint O ∈ V.orbit P.p)
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hS : IsClosed S)
    (hcov : ((O : Set (EuclideanSpace ℝ (Fin (n + 1)))) \ S) ⊆
      Set.range (fun z : I => P.curve (Set.Icc.convexComb (0 : I) halfI z)))
    (q : I) : P.curve (Set.Icc.convexComb halfI (1 : I) q) ∈ S := by
  have hOrb : ∀ c : I,
      P.curve c ∈ (O : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    intro c
    rw [V.orbitPoint_orbit O, V.orbit_eq_of_mem hO]
    exact P.curve_mem_orbit c
  have hcoeA : ∀ z : I,
      ((Set.Icc.convexComb (0 : I) halfI z : I) : ℝ) = (z : ℝ) / 2 := by
    intro z
    rw [Set.Icc.coe_convexComb]
    show (1 - (z : ℝ)) * (0 : ℝ) + (z : ℝ) * (1 / 2 : ℝ) = (z : ℝ) / 2
    ring
  have hcoeB : ∀ w : I,
      ((Set.Icc.convexComb halfI (1 : I) w : I) : ℝ) = 1 / 2 + (w : ℝ) / 2 := by
    intro w
    rw [Set.Icc.coe_convexComb]
    show (1 - (w : ℝ)) * (1 / 2 : ℝ) + (w : ℝ) * (1 : ℝ) = 1 / 2 + (w : ℝ) / 2
    ring
  refine mem_of_isClosed_of_Ioo
    (P.curve.comp ⟨Set.Icc.convexComb halfI (1 : I),
      Set.Icc.continuous_convexComb _ _⟩) hS ?_ q
  intro w hw0 hw1
  show P.curve (Set.Icc.convexComb halfI (1 : I) w) ∈ S
  by_contra hns
  obtain ⟨z, hz⟩ := hcov ⟨hOrb _, hns⟩
  rcases P.curve_eq_cases hz with hcase | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
  · have h := congrArg Subtype.val hcase
    rw [hcoeA, hcoeB] at h
    have hz1 : (z : ℝ) ≤ 1 := z.2.2
    linarith
  · have h := congrArg Subtype.val hc2
    rw [hcoeB] at h
    have hone : ((1 : I) : ℝ) = 1 := rfl
    rw [hone] at h
    linarith
  · have h := congrArg Subtype.val hc1
    rw [hcoeA] at h
    have hone : ((1 : I) : ℝ) = 1 := rfl
    rw [hone] at h
    have hz1 : (z : ℝ) ≤ 1 := z.2.2
    linarith

end ClosingHalf

/-! ## The covering form of the set-level residual -/

section Covering

variable {n : ℕ} {C : LevelCobordismData n}
variable {K : Set (EuclideanSpace ℝ (Fin (n + 2)))}
variable {R : CompactTimeTamedField C K} {tbefore tafter : ℝ}
variable {hbefore : sliceRegular C.G tbefore}
variable {hafter : sliceRegular C.G tafter}
variable {Vbefore : TamedField (SlabTamedField.sliceFLSAt C tbefore hbefore)}
variable {Vafter : TamedField (SlabTamedField.sliceFLSAt C tafter hafter)}
variable {O₁ O₂ : Vbefore.OrbitIndex} {Ohat : Vafter.OrbitIndex}

/-- **The covering residual.**  Each before component, outside the prescribed
set, is covered by the band's own transported exterior cut. -/
def SaddleBandBeforeArcsCovering
    (F : SaddleFlowBandMarking R hbefore hafter Vbefore Vafter O₁ O₂ Ohat)
    (S₁ S₂ : Set (EuclideanSpace ℝ (Fin (n + 1)))) : Prop :=
  ((O₁ : Set (EuclideanSpace ℝ (Fin (n + 1)))) \ S₁) ⊆
      Set.range (fun z : I => F.before₁Param.curve
        (Set.Icc.convexComb (0 : I) F.before₁Cut₁ z)) ∧
    ((O₂ : Set (EuclideanSpace ℝ (Fin (n + 1)))) \ S₂) ⊆
      Set.range (fun z : I => F.before₂Param.curve
        (Set.Icc.convexComb (0 : I) F.before₂Cut₁ z))

/-- **The covering residual implies the set-level residual.** -/
theorem saddleBandBeforeArcsInRange_of_covering
    (F : SaddleFlowBandMarking R hbefore hafter Vbefore Vafter O₁ O₂ Ohat)
    (hpin : SaddleBandBeforeCutsPinned F)
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hS₁ : IsClosed S₁) (hS₂ : IsClosed S₂)
    (hcov : SaddleBandBeforeArcsCovering F S₁ S₂) :
    SaddleBandBeforeArcsInRange F S₁ S₂ := by
  obtain ⟨p0, p1, q0, q1⟩ := hpin
  obtain ⟨cov1, cov2⟩ := hcov
  rw [p1] at cov1
  rw [q1] at cov2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q
    rw [p1]
    exact closingHalf_subset_of_covering F.before₁Param F.before₁Param_orbit
      hS₁ cov1 q
  · intro q
    have h := closingHalf_subset_of_covering F.before₁Param
      F.before₁Param_orbit hS₁ cov1 (1 : I)
    rw [Set.Icc.convexComb_one] at h
    rw [p0, Set.Icc.convexComb_eq, F.before₁Param.curve_closed]
    exact h
  · intro q
    rw [q1]
    exact closingHalf_subset_of_covering F.before₂Param F.before₂Param_orbit
      hS₂ cov2 q
  · intro q
    have h := closingHalf_subset_of_covering F.before₂Param
      F.before₂Param_orbit hS₂ cov2 (1 : I)
    rw [Set.Icc.convexComb_one] at h
    rw [q0, Set.Icc.convexComb_eq, F.before₂Param.curve_closed]
    exact h

end Covering

/-! ## Closedness of the two local branch segment ranges -/

namespace StandardMorseEventAt.EmbeddedShrink

variable {n : ℕ} {C : FramedLevelCobordism n}
variable {center : EuclideanSpace ℝ (Fin (n + 2))}
variable {M : StandardMorseEventAt (n := n) C center}

theorem isClosed_range_saddleNegativeSpatialSegment (T : M.EmbeddedShrink)
    (b : SaddleBranch) {ρ s : ℝ} (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2)
    (hρrad : ρ < T.radius) :
    IsClosed (Set.range (T.saddleNegativeSpatialSegment b ρ s hρ hs hρrad)) :=
  (isCompact_range
    (T.saddleNegativeSpatialSegment b ρ s hρ hs hρrad).continuous).isClosed

theorem isClosed_range_saddlePositiveSpatialSegment (T : M.EmbeddedShrink)
    (b : SaddleBranch) {ρ s : ℝ} (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2)
    (hρrad : ρ < T.radius) :
    IsClosed (Set.range (T.saddlePositiveSpatialSegment b ρ s hρ hs hρrad)) :=
  (isCompact_range
    (T.saddlePositiveSpatialSegment b ρ s hρ hs hρrad).continuous).isClosed

end StandardMorseEventAt.EmbeddedShrink

/-! ## The residual -/

variable {n : ℕ}
variable {X₀ X₁ : FramedLevelSet n}
variable {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}
variable {SC : SignedFramedLevelCobordism S₀ S₁}

namespace ValueSeparatedSignedMorsePackage

/-- **The covering form of the before-arc band residual.** -/
def ChronologicalSaddleBeforeArcCoveringBand
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle) : Prop :=
  ∀ (Vneg : TamedField
      ((D.chronologicalEventEmbeddedShrink t ht).saddleNegativeSlice
        (D.bandCaptureScale t ht)
        (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht))))
    (Vpos : TamedField
      ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveSlice
        (D.bandCaptureScale t ht)
        (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht)))),
    ((D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchOrbitIndex
          hindex .negative (D.chronologicalSaddleBoundaryRadius t ht)
          (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vneg ≠
        (D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchOrbitIndex
          hindex .positive (D.chronologicalSaddleBoundaryRadius t ht)
          (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vneg →
      (D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchOrbitIndex
          hindex .negative (D.chronologicalSaddleBoundaryRadius t ht)
          (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vpos =
        (D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchOrbitIndex
          hindex .positive (D.chronologicalSaddleBoundaryRadius t ht)
          (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vpos →
      ∃ e₁ e₂ : SaddleBranch, e₁ ≠ e₂ ∧
        ∃ F : SaddleFlowBandMarking (D.bandTimeField t ht)
            (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht)) (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht)) Vneg Vpos
            ((D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchOrbitIndex
          hindex e₁ (D.chronologicalSaddleBoundaryRadius t ht)
          (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vneg)
            ((D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchOrbitIndex
          hindex e₂ (D.chronologicalSaddleBoundaryRadius t ht)
          (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vneg)
            ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchOrbitIndex
          hindex .negative (D.chronologicalSaddleBoundaryRadius t ht)
          (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vpos),
          (D.chronologicalEventEmbeddedShrink t ht).RebasedMergeBandProvenance
              hindex (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht))
          (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vneg Vpos
          (D.bandTimeField t ht) F ∧
            SaddleBandBeforeCutsPinned F ∧ SaddleBandBeforeArcsCovering F
              (Set.range ((D.chronologicalEventEmbeddedShrink t
                  ht).saddleNegativeSpatialSegment e₁
                (D.chronologicalSaddleBoundaryRadius t ht)
                (D.bandCaptureScale t ht)
                (D.chronologicalSaddleBoundaryRadius_pos t ht)
                (D.shortScale_sq_lt_saddleBoundary_sq t ht
                  (D.bandCaptureScale_pos t ht)
                  (D.bandCaptureScale_lt_window t ht))
                (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)))
              (Set.range ((D.chronologicalEventEmbeddedShrink t
                  ht).saddleNegativeSpatialSegment e₂
                (D.chronologicalSaddleBoundaryRadius t ht)
                (D.bandCaptureScale t ht)
                (D.chronologicalSaddleBoundaryRadius_pos t ht)
                (D.shortScale_sq_lt_saddleBoundary_sq t ht
                  (D.bandCaptureScale_pos t ht)
                  (D.bandCaptureScale_lt_window t ht))
                (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)))) ∧
    ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchOrbitIndex
          hindex .negative (D.chronologicalSaddleBoundaryRadius t ht)
          (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vpos ≠
        (D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchOrbitIndex
          hindex .positive (D.chronologicalSaddleBoundaryRadius t ht)
          (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vpos →
      (D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchOrbitIndex
          hindex .negative (D.chronologicalSaddleBoundaryRadius t ht)
          (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vneg =
        (D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchOrbitIndex
          hindex .positive (D.chronologicalSaddleBoundaryRadius t ht)
          (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vneg →
      ∃ e₁ e₂ : SaddleBranch, e₁ ≠ e₂ ∧
        ∃ F : SaddleFlowBandMarking (D.bandTimeField t ht)
            (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht)) (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht)) Vpos Vneg
            ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchOrbitIndex
          hindex e₁ (D.chronologicalSaddleBoundaryRadius t ht)
          (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vpos)
            ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchOrbitIndex
          hindex e₂ (D.chronologicalSaddleBoundaryRadius t ht)
          (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vpos)
            ((D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchOrbitIndex
          hindex .negative (D.chronologicalSaddleBoundaryRadius t ht)
          (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vneg),
          (D.chronologicalEventEmbeddedShrink t ht).RebasedSplitBandProvenance
              hindex (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht))
          (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vneg Vpos
          (D.bandTimeField t ht) F ∧
            SaddleBandBeforeCutsPinned F ∧ SaddleBandBeforeArcsCovering F
              (Set.range ((D.chronologicalEventEmbeddedShrink t
                  ht).saddlePositiveSpatialSegment e₁
                (D.chronologicalSaddleBoundaryRadius t ht)
                (D.bandCaptureScale t ht)
                (D.chronologicalSaddleBoundaryRadius_pos t ht)
                (D.shortScale_sq_lt_saddleBoundary_sq t ht
                  (D.bandCaptureScale_pos t ht)
                  (D.bandCaptureScale_lt_window t ht))
                (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)))
              (Set.range ((D.chronologicalEventEmbeddedShrink t
                  ht).saddlePositiveSpatialSegment e₂
                (D.chronologicalSaddleBoundaryRadius t ht)
                (D.bandCaptureScale t ht)
                (D.chronologicalSaddleBoundaryRadius_pos t ht)
                (D.shortScale_sq_lt_saddleBoundary_sq t ht
                  (D.bandCaptureScale_pos t ht)
                  (D.bandCaptureScale_lt_window t ht))
                (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht))))

end ValueSeparatedSignedMorsePackage

/-- The covering residual as a dimension-uniform family. -/
abbrev ProductionMorseSaddleBeforeArcCoveringInputs (a : ℕ) :=
  ∀ {X Y : FramedLevelSet (a + 2)} {S : FiberSign X} {T : FiberSign Y}
    (C : SignedFramedLevelCobordism S T)
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle),
    D.ChronologicalSaddleBeforeArcCoveringBand t ht hindex

/-- **The covering residual implies the set-level residual.** -/
theorem productionMorseSaddleBeforeArcSegmentInputs_of_covering {a : ℕ}
    (KC : ProductionMorseSaddleBeforeArcCoveringInputs a) :
    ProductionMorseSaddleBeforeArcSegmentInputs a := by
  intro X Y S T C D t ht hindex Vneg Vpos
  have hb : 0 < D.bandCaptureScale t ht := D.bandCaptureScale_pos t ht
  constructor
  · intro h1 h2
    obtain ⟨e₁, e₂, hlab, F, hprov, hpin, hcov⟩ :=
      (KC C D t ht hindex Vneg Vpos).1 h1 h2
    exact ⟨e₁, e₂, hlab, F, hprov,
      saddleBandBeforeArcsInRange_of_covering F hpin
        ((D.chronologicalEventEmbeddedShrink t
            ht).isClosed_range_saddleNegativeSpatialSegment e₁
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht hb
            (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht))
        ((D.chronologicalEventEmbeddedShrink t
            ht).isClosed_range_saddleNegativeSpatialSegment e₂
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht hb
            (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht))
        hcov⟩
  · intro h1 h2
    obtain ⟨e₁, e₂, hlab, F, hprov, hpin, hcov⟩ :=
      (KC C D t ht hindex Vneg Vpos).2 h1 h2
    exact ⟨e₁, e₂, hlab, F, hprov,
      saddleBandBeforeArcsInRange_of_covering F hpin
        ((D.chronologicalEventEmbeddedShrink t
            ht).isClosed_range_saddlePositiveSpatialSegment e₁
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht hb
            (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht))
        ((D.chronologicalEventEmbeddedShrink t
            ht).isClosed_range_saddlePositiveSpatialSegment e₂
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht hb
            (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht))
        hcov⟩

/-- **The whole saddle side from the covering residual alone.** -/
theorem productionMorseSaddleSupplies_of_beforeArcCovering {a : ℕ}
    (KC : ProductionMorseSaddleBeforeArcCoveringInputs a) :
    ProductionMorseSaddleSupplies a :=
  productionMorseSaddleSupplies_of_beforeArcSegments
    (productionMorseSaddleBeforeArcSegmentInputs_of_covering KC)

end Submission
