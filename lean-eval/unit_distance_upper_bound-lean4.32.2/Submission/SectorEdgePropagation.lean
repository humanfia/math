import Submission.SectorForestEdgeSides

namespace Submission.SectorEdgePropagation

open scoped Classical Finset
open Submission.CircleArcs Submission.SectorGeometry

abbrev Plane := EuclideanSpace ℝ (Fin 2)

variable {P : Finset Plane} (S : Finset ↥P)
  (F : Finset (Sym2 ↥P))
  (hsupport : ∀ e ∈ F, e.toFinset ⊆ S)
  (hsimple : F ⊆ simpleArcEdgesInP P)
  (k : SectorIndex)
  (hsector :
    F ⊆ Submission.SectorCombinatorics.sectorEdgesInP P k)
  (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
    Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
  (T : Submission.SpanningForest.Selection ↥S
    (Submission.PlanarSparsity.restrictedEdges S F hsupport))

include hsector hembedded

/-- Transverse samples on the same side of one fixed-sector restricted edge keep
the same Jordan-side label all along the strict interior of that edge.

The proof uses a fixed transverse translate over the compact subarc
between the two samples.  That compact subarc has positive separation from
all other restricted edges, while a nonzero translate cannot meet the
selected edge itself because the sweep coordinate is unchanged. -/
theorem same_boundedSide_of_same_edge_of_same_transverse_side
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (ed : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport))
    {l₁ u₁ b₁ l₂ u₂ b₂ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hlocal₁ :
      ∀ x ∈
          Submission.SectorLocalSides.graphBand
            k
            (k.circleGraph
              (Submission.SectorRotation.edgeWitness
                S F hsupport hsimple
                  (ed)).1.1)
            (Set.Ioo l₁ u₁) (Set.Ioo (-b₁) b₁),
        (x ∈
              Set.range
                (Submission.FundamentalWalk.jordanCurve
                  S F hsupport hsimple T e) ↔
          k.crossCoord x =
            k.circleGraph
              (Submission.SectorRotation.edgeWitness
                S F hsupport hsimple
                  (ed)).1.1
              (k.sweepCoord x)))
    (hlocal₂ :
      ∀ x ∈
          Submission.SectorLocalSides.graphBand
            k
            (k.circleGraph
              (Submission.SectorRotation.edgeWitness
                S F hsupport hsimple
                  (ed)).1.1)
            (Set.Ioo l₂ u₂) (Set.Ioo (-b₂) b₂),
        (x ∈
              Set.range
                (Submission.FundamentalWalk.jordanCurve
                  S F hsupport hsimple T e) ↔
          k.crossCoord x =
            k.circleGraph
              (Submission.SectorRotation.edgeWitness
                S F hsupport hsimple
                  (ed)).1.1
              (k.sweepCoord x)))
    {x₁ x₂ : Plane}
    (hx₁Sweep :
      k.sweepCoord x₁ ∈
        Set.Ioo
          (k.sweepCoord
            (Submission.SectorRotation.edgeWitness
              S F hsupport hsimple
                (ed)).1.2.1)
          (k.sweepCoord
            (Submission.SectorRotation.edgeWitness
              S F hsupport hsimple
                (ed)).1.2.2))
    (hx₂Sweep :
      k.sweepCoord x₂ ∈
        Set.Ioo
          (k.sweepCoord
            (Submission.SectorRotation.edgeWitness
              S F hsupport hsimple
                (ed)).1.2.1)
          (k.sweepCoord
            (Submission.SectorRotation.edgeWitness
              S F hsupport hsimple
                (ed)).1.2.2))
    (hsame :
      (x₁ ∈
            Submission.SectorLocalSides.graphBand
              k
              (k.circleGraph
                (Submission.SectorRotation.edgeWitness
                  S F hsupport hsimple
                    (ed)).1.1)
              (Set.Ioo l₁ u₁) (Set.Ioo 0 b₁) ∧
        x₂ ∈
            Submission.SectorLocalSides.graphBand
              k
              (k.circleGraph
                (Submission.SectorRotation.edgeWitness
                  S F hsupport hsimple
                    (ed)).1.1)
              (Set.Ioo l₂ u₂) (Set.Ioo 0 b₂)) ∨
      (x₁ ∈
            Submission.SectorLocalSides.graphBand
              k
              (k.circleGraph
                (Submission.SectorRotation.edgeWitness
                  S F hsupport hsimple
                    (ed)).1.1)
              (Set.Ioo l₁ u₁) (Set.Ioo (-b₁) 0) ∧
        x₂ ∈
            Submission.SectorLocalSides.graphBand
              k
              (k.circleGraph
                (Submission.SectorRotation.edgeWitness
                  S F hsupport hsimple
                    (ed)).1.1)
              (Set.Ioo l₂ u₂) (Set.Ioo (-b₂) 0))) :
    (x₁ ∈
          Submission.JordanSignedDistance.boundedSide
            (Set.range
              (Submission.FundamentalWalk.jordanCurve
                S F hsupport hsimple T e)) ↔
      x₂ ∈
          Submission.JordanSignedDistance.boundedSide
            (Set.range
              (Submission.FundamentalWalk.jordanCurve
                S F hsupport hsimple T e))) := by
  let a :=
    Submission.SectorRotation.edgeWitness
      S F hsupport hsimple ed
  let g : ℝ → ℝ := k.circleGraph a.1.1
  let r :=
    Submission.FundamentalWalk.jordanCurve
      S F hsupport hsimple T e
  let L := k.sweepCoord a.1.2.1
  let U := k.sweepCoord a.1.2.2
  let lo := min (k.sweepCoord x₁) (k.sweepCoord x₂)
  let hi := max (k.sweepCoord x₁) (k.sweepCoord x₂)
  letI : PreconnectedSpace (Set.Icc lo hi) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  have haSector :=
    Submission.SectorRotation.edgeWitness_sector
      S F hsupport hsimple k hsector ed
  let base : Set.Icc lo hi → Plane :=
    fun z => k.pointOfCoords z (g z)
  have hzInterior :
      ∀ z : Set.Icc lo hi, (z : ℝ) ∈ Set.Ioo L U := by
    intro z
    constructor
    · exact
        (lt_min
          (by simpa [L, a] using hx₁Sweep.1)
          (by simpa [L, a] using hx₂Sweep.1)).trans_le z.2.1
    · exact
        z.2.2.trans_lt
          (max_lt
            (by simpa [U, a] using hx₁Sweep.2)
            (by simpa [U, a] using hx₂Sweep.2))
  have hbaseContinuous : Continuous base := by
    simpa [Function.comp_def, base, g] using
      k.continuous_pointOfCoords.comp
        (continuous_subtype_val.prodMk
          ((k.continuous_circleGraph a.1.1).comp
            continuous_subtype_val))
  have hbaseInterior :
      ∀ z : Set.Icc lo hi, base z ∈ arcInterior a.1 := by
    intro z
    let zOpen :
        Set.Ioo
          (k.sweepCoord a.1.2.1)
          (k.sweepCoord a.1.2.2) :=
      ⟨z, by simpa [L, U] using hzInterior z⟩
    let zClosed :
        Set.Icc
          (k.sweepCoord a.1.2.1)
          (k.sweepCoord a.1.2.2) :=
      ⟨z, zOpen.2.1.le, zOpen.2.2.le⟩
    have hbaseEq :
        base z =
          Submission.SectorSweep.sweepGraph
            P a.1 a.2 k haSector.1 haSector.2 zClosed := by
      apply k.sweepCoord_crossCoord_injective
      change
        (k.sweepCoord (base z), k.crossCoord (base z)) =
          (k.sweepCoord
              (Submission.SectorSweep.sweepGraph
                P a.1 a.2 k haSector.1 haSector.2 zClosed),
            k.crossCoord
              (Submission.SectorSweep.sweepGraph
                P a.1 a.2 k haSector.1 haSector.2 zClosed))
      apply Prod.ext
      · simp [base, zClosed]
      · dsimp only [base]
        rw [Submission.SectorGeometry.SectorIndex.crossCoord_pointOfCoords]
        simpa [g, zClosed] using
          (Submission.SectorSweep.crossCoord_sweepGraph_eq_circleGraph
              P a.1 a.2 k haSector.1 haSector.2 zClosed).symm
    rw [hbaseEq]
    exact
      Submission.SectorSweep.sweepGraph_mem_arcInterior
        P a.1 a.2 k haSector.1 haSector.2 zOpen
  have hbaseRange :
      ∀ z : Set.Icc lo hi,
        base z ∈
          Set.range
            (Submission.RestrictedDrawing.restrictedEdgePath
              S F hsupport hsimple ed) := by
    intro z
    rw [Submission.RestrictedDrawing.range_restrictedEdgePath]
    have hz := hbaseInterior z
    have hzCarrier :
        base z ∈ arcCarrier a.1 :=
      ⟨hz.1, hz.2.1.le, hz.2.2.le⟩
    simpa [a, Submission.SectorRotation.edgeWitness] using
      hzCarrier
  let otherRanges : Set Plane :=
    ⋃ f :
        ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport),
      if f = ed then ∅
      else
        Set.range
          (Submission.RestrictedDrawing.restrictedEdgePath
            S F hsupport hsimple f)
  have hotherCompact : IsCompact otherRanges := by
    dsimp [otherRanges]
    apply isCompact_iUnion
    intro f
    by_cases hfed : f = ed
    · simp [hfed]
    · simp only [hfed, if_false]
      exact isCompact_range
        (Submission.RestrictedDrawing.restrictedEdgePath
          S F hsupport hsimple f).continuous
  have hbaseOther :
      Disjoint (Set.range base) otherRanges := by
    rw [Set.disjoint_left]
    intro x hxBase hxOther
    obtain ⟨z, rfl⟩ := hxBase
    obtain ⟨f, hxf⟩ := Set.mem_iUnion.1 hxOther
    by_cases hfed : f = ed
    · simp [hfed] at hxf
    · rw [if_neg hfed] at hxf
      have hcommon :=
        Submission.RestrictedDrawing.common_mem_restrictedEdgePath_ranges
            S F hsupport hsimple hembedded (Ne.symm hfed)
              (hbaseRange z) hxf
      have hpoint : base z ∈ P := by
        rcases hcommon.1 with h | h
        · rw [h]
          exact ed.1.out.1.1.2
        · rw [h]
          exact ed.1.out.2.1.2
      exact
        Set.disjoint_left.1
          (arcInterior_disjoint_points P a.2)
          (hbaseInterior z) hpoint
  have hbaseCompact : IsCompact (Set.range base) :=
    isCompact_range hbaseContinuous
  obtain ⟨ρ, hρ, hseparated⟩ :=
    Metric.exists_pos_forall_lt_edist
      hbaseCompact hotherCompact.isClosed hbaseOther
  have hρReal : 0 < (ρ : ℝ) := by
    exact_mod_cast hρ
  let δ := min b₁ (min b₂ (ρ : ℝ)) / 2
  have hminPos : 0 < min b₁ (min b₂ (ρ : ℝ)) :=
    lt_min hb₁ (lt_min hb₂ hρReal)
  have hδ : 0 < δ := by
    dsimp [δ]
    linarith
  have hδb₁ : δ < b₁ := by
    have hle := min_le_left b₁ (min b₂ (ρ : ℝ))
    dsimp [δ]
    linarith
  have hδb₂ : δ < b₂ := by
    have hle :=
      (min_le_right b₁ (min b₂ (ρ : ℝ))).trans
        (min_le_left b₂ (ρ : ℝ))
    dsimp [δ]
    linarith
  have hδρ : δ < (ρ : ℝ) := by
    have hle :=
      (min_le_right b₁ (min b₂ (ρ : ℝ))).trans
        (min_le_right b₂ (ρ : ℝ))
    dsimp [δ]
    linarith
  let track (q : ℝ) : Set.Icc lo hi → Plane :=
    fun z => k.pointOfCoords z (g z + q)
  have htrackContinuous (q : ℝ) : Continuous (track q) := by
    simpa [Function.comp_def, track, g] using
      k.continuous_pointOfCoords.comp
        (continuous_subtype_val.prodMk
          (((k.continuous_circleGraph a.1.1).comp
            continuous_subtype_val).add continuous_const))
  have hbaseTrackDist (q : ℝ) (z : Set.Icc lo hi) :
      dist (base z) (track q z) = |q| := by
    rw [dist_eq_norm]
    have hsub :
        base z - track q z =
          (-q) • Submission.SectorGeometry.radialNormal k.middle := by
      dsimp [base, track, g]
      simp only [SectorIndex.pointOfCoords]
      module
    rw [hsub, norm_smul,
      Submission.SectorGeometry.SectorIndex.norm_radialNormal]
    simp
  have htrackOff :
      ∀ q : ℝ, q ≠ 0 → |q| < (ρ : ℝ) →
        Set.range (track q) ⊆ (Set.range r)ᶜ := by
    intro q hq hqρ y hyTrack hyr
    obtain ⟨z, rfl⟩ := hyTrack
    have hyAll :
        track q z ∈
          ⋃ f :
              ↥(Submission.PlanarSparsity.restrictedEdges
                S F hsupport),
            Set.range
              (Submission.RestrictedDrawing.restrictedEdgePath
                S F hsupport hsimple f) :=
      Submission.FundamentalWalk.range_jordanCurve_subset_all_restrictedEdge_ranges
          S F hsupport hsimple T e
          (by simpa [r] using hyr)
    obtain ⟨f, hyf⟩ := Set.mem_iUnion.1 hyAll
    by_cases hfed : f = ed
    · subst f
      have hyCarrier' := hyf
      rw [Submission.RestrictedDrawing.range_restrictedEdgePath] at hyCarrier'
      have hyCarrier :
          track q z ∈ arcCarrier a.1 := by
        simpa [a, Submission.SectorRotation.edgeWitness] using hyCarrier'
      have hySweep :
          k.sweepCoord (track q z) ∈
            Set.Icc
              (k.sweepCoord a.1.2.1)
              (k.sweepCoord a.1.2.2) := by
        simpa [track, L, U] using
          (show (z : ℝ) ∈ Set.Icc L U from
            ⟨(hzInterior z).1.le, (hzInterior z).2.le⟩)
      have hyGraph :=
        (Submission.SectorSweep.mem_arcCarrier_iff_crossCoord_eq_circleGraph
            P a.1 a.2 k haSector.1 haSector.2 hySweep).1
          hyCarrier
      apply hq
      simpa [track, g] using
        sub_eq_zero.mp
          (show
            k.crossCoord (track q z) -
                g (k.sweepCoord (track q z)) = 0 by
              rw [hyGraph, sub_self])
    · have hyOther : track q z ∈ otherRanges := by
        exact Set.mem_iUnion.2
          ⟨f, by simpa [hfed] using hyf⟩
      have hsep :=
        hseparated (base z) ⟨z, rfl⟩
          (track q z) hyOther
      have hsepReal :
          (ρ : ℝ) < dist (base z) (track q z) := by
        have hsep' := hsep
        rw [ENNReal.coe_nnreal_eq, edist_dist] at hsep'
        exact
          (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
            (show 0 ≤ (ρ : ℝ) by positivity)).1 hsep'
      rw [hbaseTrackDist] at hsepReal
      exact (not_lt_of_ge hsepReal.le) hqρ
  let z₁ : Set.Icc lo hi :=
    ⟨k.sweepCoord x₁, min_le_left _ _, le_max_left _ _⟩
  let z₂ : Set.Icc lo hi :=
    ⟨k.sweepCoord x₂, min_le_right _ _, le_max_right _ _⟩
  have htrackSide (q : ℝ) (hq : q ≠ 0)
      (hqρ : |q| < (ρ : ℝ)) :
      (track q z₁ ∈
            Submission.JordanSignedDistance.boundedSide (Set.range r) ↔
        track q z₂ ∈
            Submission.JordanSignedDistance.boundedSide (Set.range r)) := by
    exact
      Submission.SectorLocalSides.boundedSide_iff_of_mem_preconnected
        r
        (Submission.FundamentalWalk.jordanCurve_continuous
          S F hsupport hsimple T e)
        (Submission.FundamentalWalk.jordanCurve_injective
          S F hsupport hsimple T hembedded e)
        (isPreconnected_range (htrackContinuous q))
        (htrackOff q hq hqρ)
        ⟨z₁, rfl⟩ ⟨z₂, rfl⟩
  rcases hsame with hupper | hlower
  · have htrack₁ :
        track δ z₁ ∈
          Submission.SectorLocalSides.graphBand
            k g (Set.Ioo l₁ u₁) (Set.Ioo 0 b₁) := by
      constructor
      · simpa [track, z₁, g, a] using hupper.1.1
      · simpa [track, g] using ⟨hδ, hδb₁⟩
    have htrack₂ :
        track δ z₂ ∈
          Submission.SectorLocalSides.graphBand
            k g (Set.Ioo l₂ u₂) (Set.Ioo 0 b₂) := by
      constructor
      · simpa [track, z₂, g, a] using hupper.2.1
      · simpa [track, g] using ⟨hδ, hδb₂⟩
    have hfirst :=
      Submission.SectorLocalSides.boundedSide_iff_of_mem_preconnected
        r
        (Submission.FundamentalWalk.jordanCurve_continuous
          S F hsupport hsimple T e)
        (Submission.FundamentalWalk.jordanCurve_injective
          S F hsupport hsimple T hembedded e)
        (Submission.SectorLocalSides.isPreconnected_graphBand
          k (k.continuous_circleGraph a.1.1)
            isPreconnected_Ioo isPreconnected_Ioo)
        (Submission.SectorLocalSides.upperBand_subset_compl
          k g r
            (by simpa [g, r, a] using hlocal₁)
            hb₁)
        (by simpa [g, a] using hupper.1) htrack₁
    have hsecond :=
      Submission.SectorLocalSides.boundedSide_iff_of_mem_preconnected
        r
        (Submission.FundamentalWalk.jordanCurve_continuous
          S F hsupport hsimple T e)
        (Submission.FundamentalWalk.jordanCurve_injective
          S F hsupport hsimple T hembedded e)
        (Submission.SectorLocalSides.isPreconnected_graphBand
          k (k.continuous_circleGraph a.1.1)
            isPreconnected_Ioo isPreconnected_Ioo)
        (Submission.SectorLocalSides.upperBand_subset_compl
          k g r
            (by simpa [g, r, a] using hlocal₂)
            hb₂)
        htrack₂ (by simpa [g, a] using hupper.2)
    have hmiddle :=
      htrackSide δ (ne_of_gt hδ)
        (by simpa [abs_of_pos hδ] using hδρ)
    simpa [r] using hfirst.trans (hmiddle.trans hsecond)
  · have htrack₁ :
        track (-δ) z₁ ∈
          Submission.SectorLocalSides.graphBand
            k g (Set.Ioo l₁ u₁) (Set.Ioo (-b₁) 0) := by
      constructor
      · simpa [track, z₁, g, a] using hlower.1.1
      · simpa [track, g] using ⟨by linarith, by linarith⟩
    have htrack₂ :
        track (-δ) z₂ ∈
          Submission.SectorLocalSides.graphBand
            k g (Set.Ioo l₂ u₂) (Set.Ioo (-b₂) 0) := by
      constructor
      · simpa [track, z₂, g, a] using hlower.2.1
      · simpa [track, g] using ⟨by linarith, by linarith⟩
    have hfirst :=
      Submission.SectorLocalSides.boundedSide_iff_of_mem_preconnected
        r
        (Submission.FundamentalWalk.jordanCurve_continuous
          S F hsupport hsimple T e)
        (Submission.FundamentalWalk.jordanCurve_injective
          S F hsupport hsimple T hembedded e)
        (Submission.SectorLocalSides.isPreconnected_graphBand
          k (k.continuous_circleGraph a.1.1)
            isPreconnected_Ioo isPreconnected_Ioo)
        (Submission.SectorLocalSides.lowerBand_subset_compl
          k g r
            (by simpa [g, r, a] using hlocal₁)
            hb₁)
        (by simpa [g, a] using hlower.1) htrack₁
    have hsecond :=
      Submission.SectorLocalSides.boundedSide_iff_of_mem_preconnected
        r
        (Submission.FundamentalWalk.jordanCurve_continuous
          S F hsupport hsimple T e)
        (Submission.FundamentalWalk.jordanCurve_injective
          S F hsupport hsimple T hembedded e)
        (Submission.SectorLocalSides.isPreconnected_graphBand
          k (k.continuous_circleGraph a.1.1)
            isPreconnected_Ioo isPreconnected_Ioo)
        (Submission.SectorLocalSides.lowerBand_subset_compl
          k g r
            (by simpa [g, r, a] using hlocal₂)
            hb₂)
        htrack₂ (by simpa [g, a] using hlower.2)
    have hmiddle :=
      htrackSide (-δ) (neg_ne_zero.mpr (ne_of_gt hδ))
        (by simpa [abs_of_pos hδ] using hδρ)
    simpa [r] using hfirst.trans (hmiddle.trans hsecond)

end Submission.SectorEdgePropagation
