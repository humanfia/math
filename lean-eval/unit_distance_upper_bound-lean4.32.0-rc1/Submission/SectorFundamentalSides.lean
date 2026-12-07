import Submission.FundamentalWalk
import Submission.SectorLocalSides
import Submission.SectorRotation

namespace Submission.SectorFundamentalSides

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

/-- At the midpoint of the non-tree arc in a fundamental Jordan cycle,
the cycle is exactly one explicit circle graph in a small coordinate box.
The box has also been shrunk to stay strictly inside the arc's sweep
interval. -/
theorem exists_local_graph_model
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    let ee :
        ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport) :=
      ⟨e.1, (Finset.mem_sdiff.1 e.2).1⟩
    let a :=
      Submission.SectorRotation.edgeWitness
        S F hsupport hsimple ee
    ∃ r : Metric.sphere (0 : Plane) 1 → Plane,
      ∃ x₀ : Plane, ∃ l u b : ℝ,
        r =
            Submission.FundamentalWalk.jordanCurve
              S F hsupport hsimple T e ∧
        Continuous r ∧ Function.Injective r ∧
        l < u ∧ 0 < b ∧
        k.sweepCoord x₀ ∈
          Set.Ioo
            (k.sweepCoord a.1.2.1)
            (k.sweepCoord a.1.2.2) ∧
        x₀ ∈ Set.range r ∧
        x₀ ∈
          Submission.SectorLocalSides.graphBand
            k (k.circleGraph a.1.1)
            (Set.Ioo l u) (Set.Ioo (-b) b) ∧
        (∀ x ∈
          Submission.SectorLocalSides.graphBand
            k (k.circleGraph a.1.1)
            (Set.Ioo l u) (Set.Ioo (-b) b),
          (x ∈ Set.range r ↔
            k.crossCoord x =
              k.circleGraph a.1.1 (k.sweepCoord x))) := by
  dsimp only
  let ee :
      ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport) :=
    ⟨e.1, (Finset.mem_sdiff.1 e.2).1⟩
  let a :=
    Submission.SectorRotation.edgeWitness
      S F hsupport hsimple ee
  let L := k.sweepCoord a.1.2.1
  let R := k.sweepCoord a.1.2.2
  have hLR : L < R := by
    simpa [L, R, a, ee] using
      Submission.SectorRotation.edgeWitness_sweepCoord_left_lt_right
        S F hsupport hsimple k hsector ee
  let u₀ := (L + R) / 2
  have hu₀L : L < u₀ := by
    dsimp [u₀]
    linarith
  have hu₀R : u₀ < R := by
    dsimp [u₀]
    linarith
  let u₀Ioo : Set.Ioo L R := ⟨u₀, hu₀L, hu₀R⟩
  let u₀Icc : Set.Icc L R :=
    ⟨u₀, hu₀L.le, hu₀R.le⟩
  have haSector :=
    Submission.SectorRotation.edgeWitness_sector
      S F hsupport hsimple k hsector ee
  let x₀ : Plane :=
    Submission.SectorSweep.sweepGraph
      P a.1 a.2 k haSector.1 haSector.2 u₀Icc
  have hx₀Sweep : k.sweepCoord x₀ = u₀ := by
    simp [x₀, u₀Icc, L, R]
  have hx₀Graph :
      k.crossCoord x₀ = k.circleGraph a.1.1 u₀ := by
    simpa [x₀, u₀Icc, L, R] using
      Submission.SectorSweep.crossCoord_sweepGraph_eq_circleGraph
        P a.1 a.2 k haSector.1 haSector.2 u₀Icc
  have hx₀Interior : x₀ ∈ arcInterior a.1 := by
    simpa [x₀, u₀Ioo, u₀Icc, L, R] using
      Submission.SectorSweep.sweepGraph_mem_arcInterior
        P a.1 a.2 k haSector.1 haSector.2 u₀Ioo
  have hx₀Carrier : x₀ ∈ arcCarrier a.1 :=
    ⟨hx₀Interior.1, hx₀Interior.2.1.le, hx₀Interior.2.2.le⟩
  let p :=
    Submission.FundamentalWalk.forestPath
      S F hsupport hsimple T e
  let q :=
    Submission.FundamentalWalk.closingPath
      S F hsupport hsimple T e
  let r :=
    Submission.FundamentalWalk.jordanCurve
      S F hsupport hsimple T e
  have hpq :
      Set.range p ∩ Set.range q ⊆
        {(e.1.out.1.1 : Plane), (e.1.out.2.1 : Plane)} := by
    simpa [p, q] using
      Submission.FundamentalWalk.forestPath_inter_closingPath
        S F hsupport hsimple T hembedded e
  have hrContinuous : Continuous r := by
    simpa [r] using
      Submission.FundamentalWalk.jordanCurve_continuous
        S F hsupport hsimple T e
  have hrInjective : Function.Injective r := by
    simpa [r] using
      Submission.FundamentalWalk.jordanCurve_injective
        S F hsupport hsimple T hembedded e
  have hrange :
      Set.range r = Set.range p ∪ Set.range q := by
    simpa [r, p, q] using
      Submission.FundamentalWalk.range_jordanCurve
        S F hsupport hsimple T e
  have hx₀q : x₀ ∈ Set.range q := by
    dsimp [q]
    rw [Submission.FundamentalWalk.closingPath,
      Submission.RestrictedDrawing.range_restrictedEdgePath]
    simpa [a, ee, Submission.SectorRotation.edgeWitness] using
      hx₀Carrier
  have hx₀Left : x₀ ≠ a.1.2.1 := by
    intro h
    have hcoord := hx₀Sweep
    rw [h] at hcoord
    exact (ne_of_lt hu₀L) hcoord
  have hx₀Right : x₀ ≠ a.1.2.2 := by
    intro h
    have hcoord := hx₀Sweep
    rw [h] at hcoord
    exact (ne_of_gt hu₀R) hcoord
  have hout₁ :
      (e.1.out.1.1 : Plane) = a.1.2.1 ∨
        (e.1.out.1.1 : Plane) = a.1.2.2 := by
    simpa [a, ee] using
      Submission.SectorRotation.edgeWitness_endpoint
        S F hsupport hsimple ee e.1.out.1
          (by
            simpa [ee] using
              (Sym2.mem_toFinset.2 (Sym2.out_fst_mem e.1)))
  have hout₂ :
      (e.1.out.2.1 : Plane) = a.1.2.1 ∨
        (e.1.out.2.1 : Plane) = a.1.2.2 := by
    simpa [a, ee] using
      Submission.SectorRotation.edgeWitness_endpoint
        S F hsupport hsimple ee e.1.out.2
          (by
            simpa [ee] using
              (Sym2.mem_toFinset.2 (Sym2.out_snd_mem e.1)))
  have hx₀Out₁ : x₀ ≠ (e.1.out.1.1 : Plane) := by
    intro h
    rcases hout₁ with hout₁ | hout₁
    · exact hx₀Left (h.trans hout₁)
    · exact hx₀Right (h.trans hout₁)
  have hx₀Out₂ : x₀ ≠ (e.1.out.2.1 : Plane) := by
    intro h
    rcases hout₂ with hout₂ | hout₂
    · exact hx₀Left (h.trans hout₂)
    · exact hx₀Right (h.trans hout₂)
  have hx₀NotP : x₀ ∉ Set.range p := by
    intro hx₀p
    have hendpoints := hpq ⟨hx₀p, hx₀q⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hendpoints
    exact hendpoints.elim hx₀Out₁ hx₀Out₂
  have hopenP : IsOpen (Set.range p)ᶜ :=
    (isCompact_range p.continuous).isClosed.isOpen_compl
  obtain ⟨ε, hε, hballP⟩ :=
    Metric.isOpen_iff.1 hopenP x₀ hx₀NotP
  have hx₀Coords :
      k.pointOfCoords u₀ (k.circleGraph a.1.1 u₀) = x₀ := by
    calc
      k.pointOfCoords u₀ (k.circleGraph a.1.1 u₀) =
          k.pointOfCoords (k.sweepCoord x₀) (k.crossCoord x₀) := by
        rw [hx₀Sweep, hx₀Graph]
      _ = x₀ := k.pointOfCoords_sweepCoord_crossCoord x₀
  obtain ⟨a₀, ha₀, b, hb, hboxBall⟩ :=
    Submission.SectorLocalSides.exists_graphBand_subset_ball
      k (k.continuous_circleGraph a.1.1) u₀ hε
  have hboxBall' :
      Submission.SectorLocalSides.graphBand
          k (k.circleGraph a.1.1)
          (Set.Ioo (u₀ - a₀) (u₀ + a₀))
          (Set.Ioo (-b) b) ⊆
        Metric.ball x₀ ε := by
    simpa [hx₀Coords] using hboxBall
  let δL := (u₀ - L) / 2
  let δR := (R - u₀) / 2
  have hδL : 0 < δL := by
    dsimp [δL]
    linarith
  have hδR : 0 < δR := by
    dsimp [δR]
    linarith
  let width := min a₀ (min δL δR)
  have hwidth : 0 < width := by
    exact lt_min ha₀ (lt_min hδL hδR)
  have hwidthA : width ≤ a₀ :=
    min_le_left _ _
  have hwidthL : width ≤ δL :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hwidthR : width ≤ δR :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hsmallBig :
      Set.Ioo (u₀ - width) (u₀ + width) ⊆
        Set.Ioo (u₀ - a₀) (u₀ + a₀) := by
    intro z hz
    rcases hz with ⟨hzL, hzR⟩
    constructor <;> linarith
  have hsmallSweep :
      Set.Ioo (u₀ - width) (u₀ + width) ⊆
        Set.Icc L R := by
    intro z hz
    rcases hz with ⟨hzL, hzR⟩
    constructor <;> dsimp [δL, δR] at hwidthL hwidthR <;> linarith
  have hsmallBall :
      Submission.SectorLocalSides.graphBand
          k (k.circleGraph a.1.1)
          (Set.Ioo (u₀ - width) (u₀ + width))
          (Set.Ioo (-b) b) ⊆
        Metric.ball x₀ ε := by
    exact
      (Submission.SectorLocalSides.graphBand_mono
        k (k.circleGraph a.1.1) hsmallBig (fun _ hz => hz)).trans
          hboxBall'
  have hx₀Range : x₀ ∈ Set.range r := by
    rw [hrange]
    exact Or.inr hx₀q
  have hx₀Box :
      x₀ ∈
        Submission.SectorLocalSides.graphBand
          k (k.circleGraph a.1.1)
          (Set.Ioo (u₀ - width) (u₀ + width))
          (Set.Ioo (-b) b) := by
    constructor
    · rw [hx₀Sweep]
      exact ⟨by linarith, by linarith⟩
    · rw [hx₀Graph, hx₀Sweep]
      exact ⟨by linarith, by linarith⟩
  refine
    ⟨r, x₀, u₀ - width, u₀ + width, b,
      rfl,
      hrContinuous, hrInjective, by linarith, hb,
      by simpa [hx₀Sweep, L, R] using And.intro hu₀L hu₀R,
      hx₀Range, hx₀Box, ?_⟩
  intro x hxBox
  have hxSweep :
      k.sweepCoord x ∈ Set.Icc L R :=
    hsmallSweep hxBox.1
  have hxNotP : x ∉ Set.range p :=
    hballP (hsmallBall hxBox)
  have hxCarrierIff :
      x ∈ arcCarrier a.1 ↔
        k.crossCoord x =
          k.circleGraph a.1.1 (k.sweepCoord x) := by
    exact
      Submission.SectorSweep.mem_arcCarrier_iff_crossCoord_eq_circleGraph
          P a.1 a.2 k haSector.1 haSector.2
          (by simpa [L, R] using hxSweep)
  rw [hrange]
  constructor
  · intro hx
    rcases hx with hxp | hxq
    · exact False.elim (hxNotP hxp)
    · apply hxCarrierIff.1
      have hxq' :
          x ∈ Set.range
            (Submission.RestrictedDrawing.restrictedEdgePath
              S F hsupport hsimple ee) := by
        simpa [q, Submission.FundamentalWalk.closingPath] using hxq
      rw [Submission.RestrictedDrawing.range_restrictedEdgePath
        S F hsupport hsimple ee] at hxq'
      simpa [a, Submission.SectorRotation.edgeWitness] using hxq'
  · intro hxGraph
    apply Or.inr
    have hxCarrier := hxCarrierIff.2 hxGraph
    have hxq' :
        x ∈ Set.range
          (Submission.RestrictedDrawing.restrictedEdgePath
            S F hsupport hsimple ee) := by
      rw [Submission.RestrictedDrawing.range_restrictedEdgePath
        S F hsupport hsimple ee]
      simpa [a, Submission.SectorRotation.edgeWitness] using hxCarrier
    simpa [q, Submission.FundamentalWalk.closingPath] using hxq'

/-- The two transverse points obtained by moving a half-band above and
below the midpoint of the non-tree arc lie off the fundamental Jordan
curve and on its two opposite complementary sides. -/
theorem exists_opposite_fundamental_side_samples
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    let r :=
      Submission.FundamentalWalk.jordanCurve
        S F hsupport hsimple T e
    ∃ xUpper xLower : Plane,
      Continuous r ∧ Function.Injective r ∧
      xUpper ∈ (Set.range r)ᶜ ∧
      xLower ∈ (Set.range r)ᶜ ∧
      (xUpper ∈
          Submission.JordanSignedDistance.boundedSide (Set.range r) ↔
        xLower ∉
          Submission.JordanSignedDistance.boundedSide (Set.range r)) := by
  dsimp only
  let ee :
      ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport) :=
    ⟨e.1, (Finset.mem_sdiff.1 e.2).1⟩
  let a :=
    Submission.SectorRotation.edgeWitness
      S F hsupport hsimple ee
  obtain ⟨r, x₀, l, u, b, hr, hcont, hinj, _hlu, hb,
      _hx₀sweep, hx₀range, hx₀full, hlocal⟩ :=
    exists_local_graph_model
      S F hsupport hsimple k hsector hembedded T e
  subst r
  let r :=
    Submission.FundamentalWalk.jordanCurve
      S F hsupport hsimple T e
  let g : ℝ → ℝ := k.circleGraph a.1.1
  let xUpper : Plane :=
    k.pointOfCoords (k.sweepCoord x₀)
      (g (k.sweepCoord x₀) + b / 2)
  let xLower : Plane :=
    k.pointOfCoords (k.sweepCoord x₀)
      (g (k.sweepCoord x₀) - b / 2)
  have hxUpper :
      xUpper ∈
        Submission.SectorLocalSides.graphBand
          k g (Set.Ioo l u) (Set.Ioo 0 b) := by
    constructor
    · simpa [xUpper] using hx₀full.1
    · simp only [xUpper, g, k.sweepCoord_pointOfCoords,
        k.crossCoord_pointOfCoords]
      constructor <;> linarith
  have hxLower :
      xLower ∈
        Submission.SectorLocalSides.graphBand
          k g (Set.Ioo l u) (Set.Ioo (-b) 0) := by
    constructor
    · simpa [xLower] using hx₀full.1
    · simp only [xLower, g, k.sweepCoord_pointOfCoords,
        k.crossCoord_pointOfCoords]
      constructor <;> linarith
  have hlocal' :
      ∀ x ∈
          Submission.SectorLocalSides.graphBand
            k g (Set.Ioo l u) (Set.Ioo (-b) b),
        (x ∈ Set.range r ↔
          k.crossCoord x = g (k.sweepCoord x)) := by
    simpa [g, a, ee] using hlocal
  have hxUpperOff :
      xUpper ∈ (Set.range r)ᶜ :=
    Submission.SectorLocalSides.upperBand_subset_compl
      k g r hlocal' hb hxUpper
  have hxLowerOff :
      xLower ∈ (Set.range r)ᶜ :=
    Submission.SectorLocalSides.lowerBand_subset_compl
      k g r hlocal' hb hxLower
  refine
    ⟨xUpper, xLower, hcont, hinj,
      hxUpperOff, hxLowerOff, ?_⟩
  exact
    Submission.SectorLocalSides.boundedSide_upper_iff_lower_not_of_mem_range
        k (k.continuous_circleGraph a.1.1)
        r hcont hinj hb hlocal' hx₀range
        (by simpa [g] using hx₀full)
        hxUpper hxLower

end Submission.SectorFundamentalSides
