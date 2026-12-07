import Submission.JordanFrontier
import Submission.JordanExterior
import Submission.JordanLoops
import Submission.SectorSweep

namespace Submission.SectorLocalSides

open scoped Topology
open Set
open Submission.SectorGeometry

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A band described in fixed-sector coordinates around the graph of `g`.
The second set controls the signed transverse displacement from the graph. -/
def graphBand (k : SectorIndex) (g : ℝ → ℝ)
    (U T : Set ℝ) : Set Plane :=
  {x |
    k.sweepCoord x ∈ U ∧
      k.crossCoord x - g (k.sweepCoord x) ∈ T}

/-- The coordinate parametrization of a graph band. -/
noncomputable def graphBandMap
    (k : SectorIndex) (g : ℝ → ℝ) (p : ℝ × ℝ) : Plane :=
  k.pointOfCoords p.1 (g p.1 + p.2)

lemma continuous_graphBandMap
    (k : SectorIndex) {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (graphBandMap k g) := by
  unfold graphBandMap SectorIndex.pointOfCoords
  fun_prop

/-- A graph band is exactly the image of its horizontal and vertical
coordinate sets. -/
lemma graphBand_eq_image
    (k : SectorIndex) (g : ℝ → ℝ) (U T : Set ℝ) :
    graphBand k g U T =
      graphBandMap k g '' (U ×ˢ T) := by
  ext x
  constructor
  · intro hx
    refine
      ⟨(k.sweepCoord x,
          k.crossCoord x - g (k.sweepCoord x)),
        hx, ?_⟩
    apply k.sweepCoord_crossCoord_injective
    apply Prod.ext
    · simp [graphBandMap]
    · simp [graphBandMap]
  · rintro ⟨p, hp, rfl⟩
    constructor
    · simpa [graphBandMap] using hp.1
    · simpa [graphBandMap] using hp.2

lemma isPreconnected_graphBand
    (k : SectorIndex) {g : ℝ → ℝ} (hg : Continuous g)
    {U T : Set ℝ} (hU : IsPreconnected U)
    (hT : IsPreconnected T) :
    IsPreconnected (graphBand k g U T) := by
  rw [graphBand_eq_image]
  exact
    (hU.prod hT).image (graphBandMap k g)
      (continuous_graphBandMap k hg).continuousOn

lemma isOpen_graphBand
    (k : SectorIndex) {g : ℝ → ℝ} (hg : Continuous g)
    {U T : Set ℝ} (hU : IsOpen U) (hT : IsOpen T) :
    IsOpen (graphBand k g U T) := by
  change
    IsOpen
      ((fun x : Plane => k.sweepCoord x) ⁻¹' U ∩
        (fun x : Plane =>
          k.crossCoord x - g (k.sweepCoord x)) ⁻¹' T)
  apply IsOpen.inter
  · exact hU.preimage k.continuous_sweepCoord
  · apply hT.preimage
    exact k.continuous_crossCoord.sub
      (hg.comp k.continuous_sweepCoord)

lemma graphBand_mono
    (k : SectorIndex) (g : ℝ → ℝ)
    {U U' T T' : Set ℝ}
    (hU : U ⊆ U') (hT : T ⊆ T') :
    graphBand k g U T ⊆ graphBand k g U' T' :=
  fun _ hx => ⟨hU hx.1, hT hx.2⟩

/-- A sufficiently narrow graph box around a graph point lies in any
prescribed metric ball around that point. -/
lemma exists_graphBand_subset_ball
    (k : SectorIndex) {g : ℝ → ℝ} (hg : Continuous g)
    (u₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a > 0, ∃ b > 0,
      graphBand k g (Set.Ioo (u₀ - a) (u₀ + a))
          (Set.Ioo (-b) b) ⊆
        Metric.ball (k.pointOfCoords u₀ (g u₀)) ε := by
  let ψ := graphBandMap k g
  let x₀ := k.pointOfCoords u₀ (g u₀)
  have hbase :
      (u₀, (0 : ℝ)) ∈
        ψ ⁻¹' Metric.ball x₀ ε := by
    change ψ (u₀, (0 : ℝ)) ∈ Metric.ball x₀ ε
    have hψ : ψ (u₀, (0 : ℝ)) = x₀ := by
      simp [ψ, x₀, graphBandMap]
    rw [hψ]
    exact Metric.mem_ball_self hε
  have hpre :
      ψ ⁻¹' Metric.ball x₀ ε ∈ 𝓝 (u₀, (0 : ℝ)) := by
    exact
      (Metric.isOpen_ball.preimage
        (continuous_graphBandMap k hg)).mem_nhds hbase
  obtain ⟨U, hU, V, hV, hUV⟩ :=
    mem_nhds_prod_iff.1 hpre
  obtain ⟨a, ha, haU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨b, hb, hbV⟩ := Metric.mem_nhds_iff.1 hV
  refine ⟨a, ha, b, hb, ?_⟩
  rw [graphBand_eq_image]
  rintro _ ⟨p, hp, rfl⟩
  apply hUV
  constructor
  · apply haU
    simpa only [Real.ball_eq_Ioo] using hp.1
  · apply hbV
    simpa only [Real.ball_zero_eq_Ioo] using hp.2

/-- Bounded-side membership is unchanged on any preconnected subset of a
Jordan-curve complement. -/
lemma boundedSide_iff_of_mem_preconnected
    (r : Metric.sphere (0 : Plane) 1 → Plane)
    (hcont : Continuous r) (hinj : Function.Injective r)
    {A : Set Plane} (hA : IsPreconnected A)
    (hAoff : A ⊆ (Set.range r)ᶜ)
    {x y : Plane} (hx : x ∈ A) (hy : y ∈ A) :
    x ∈ Submission.JordanSignedDistance.boundedSide (Set.range r) ↔
      y ∈ Submission.JordanSignedDistance.boundedSide (Set.range r) := by
  have hxy :
      connectedComponentIn (Set.range r)ᶜ x =
        connectedComponentIn (Set.range r)ᶜ y := by
    apply connectedComponentIn_eq
    exact
      hA.subset_connectedComponentIn hx hAoff hy
  exact
    (Submission.JordanFrontier.connectedComponentIn_eq_iff_boundedSide
      r hcont hinj (hAoff hx) (hAoff hy)).1 hxy

/-- Two points on one transverse coordinate line have the same Jordan-side
label whenever the whole vertical segment between them avoids the curve. -/
lemma boundedSide_iff_of_vertical_segment
    (k : SectorIndex)
    (r : Metric.sphere (0 : Plane) 1 → Plane)
    (hcont : Continuous r)
    (u v w : ℝ)
    (hoff :
      ∀ t : unitInterval,
        k.pointOfCoords u ((Path.segment v w) t) ∉ Set.range r) :
    k.pointOfCoords u v ∈
          Submission.JordanSignedDistance.boundedSide (Set.range r) ↔
      k.pointOfCoords u w ∈
          Submission.JordanSignedDistance.boundedSide (Set.range r) := by
  let φ : ℝ → Plane := fun z => k.pointOfCoords u z
  have hφ : Continuous φ := by
    unfold φ SectorIndex.pointOfCoords
    fun_prop
  let p : Path (k.pointOfCoords u v) (k.pointOfCoords u w) :=
    (Path.segment v w).map hφ
  have hp : Disjoint (Set.range p) (Set.range r) := by
    rw [Set.disjoint_left]
    intro x hx hxr
    obtain ⟨t, rfl⟩ := hx
    exact hoff t (by simpa [p, φ] using hxr)
  exact
    Submission.JordanLoops.path_endpoints_same_boundedSide_of_disjoint
      r hcont p hp

/-- Fixed sweep-coordinate parametrization carries a real line segment to
the corresponding planar line segment. -/
lemma pointOfCoords_segment
    (k : SectorIndex) (u v w : ℝ) (t : unitInterval) :
    k.pointOfCoords u ((Path.segment v w) t) =
      Path.segment (k.pointOfCoords u v) (k.pointOfCoords u w) t := by
  change
    k.pointOfCoords u (AffineMap.lineMap v w (t : ℝ)) =
      AffineMap.lineMap (k.pointOfCoords u v)
        (k.pointOfCoords u w) (t : ℝ)
  rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
  unfold SectorIndex.pointOfCoords
  module

/-- Two points on one transverse coordinate line have the same Jordan-side
label when they lie in the same one of the three regions cut out by two
ordered local graph branches. -/
lemma boundedSide_iff_of_same_vertical_two_graph_region
    (k : SectorIndex)
    {gLower gUpper : ℝ → ℝ}
    (r : Metric.sphere (0 : Plane) 1 → Plane)
    (hcont : Continuous r)
    {center : Plane} {ε lBound uBound u z₁ z₂ : ℝ}
    (hz₁Ball :
      k.pointOfCoords u z₁ ∈ Metric.ball center ε)
    (hz₂Ball :
      k.pointOfCoords u z₂ ∈ Metric.ball center ε)
    (hu : u ∈ Set.Ioo lBound uBound)
    (hlocal :
      ∀ x ∈ Metric.ball center ε,
        k.sweepCoord x ∈ Set.Ioo lBound uBound →
        (x ∈ Set.range r ↔
          k.crossCoord x = gLower (k.sweepCoord x) ∨
          k.crossCoord x = gUpper (k.sweepCoord x)))
    (horder : gLower u < gUpper u)
    (hregion :
      (z₁ < gLower u ∧ z₂ < gLower u) ∨
      (gLower u < z₁ ∧ z₁ < gUpper u ∧
        gLower u < z₂ ∧ z₂ < gUpper u) ∨
      (gUpper u < z₁ ∧ gUpper u < z₂)) :
    k.pointOfCoords u z₁ ∈
          Submission.JordanSignedDistance.boundedSide (Set.range r) ↔
      k.pointOfCoords u z₂ ∈
          Submission.JordanSignedDistance.boundedSide (Set.range r) := by
  apply boundedSide_iff_of_vertical_segment k r hcont u z₁ z₂
  intro t htRange
  have htBall :
      k.pointOfCoords u ((Path.segment z₁ z₂) t) ∈
        Metric.ball center ε := by
    rw [pointOfCoords_segment]
    apply
      (convex_ball center ε).segment_subset hz₁Ball hz₂Ball
    rw [← Path.range_segment]
    exact ⟨t, rfl⟩
  have htSweep :
      k.sweepCoord
          (k.pointOfCoords u ((Path.segment z₁ z₂) t)) ∈
        Set.Ioo lBound uBound := by
    simpa using hu
  have htCurve :=
    (hlocal _ htBall htSweep).1 htRange
  simp only [k.sweepCoord_pointOfCoords,
    k.crossCoord_pointOfCoords] at htCurve
  have htSegment :
      (Path.segment z₁ z₂) t ∈ Set.uIcc z₁ z₂ := by
    rw [← segment_eq_uIcc z₁ z₂, ← Path.range_segment]
    exact ⟨t, rfl⟩
  rcases Set.mem_uIcc.1 htSegment with ht | ht <;>
    rcases hregion with hbelow | hmiddle | habove <;>
    rcases htCurve with htLower | htUpper <;>
    linarith

/-- The eventual Jordan-side label immediately above the graph at one
sweep coordinate.  The existential width makes this independent of the
particular graph box later used to witness the local chart. -/
def EventuallyUpperBounded
    (k : SectorIndex) (g : ℝ → ℝ)
    (r : Metric.sphere (0 : Plane) 1 → Plane) (u : ℝ) : Prop :=
  ∃ ε > 0, ∀ δ : ℝ, 0 < δ → δ < ε →
    k.pointOfCoords u (g u + δ) ∈
      Submission.JordanSignedDistance.boundedSide (Set.range r)

/-- The corresponding eventual label immediately below a graph arc. -/
def EventuallyLowerBounded
    (k : SectorIndex) (g : ℝ → ℝ)
    (r : Metric.sphere (0 : Plane) 1 → Plane) (u : ℝ) : Prop :=
  ∃ ε > 0, ∀ δ : ℝ, 0 < δ → δ < ε →
    k.pointOfCoords u (g u - δ) ∈
      Submission.JordanSignedDistance.boundedSide (Set.range r)

/-- A point of a graph band with positive displacement is not on a curve
which agrees locally with the zero-displacement graph. -/
lemma upperBand_subset_compl
    (k : SectorIndex) (g : ℝ → ℝ)
    (r : Metric.sphere (0 : Plane) 1 → Plane)
    {l u b : ℝ}
    (hlocal :
      ∀ x ∈ graphBand k g (Set.Ioo l u) (Set.Ioo (-b) b),
        (x ∈ Set.range r ↔
          k.crossCoord x = g (k.sweepCoord x)))
    (hb : 0 < b) :
    graphBand k g (Set.Ioo l u) (Set.Ioo 0 b) ⊆
      (Set.range r)ᶜ := by
  intro x hx hxr
  have hxFull :
      x ∈ graphBand k g (Set.Ioo l u) (Set.Ioo (-b) b) := by
    refine ⟨hx.1, ?_⟩
    exact ⟨by linarith [hb, hx.2.1], hx.2.2⟩
  have hzero := (hlocal x hxFull).1 hxr
  exact (ne_of_gt hx.2.1) (sub_eq_zero.mpr hzero)

/-- Within one exact graph chart, the eventual side immediately above the
graph is independent of the sweep coordinate.  This is the local
propagation step used when the fundamental cycle is covered by overlapping
graph boxes. -/
lemma eventuallyUpperBounded_iff_of_mem_chart
    (k : SectorIndex) {g : ℝ → ℝ} (hg : Continuous g)
    (r : Metric.sphere (0 : Plane) 1 → Plane)
    (hcont : Continuous r) (hinj : Function.Injective r)
    {l u b s t : ℝ} (hb : 0 < b)
    (hlocal :
      ∀ x ∈ graphBand k g (Set.Ioo l u) (Set.Ioo (-b) b),
        (x ∈ Set.range r ↔
          k.crossCoord x = g (k.sweepCoord x)))
    (hs : s ∈ Set.Ioo l u) (ht : t ∈ Set.Ioo l u) :
    EventuallyUpperBounded k g r s ↔
      EventuallyUpperBounded k g r t := by
  have hupperOff :
      graphBand k g (Set.Ioo l u) (Set.Ioo 0 b) ⊆
        (Set.range r)ᶜ :=
    upperBand_subset_compl k g r hlocal hb
  have hupperPreconnected :
      IsPreconnected
        (graphBand k g (Set.Ioo l u) (Set.Ioo 0 b)) :=
    isPreconnected_graphBand k hg
      isPreconnected_Ioo isPreconnected_Ioo
  have htransport :
      ∀ {v w : ℝ}, v ∈ Set.Ioo l u → w ∈ Set.Ioo l u →
        EventuallyUpperBounded k g r v →
          EventuallyUpperBounded k g r w := by
    intro v w hv hw hvSide
    obtain ⟨ε, hε, hside⟩ := hvSide
    let δ : ℝ := min ε b / 2
    have hmin : 0 < min ε b := lt_min hε hb
    have hδ : 0 < δ := by
      dsimp [δ]
      linarith
    have hδε : δ < ε := by
      dsimp [δ]
      linarith [min_le_left ε b]
    have hδb : δ < b := by
      dsimp [δ]
      linarith [min_le_right ε b]
    let xv : Plane := k.pointOfCoords v (g v + δ)
    have hxv :
        xv ∈ graphBand k g (Set.Ioo l u) (Set.Ioo 0 b) := by
      constructor
      · simpa [xv] using hv
      · simpa [xv] using (show δ ∈ Set.Ioo 0 b from ⟨hδ, hδb⟩)
    have hxvSide :
        xv ∈
          Submission.JordanSignedDistance.boundedSide (Set.range r) := by
      simpa [xv] using hside δ hδ hδε
    refine ⟨b, hb, ?_⟩
    intro η hη hηb
    let xw : Plane := k.pointOfCoords w (g w + η)
    have hxw :
        xw ∈ graphBand k g (Set.Ioo l u) (Set.Ioo 0 b) := by
      constructor
      · simpa [xw] using hw
      · simpa [xw] using
          (show η ∈ Set.Ioo 0 b from ⟨hη, hηb⟩)
    have hsame :
        (xv ∈
              Submission.JordanSignedDistance.boundedSide (Set.range r) ↔
          xw ∈
              Submission.JordanSignedDistance.boundedSide (Set.range r)) :=
      boundedSide_iff_of_mem_preconnected
        r hcont hinj hupperPreconnected hupperOff hxv hxw
    exact hsame.1 hxvSide
  exact
    ⟨htransport hs ht, htransport ht hs⟩

/-- In an exact chart, the eventual upper-side label can be read at any
one positive displacement still inside the chart. -/
lemma eventuallyUpperBounded_iff_sample
    (k : SectorIndex) {g : ℝ → ℝ} (hg : Continuous g)
    (r : Metric.sphere (0 : Plane) 1 → Plane)
    (hcont : Continuous r) (hinj : Function.Injective r)
    {l u b s δ : ℝ} (hb : 0 < b)
    (hlocal :
      ∀ x ∈ graphBand k g (Set.Ioo l u) (Set.Ioo (-b) b),
        (x ∈ Set.range r ↔
          k.crossCoord x = g (k.sweepCoord x)))
    (hs : s ∈ Set.Ioo l u) (hδ : 0 < δ) (hδb : δ < b) :
    EventuallyUpperBounded k g r s ↔
      k.pointOfCoords s (g s + δ) ∈
        Submission.JordanSignedDistance.boundedSide (Set.range r) := by
  let upper :=
    graphBand k g (Set.Ioo l u) (Set.Ioo 0 b)
  have hupperOff : upper ⊆ (Set.range r)ᶜ :=
    upperBand_subset_compl k g r hlocal hb
  have hupperPre : IsPreconnected upper :=
    isPreconnected_graphBand k hg
      isPreconnected_Ioo isPreconnected_Ioo
  let xδ : Plane := k.pointOfCoords s (g s + δ)
  have hxδ : xδ ∈ upper := by
    constructor
    · simpa [xδ, upper] using hs
    · simpa [xδ, upper] using
        (show δ ∈ Set.Ioo 0 b from ⟨hδ, hδb⟩)
  constructor
  · rintro ⟨ε, hε, hside⟩
    let η : ℝ := min ε b / 2
    have hmin : 0 < min ε b := lt_min hε hb
    have hη : 0 < η := by
      dsimp [η]
      linarith
    have hηε : η < ε := by
      dsimp [η]
      linarith [min_le_left ε b]
    have hηb : η < b := by
      dsimp [η]
      linarith [min_le_right ε b]
    let xη : Plane := k.pointOfCoords s (g s + η)
    have hxη : xη ∈ upper := by
      constructor
      · simpa [xη, upper] using hs
      · simpa [xη, upper] using
          (show η ∈ Set.Ioo 0 b from ⟨hη, hηb⟩)
    have hxηSide :
        xη ∈
          Submission.JordanSignedDistance.boundedSide (Set.range r) := by
      simpa [xη] using hside η hη hηε
    exact
      (boundedSide_iff_of_mem_preconnected
        r hcont hinj hupperPre hupperOff hxη hxδ).1 hxηSide
  · intro hxδSide
    refine ⟨b, hb, ?_⟩
    intro η hη hηb
    let xη : Plane := k.pointOfCoords s (g s + η)
    have hxη : xη ∈ upper := by
      constructor
      · simpa [xη, upper] using hs
      · simpa [xη, upper] using
          (show η ∈ Set.Ioo 0 b from ⟨hη, hηb⟩)
    exact
      (boundedSide_iff_of_mem_preconnected
        r hcont hinj hupperPre hupperOff hxδ hxη).1 hxδSide

/-- If every point of an open sweep interval has an exact local graph
chart, the eventual upper-side label is unchanged on the whole interval.
The proof packages chart overlap as a locally fixed `Prop`-valued
function and then uses preconnectedness of the interval. -/
lemma eventuallyUpperBounded_iff_of_locally_graph_on_Ioo
    (k : SectorIndex) {g : ℝ → ℝ} (hg : Continuous g)
    (r : Metric.sphere (0 : Plane) 1 → Plane)
    (hcont : Continuous r) (hinj : Function.Injective r)
    {L R s t : ℝ}
    (hcharts :
      ∀ v ∈ Set.Ioo L R,
        ∃ a > 0, ∃ b > 0,
          ∀ x ∈
              graphBand k g
                (Set.Ioo (v - a) (v + a)) (Set.Ioo (-b) b),
            (x ∈ Set.range r ↔
              k.crossCoord x = g (k.sweepCoord x)))
    (hs : s ∈ Set.Ioo L R) (ht : t ∈ Set.Ioo L R) :
    EventuallyUpperBounded k g r s ↔
      EventuallyUpperBounded k g r t := by
  let I : Set ℝ := Set.Ioo L R
  let side : ↥I → Prop :=
    fun v => EventuallyUpperBounded k g r v.1
  have hside : IsLocallyConstant side := by
    rw [IsLocallyConstant.iff_exists_open]
    intro v
    obtain ⟨a, ha, b, hb, hlocal⟩ :=
      hcharts v.1 v.2
    let U : Set ↥I :=
      ((fun z : ↥I => (z.1 : ℝ)) ⁻¹'
        Set.Ioo (v.1 - a) (v.1 + a))
    refine
      ⟨U, isOpen_Ioo.preimage continuous_subtype_val,
        ?_, ?_⟩
    · change v.1 ∈ Set.Ioo (v.1 - a) (v.1 + a)
      exact ⟨by linarith, by linarith⟩
    · intro w hw
      apply propext
      change
        EventuallyUpperBounded k g r w.1 ↔
          EventuallyUpperBounded k g r v.1
      change w.1 ∈ Set.Ioo (v.1 - a) (v.1 + a) at hw
      exact
        eventuallyUpperBounded_iff_of_mem_chart
          (s := w.1) (t := v.1)
          k hg r hcont hinj hb hlocal hw
            ⟨sub_lt_self _ ha, lt_add_of_pos_right _ ha⟩
  letI : PreconnectedSpace ↥I :=
    Subtype.preconnectedSpace isPreconnected_Ioo
  change side ⟨s, hs⟩ ↔ side ⟨t, ht⟩
  rw [hside.apply_eq_of_preconnectedSpace
    (⟨s, hs⟩ : ↥I) (⟨t, ht⟩ : ↥I)]

/-- The analogous negative-displacement graph band is off the local
curve. -/
lemma lowerBand_subset_compl
    (k : SectorIndex) (g : ℝ → ℝ)
    (r : Metric.sphere (0 : Plane) 1 → Plane)
    {l u b : ℝ}
    (hlocal :
      ∀ x ∈ graphBand k g (Set.Ioo l u) (Set.Ioo (-b) b),
        (x ∈ Set.range r ↔
          k.crossCoord x = g (k.sweepCoord x)))
    (hb : 0 < b) :
    graphBand k g (Set.Ioo l u) (Set.Ioo (-b) 0) ⊆
      (Set.range r)ᶜ := by
  intro x hx hxr
  have hxFull :
      x ∈ graphBand k g (Set.Ioo l u) (Set.Ioo (-b) b) := by
    refine ⟨hx.1, hx.2.1, ?_⟩
    exact hx.2.2.trans hb
  have hzero := (hlocal x hxFull).1 hxr
  exact (ne_of_lt hx.2.2) (sub_eq_zero.mpr hzero)

/-- The eventual side immediately below the graph is likewise unchanged
throughout one exact graph chart. -/
lemma eventuallyLowerBounded_iff_of_mem_chart
    (k : SectorIndex) {g : ℝ → ℝ} (hg : Continuous g)
    (r : Metric.sphere (0 : Plane) 1 → Plane)
    (hcont : Continuous r) (hinj : Function.Injective r)
    {l u b s t : ℝ} (hb : 0 < b)
    (hlocal :
      ∀ x ∈ graphBand k g (Set.Ioo l u) (Set.Ioo (-b) b),
        (x ∈ Set.range r ↔
          k.crossCoord x = g (k.sweepCoord x)))
    (hs : s ∈ Set.Ioo l u) (ht : t ∈ Set.Ioo l u) :
    EventuallyLowerBounded k g r s ↔
      EventuallyLowerBounded k g r t := by
  have hlowerOff :
      graphBand k g (Set.Ioo l u) (Set.Ioo (-b) 0) ⊆
        (Set.range r)ᶜ :=
    lowerBand_subset_compl k g r hlocal hb
  have hlowerPreconnected :
      IsPreconnected
        (graphBand k g (Set.Ioo l u) (Set.Ioo (-b) 0)) :=
    isPreconnected_graphBand k hg
      isPreconnected_Ioo isPreconnected_Ioo
  have htransport :
      ∀ {v w : ℝ}, v ∈ Set.Ioo l u → w ∈ Set.Ioo l u →
        EventuallyLowerBounded k g r v →
          EventuallyLowerBounded k g r w := by
    intro v w hv hw hvSide
    obtain ⟨ε, hε, hside⟩ := hvSide
    let δ : ℝ := min ε b / 2
    have hmin : 0 < min ε b := lt_min hε hb
    have hδ : 0 < δ := by
      dsimp [δ]
      linarith
    have hδε : δ < ε := by
      dsimp [δ]
      linarith [min_le_left ε b]
    have hδb : δ < b := by
      dsimp [δ]
      linarith [min_le_right ε b]
    let xv : Plane := k.pointOfCoords v (g v - δ)
    have hxv :
        xv ∈ graphBand k g (Set.Ioo l u) (Set.Ioo (-b) 0) := by
      constructor
      · simpa [xv] using hv
      · simpa [xv] using
          (show -δ ∈ Set.Ioo (-b) 0 from ⟨by linarith, by linarith⟩)
    have hxvSide :
        xv ∈
          Submission.JordanSignedDistance.boundedSide (Set.range r) := by
      simpa [xv] using hside δ hδ hδε
    refine ⟨b, hb, ?_⟩
    intro η hη hηb
    let xw : Plane := k.pointOfCoords w (g w - η)
    have hxw :
        xw ∈ graphBand k g (Set.Ioo l u) (Set.Ioo (-b) 0) := by
      constructor
      · simpa [xw] using hw
      · simpa [xw] using
          (show -η ∈ Set.Ioo (-b) 0 from
            ⟨by linarith, by linarith⟩)
    have hsame :
        (xv ∈
              Submission.JordanSignedDistance.boundedSide (Set.range r) ↔
          xw ∈
              Submission.JordanSignedDistance.boundedSide (Set.range r)) :=
      boundedSide_iff_of_mem_preconnected
        r hcont hinj hlowerPreconnected hlowerOff hxv hxw
    exact hsame.1 hxvSide
  exact
    ⟨htransport hs ht, htransport ht hs⟩

/-- The lower-side analogue of `eventuallyUpperBounded_iff_sample`. -/
lemma eventuallyLowerBounded_iff_sample
    (k : SectorIndex) {g : ℝ → ℝ} (hg : Continuous g)
    (r : Metric.sphere (0 : Plane) 1 → Plane)
    (hcont : Continuous r) (hinj : Function.Injective r)
    {l u b s δ : ℝ} (hb : 0 < b)
    (hlocal :
      ∀ x ∈ graphBand k g (Set.Ioo l u) (Set.Ioo (-b) b),
        (x ∈ Set.range r ↔
          k.crossCoord x = g (k.sweepCoord x)))
    (hs : s ∈ Set.Ioo l u) (hδ : 0 < δ) (hδb : δ < b) :
    EventuallyLowerBounded k g r s ↔
      k.pointOfCoords s (g s - δ) ∈
        Submission.JordanSignedDistance.boundedSide (Set.range r) := by
  let lower :=
    graphBand k g (Set.Ioo l u) (Set.Ioo (-b) 0)
  have hlowerOff : lower ⊆ (Set.range r)ᶜ :=
    lowerBand_subset_compl k g r hlocal hb
  have hlowerPre : IsPreconnected lower :=
    isPreconnected_graphBand k hg
      isPreconnected_Ioo isPreconnected_Ioo
  let xδ : Plane := k.pointOfCoords s (g s - δ)
  have hxδ : xδ ∈ lower := by
    constructor
    · simpa [xδ, lower] using hs
    · simpa [xδ, lower] using
        (show -δ ∈ Set.Ioo (-b) 0 from
          ⟨by linarith, by linarith⟩)
  constructor
  · rintro ⟨ε, hε, hside⟩
    let η : ℝ := min ε b / 2
    have hmin : 0 < min ε b := lt_min hε hb
    have hη : 0 < η := by
      dsimp [η]
      linarith
    have hηε : η < ε := by
      dsimp [η]
      linarith [min_le_left ε b]
    have hηb : η < b := by
      dsimp [η]
      linarith [min_le_right ε b]
    let xη : Plane := k.pointOfCoords s (g s - η)
    have hxη : xη ∈ lower := by
      constructor
      · simpa [xη, lower] using hs
      · simpa [xη, lower] using
          (show -η ∈ Set.Ioo (-b) 0 from
            ⟨by linarith, by linarith⟩)
    have hxηSide :
        xη ∈
          Submission.JordanSignedDistance.boundedSide (Set.range r) := by
      simpa [xη] using hside η hη hηε
    exact
      (boundedSide_iff_of_mem_preconnected
        r hcont hinj hlowerPre hlowerOff hxη hxδ).1 hxηSide
  · intro hxδSide
    refine ⟨b, hb, ?_⟩
    intro η hη hηb
    let xη : Plane := k.pointOfCoords s (g s - η)
    have hxη : xη ∈ lower := by
      constructor
      · simpa [xη, lower] using hs
      · simpa [xη, lower] using
          (show -η ∈ Set.Ioo (-b) 0 from
            ⟨by linarith, by linarith⟩)
    exact
      (boundedSide_iff_of_mem_preconnected
        r hcont hinj hlowerPre hlowerOff hxδ hxη).1 hxδSide

/-- Local graph charts on a whole open interval also propagate the lower
side label globally along that interval. -/
lemma eventuallyLowerBounded_iff_of_locally_graph_on_Ioo
    (k : SectorIndex) {g : ℝ → ℝ} (hg : Continuous g)
    (r : Metric.sphere (0 : Plane) 1 → Plane)
    (hcont : Continuous r) (hinj : Function.Injective r)
    {L R s t : ℝ}
    (hcharts :
      ∀ v ∈ Set.Ioo L R,
        ∃ a > 0, ∃ b > 0,
          ∀ x ∈
              graphBand k g
                (Set.Ioo (v - a) (v + a)) (Set.Ioo (-b) b),
            (x ∈ Set.range r ↔
              k.crossCoord x = g (k.sweepCoord x)))
    (hs : s ∈ Set.Ioo L R) (ht : t ∈ Set.Ioo L R) :
    EventuallyLowerBounded k g r s ↔
      EventuallyLowerBounded k g r t := by
  let I : Set ℝ := Set.Ioo L R
  let side : ↥I → Prop :=
    fun v => EventuallyLowerBounded k g r v.1
  have hside : IsLocallyConstant side := by
    rw [IsLocallyConstant.iff_exists_open]
    intro v
    obtain ⟨a, ha, b, hb, hlocal⟩ :=
      hcharts v.1 v.2
    let U : Set ↥I :=
      ((fun z : ↥I => (z.1 : ℝ)) ⁻¹'
        Set.Ioo (v.1 - a) (v.1 + a))
    refine
      ⟨U, isOpen_Ioo.preimage continuous_subtype_val,
        ?_, ?_⟩
    · change v.1 ∈ Set.Ioo (v.1 - a) (v.1 + a)
      exact ⟨by linarith, by linarith⟩
    · intro w hw
      apply propext
      change
        EventuallyLowerBounded k g r w.1 ↔
          EventuallyLowerBounded k g r v.1
      change w.1 ∈ Set.Ioo (v.1 - a) (v.1 + a) at hw
      exact
        eventuallyLowerBounded_iff_of_mem_chart
          (s := w.1) (t := v.1)
          k hg r hcont hinj hb hlocal hw
            ⟨sub_lt_self _ ha, lt_add_of_pos_right _ ha⟩
  letI : PreconnectedSpace ↥I :=
    Subtype.preconnectedSpace isPreconnected_Ioo
  change side ⟨s, hs⟩ ↔ side ⟨t, ht⟩
  rw [hside.apply_eq_of_preconnectedSpace
    (⟨s, hs⟩ : ↥I) (⟨t, ht⟩ : ↥I)]

/-- The local graph box away from its zero set is the disjoint union of
its positive and negative bands. -/
lemma mem_upper_or_lower_of_mem_full_of_not_mem_range
    (k : SectorIndex) (g : ℝ → ℝ)
    (r : Metric.sphere (0 : Plane) 1 → Plane)
    {l u b : ℝ}
    (hlocal :
      ∀ x ∈ graphBand k g (Set.Ioo l u) (Set.Ioo (-b) b),
        (x ∈ Set.range r ↔
          k.crossCoord x = g (k.sweepCoord x)))
    {x : Plane}
    (hx : x ∈ graphBand k g (Set.Ioo l u) (Set.Ioo (-b) b))
    (hxr : x ∉ Set.range r) :
    x ∈ graphBand k g (Set.Ioo l u) (Set.Ioo 0 b) ∨
      x ∈ graphBand k g (Set.Ioo l u) (Set.Ioo (-b) 0) := by
  have hne :
      k.crossCoord x - g (k.sweepCoord x) ≠ 0 := by
    intro hzero
    apply hxr
    apply (hlocal x hx).2
    exact sub_eq_zero.mp hzero
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · exact Or.inr ⟨hx.1, hx.2.1, hneg⟩
  · exact Or.inl ⟨hx.1, hpos, hx.2.2⟩

/-- If a local graph box contains a point of the unbounded complementary
component, its positive and negative graph bands are the two opposite
Jordan sides. -/
lemma boundedSide_upper_iff_lower_not
    (k : SectorIndex) {g : ℝ → ℝ} (hg : Continuous g)
    (r : Metric.sphere (0 : Plane) 1 → Plane)
    (hcont : Continuous r) (hinj : Function.Injective r)
    {l u b : ℝ} (hb : 0 < b)
    (hlocal :
      ∀ x ∈ graphBand k g (Set.Ioo l u) (Set.Ioo (-b) b),
        (x ∈ Set.range r ↔
          k.crossCoord x = g (k.sweepCoord x)))
    {x₀ : Plane}
    (hx₀range : x₀ ∈ Set.range r)
    (hx₀full :
      x₀ ∈ graphBand k g (Set.Ioo l u) (Set.Ioo (-b) b))
    (hunbounded :
      ∃ y ∈ graphBand k g (Set.Ioo l u) (Set.Ioo (-b) b),
        y ∈ Submission.JordanFrontier.unboundedSide r)
    {xUpper xLower : Plane}
    (hxUpper :
      xUpper ∈ graphBand k g (Set.Ioo l u) (Set.Ioo 0 b))
    (hxLower :
      xLower ∈ graphBand k g (Set.Ioo l u) (Set.Ioo (-b) 0)) :
    (xUpper ∈
        Submission.JordanSignedDistance.boundedSide (Set.range r) ↔
      xLower ∉
        Submission.JordanSignedDistance.boundedSide (Set.range r)) := by
  let upper :=
    graphBand k g (Set.Ioo l u) (Set.Ioo 0 b)
  let lower :=
    graphBand k g (Set.Ioo l u) (Set.Ioo (-b) 0)
  let full :=
    graphBand k g (Set.Ioo l u) (Set.Ioo (-b) b)
  have hupperPre : IsPreconnected upper := by
    exact isPreconnected_graphBand k hg
      isPreconnected_Ioo isPreconnected_Ioo
  have hlowerPre : IsPreconnected lower := by
    exact isPreconnected_graphBand k hg
      isPreconnected_Ioo isPreconnected_Ioo
  have hupperOff : upper ⊆ (Set.range r)ᶜ := by
    exact upperBand_subset_compl k g r hlocal hb
  have hlowerOff : lower ⊆ (Set.range r)ᶜ := by
    exact lowerBand_subset_compl k g r hlocal hb
  have hfullOpen : IsOpen full := by
    exact isOpen_graphBand k hg isOpen_Ioo isOpen_Ioo
  obtain ⟨xBounded, hxBoundedFull, hxBounded⟩ :=
    Submission.JordanFrontier.exists_boundedSide_mem_of_mem_range
      r hcont hinj hx₀range hfullOpen hx₀full
  obtain ⟨xUnbounded, hxUnboundedFull, hxUnbounded⟩ :=
    hunbounded
  have hxBoundedOff : xBounded ∉ Set.range r :=
    hxBounded.1
  have hxUnboundedOff : xUnbounded ∉ Set.range r :=
    hxUnbounded.1
  have hxUnboundedNot :
      xUnbounded ∉
        Submission.JordanSignedDistance.boundedSide (Set.range r) := by
    intro hx
    exact hxUnbounded.2 hx.2
  have hBoundedCases :
      xBounded ∈ upper ∨ xBounded ∈ lower := by
    exact
      mem_upper_or_lower_of_mem_full_of_not_mem_range
        k g r hlocal hxBoundedFull hxBoundedOff
  have hUnboundedCases :
      xUnbounded ∈ upper ∨ xUnbounded ∈ lower := by
    exact
      mem_upper_or_lower_of_mem_full_of_not_mem_range
        k g r hlocal hxUnboundedFull hxUnboundedOff
  have hupperConst {x y : Plane}
      (hx : x ∈ upper) (hy : y ∈ upper) :
      (x ∈ Submission.JordanSignedDistance.boundedSide (Set.range r) ↔
        y ∈ Submission.JordanSignedDistance.boundedSide (Set.range r)) :=
    boundedSide_iff_of_mem_preconnected
      r hcont hinj hupperPre hupperOff hx hy
  have hlowerConst {x y : Plane}
      (hx : x ∈ lower) (hy : y ∈ lower) :
      (x ∈ Submission.JordanSignedDistance.boundedSide (Set.range r) ↔
        y ∈ Submission.JordanSignedDistance.boundedSide (Set.range r)) :=
    boundedSide_iff_of_mem_preconnected
      r hcont hinj hlowerPre hlowerOff hx hy
  rcases hBoundedCases with hBoundedUpper | hBoundedLower <;>
    rcases hUnboundedCases with hUnboundedUpper | hUnboundedLower
  · exact False.elim <|
      hxUnboundedNot
        ((hupperConst hUnboundedUpper hBoundedUpper).2 hxBounded)
  · have hxUpperBounded :
        xUpper ∈
          Submission.JordanSignedDistance.boundedSide (Set.range r) :=
      (hupperConst hxUpper hBoundedUpper).2 hxBounded
    have hxLowerNot :
        xLower ∉
          Submission.JordanSignedDistance.boundedSide (Set.range r) := by
      intro hxLowerBounded
      exact hxUnboundedNot
        ((hlowerConst hUnboundedLower hxLower).2 hxLowerBounded)
    exact ⟨fun _ => hxLowerNot, fun _ => hxUpperBounded⟩
  · have hxUpperNot :
        xUpper ∉
          Submission.JordanSignedDistance.boundedSide (Set.range r) := by
      intro hxUpperBounded
      exact hxUnboundedNot
        ((hupperConst hUnboundedUpper hxUpper).2 hxUpperBounded)
    have hxLowerBounded :
        xLower ∈
          Submission.JordanSignedDistance.boundedSide (Set.range r) :=
      (hlowerConst hxLower hBoundedLower).2 hxBounded
    exact
      ⟨fun hx => False.elim (hxUpperNot hx),
        fun hx => False.elim (hx hxLowerBounded)⟩
  · exact False.elim <|
      hxUnboundedNot
        ((hlowerConst hUnboundedLower hBoundedLower).2 hxBounded)

/-- The preceding local-side classification applies whenever the base
curve point lies on the frontier of the unbounded complementary side. -/
lemma boundedSide_upper_iff_lower_not_of_mem_frontier_unboundedSide
    (k : SectorIndex) {g : ℝ → ℝ} (hg : Continuous g)
    (r : Metric.sphere (0 : Plane) 1 → Plane)
    (hcont : Continuous r) (hinj : Function.Injective r)
    {l u b : ℝ} (hb : 0 < b)
    (hlocal :
      ∀ x ∈ graphBand k g (Set.Ioo l u) (Set.Ioo (-b) b),
        (x ∈ Set.range r ↔
          k.crossCoord x = g (k.sweepCoord x)))
    {x₀ : Plane}
    (hx₀range : x₀ ∈ Set.range r)
    (hx₀full :
      x₀ ∈ graphBand k g (Set.Ioo l u) (Set.Ioo (-b) b))
    (hx₀frontier :
      x₀ ∈
        frontier (Submission.JordanFrontier.unboundedSide r))
    {xUpper xLower : Plane}
    (hxUpper :
      xUpper ∈ graphBand k g (Set.Ioo l u) (Set.Ioo 0 b))
    (hxLower :
      xLower ∈ graphBand k g (Set.Ioo l u) (Set.Ioo (-b) 0)) :
    (xUpper ∈
        Submission.JordanSignedDistance.boundedSide (Set.range r) ↔
      xLower ∉
        Submission.JordanSignedDistance.boundedSide (Set.range r)) := by
  have hfullOpen :
      IsOpen (graphBand k g (Set.Ioo l u) (Set.Ioo (-b) b)) :=
    isOpen_graphBand k hg isOpen_Ioo isOpen_Ioo
  obtain ⟨y, hyFull, hyUnbounded⟩ :=
    _root_.mem_closure_iff.mp
      hx₀frontier.1
      (graphBand k g (Set.Ioo l u) (Set.Ioo (-b) b))
      hfullOpen hx₀full
  exact
    boundedSide_upper_iff_lower_not
      k hg r hcont hinj hb hlocal hx₀range hx₀full
      ⟨y, hyFull, hyUnbounded⟩ hxUpper hxLower

/-- For a Jordan curve, every curve point is on the unbounded-side
frontier, so the local graph bands at any point of the curve are opposite
complementary sides. -/
lemma boundedSide_upper_iff_lower_not_of_mem_range
    (k : SectorIndex) {g : ℝ → ℝ} (hg : Continuous g)
    (r : Metric.sphere (0 : Plane) 1 → Plane)
    (hcont : Continuous r) (hinj : Function.Injective r)
    {l u b : ℝ} (hb : 0 < b)
    (hlocal :
      ∀ x ∈ graphBand k g (Set.Ioo l u) (Set.Ioo (-b) b),
        (x ∈ Set.range r ↔
          k.crossCoord x = g (k.sweepCoord x)))
    {x₀ : Plane}
    (hx₀range : x₀ ∈ Set.range r)
    (hx₀full :
      x₀ ∈ graphBand k g (Set.Ioo l u) (Set.Ioo (-b) b))
    {xUpper xLower : Plane}
    (hxUpper :
      xUpper ∈ graphBand k g (Set.Ioo l u) (Set.Ioo 0 b))
    (hxLower :
      xLower ∈ graphBand k g (Set.Ioo l u) (Set.Ioo (-b) 0)) :
    (xUpper ∈
        Submission.JordanSignedDistance.boundedSide (Set.range r) ↔
      xLower ∉
        Submission.JordanSignedDistance.boundedSide (Set.range r)) := by
  apply
    boundedSide_upper_iff_lower_not_of_mem_frontier_unboundedSide
      k hg r hcont hinj hb hlocal hx₀range hx₀full
  · rw [Submission.JordanExterior.frontier_unboundedSide_eq_range
      r hcont hinj]
    exact hx₀range
  · exact hxUpper
  · exact hxLower

/-- At every coordinate covered by an exact graph chart, the eventual
upper and lower labels are complementary. -/
lemma eventuallyUpperBounded_iff_not_eventuallyLowerBounded
    (k : SectorIndex) {g : ℝ → ℝ} (hg : Continuous g)
    (r : Metric.sphere (0 : Plane) 1 → Plane)
    (hcont : Continuous r) (hinj : Function.Injective r)
    {l u b s : ℝ} (hb : 0 < b)
    (hlocal :
      ∀ x ∈ graphBand k g (Set.Ioo l u) (Set.Ioo (-b) b),
        (x ∈ Set.range r ↔
          k.crossCoord x = g (k.sweepCoord x)))
    (hs : s ∈ Set.Ioo l u) :
    EventuallyUpperBounded k g r s ↔
      ¬EventuallyLowerBounded k g r s := by
  let δ : ℝ := b / 2
  have hδ : 0 < δ := by
    dsimp [δ]
    linarith
  have hδb : δ < b := by
    dsimp [δ]
    linarith
  let x₀ : Plane := k.pointOfCoords s (g s)
  let xUpper : Plane := k.pointOfCoords s (g s + δ)
  let xLower : Plane := k.pointOfCoords s (g s - δ)
  have hx₀full :
      x₀ ∈ graphBand k g (Set.Ioo l u) (Set.Ioo (-b) b) := by
    constructor
    · simpa [x₀] using hs
    · simpa [x₀] using
        (show (0 : ℝ) ∈ Set.Ioo (-b) b from
          ⟨by linarith, hb⟩)
  have hx₀range : x₀ ∈ Set.range r := by
    apply (hlocal x₀ hx₀full).2
    simp [x₀]
  have hxUpper :
      xUpper ∈ graphBand k g (Set.Ioo l u) (Set.Ioo 0 b) := by
    constructor
    · simpa [xUpper] using hs
    · simpa [xUpper] using
        (show δ ∈ Set.Ioo 0 b from ⟨hδ, hδb⟩)
  have hxLower :
      xLower ∈ graphBand k g (Set.Ioo l u) (Set.Ioo (-b) 0) := by
    constructor
    · simpa [xLower] using hs
    · simpa [xLower] using
        (show -δ ∈ Set.Ioo (-b) 0 from
          ⟨by linarith, by linarith⟩)
  have hopposite :
      (xUpper ∈
            Submission.JordanSignedDistance.boundedSide (Set.range r) ↔
        xLower ∉
            Submission.JordanSignedDistance.boundedSide (Set.range r)) :=
    boundedSide_upper_iff_lower_not_of_mem_range
      k hg r hcont hinj hb hlocal hx₀range hx₀full
        hxUpper hxLower
  have hupper :
      EventuallyUpperBounded k g r s ↔
        xUpper ∈
          Submission.JordanSignedDistance.boundedSide (Set.range r) := by
    simpa [xUpper] using
      eventuallyUpperBounded_iff_sample
        k hg r hcont hinj hb hlocal hs hδ hδb
  have hlower :
      EventuallyLowerBounded k g r s ↔
        xLower ∈
          Submission.JordanSignedDistance.boundedSide (Set.range r) := by
    simpa [xLower] using
      eventuallyLowerBounded_iff_sample
        k hg r hcont hinj hb hlocal hs hδ hδb
  exact hupper.trans (hopposite.trans (not_congr hlower).symm)

/-- A local graph chart around a point of a Jordan curve supplies explicit
nearby samples in its two complementary components.  Keeping this
construction independent of the particular arc used to obtain the chart
lets all fundamental-cycle charts share one canonical Jordan curve. -/
lemma exists_opposite_side_samples_of_local_graph_with_memberships
    (k : SectorIndex) {g : ℝ → ℝ} (hg : Continuous g)
    (r : Metric.sphere (0 : Plane) 1 → Plane)
    (hcont : Continuous r) (hinj : Function.Injective r)
    {l u b : ℝ} (hb : 0 < b)
    (hlocal :
      ∀ x ∈ graphBand k g (Set.Ioo l u) (Set.Ioo (-b) b),
        (x ∈ Set.range r ↔
          k.crossCoord x = g (k.sweepCoord x)))
    {x₀ : Plane}
    (hx₀range : x₀ ∈ Set.range r)
    (hx₀full :
      x₀ ∈ graphBand k g (Set.Ioo l u) (Set.Ioo (-b) b)) :
    ∃ xUpper xLower : Plane,
      xUpper ∈ graphBand k g (Set.Ioo l u) (Set.Ioo 0 b) ∧
      xLower ∈ graphBand k g (Set.Ioo l u) (Set.Ioo (-b) 0) ∧
      k.sweepCoord xUpper = k.sweepCoord x₀ ∧
      k.sweepCoord xLower = k.sweepCoord x₀ ∧
      xUpper ∈ (Set.range r)ᶜ ∧
      xLower ∈ (Set.range r)ᶜ ∧
      (xUpper ∈
            Submission.JordanSignedDistance.boundedSide (Set.range r) ↔
        xLower ∉
            Submission.JordanSignedDistance.boundedSide (Set.range r)) := by
  let xUpper : Plane :=
    k.pointOfCoords (k.sweepCoord x₀)
      (g (k.sweepCoord x₀) + b / 2)
  let xLower : Plane :=
    k.pointOfCoords (k.sweepCoord x₀)
      (g (k.sweepCoord x₀) - b / 2)
  have hxUpper :
      xUpper ∈
        graphBand k g (Set.Ioo l u) (Set.Ioo 0 b) := by
    constructor
    · simpa [xUpper] using hx₀full.1
    · simp only [xUpper, k.sweepCoord_pointOfCoords,
        k.crossCoord_pointOfCoords]
      constructor <;> linarith
  have hxLower :
      xLower ∈
        graphBand k g (Set.Ioo l u) (Set.Ioo (-b) 0) := by
    constructor
    · simpa [xLower] using hx₀full.1
    · simp only [xLower, k.sweepCoord_pointOfCoords,
        k.crossCoord_pointOfCoords]
      constructor <;> linarith
  have hxUpperOff : xUpper ∈ (Set.range r)ᶜ :=
    upperBand_subset_compl k g r hlocal hb hxUpper
  have hxLowerOff : xLower ∈ (Set.range r)ᶜ :=
    lowerBand_subset_compl k g r hlocal hb hxLower
  refine
    ⟨xUpper, xLower, hxUpper, hxLower,
      by simp [xUpper], by simp [xLower],
      hxUpperOff, hxLowerOff, ?_⟩
  exact
    boundedSide_upper_iff_lower_not_of_mem_range
      k hg r hcont hinj hb hlocal hx₀range hx₀full
        hxUpper hxLower

/-- The side-only projection of
`exists_opposite_side_samples_of_local_graph_with_memberships`. -/
lemma exists_opposite_side_samples_of_local_graph
    (k : SectorIndex) {g : ℝ → ℝ} (hg : Continuous g)
    (r : Metric.sphere (0 : Plane) 1 → Plane)
    (hcont : Continuous r) (hinj : Function.Injective r)
    {l u b : ℝ} (hb : 0 < b)
    (hlocal :
      ∀ x ∈ graphBand k g (Set.Ioo l u) (Set.Ioo (-b) b),
        (x ∈ Set.range r ↔
          k.crossCoord x = g (k.sweepCoord x)))
    {x₀ : Plane}
    (hx₀range : x₀ ∈ Set.range r)
    (hx₀full :
      x₀ ∈ graphBand k g (Set.Ioo l u) (Set.Ioo (-b) b)) :
    ∃ xUpper xLower : Plane,
      xUpper ∈ (Set.range r)ᶜ ∧
      xLower ∈ (Set.range r)ᶜ ∧
      (xUpper ∈
            Submission.JordanSignedDistance.boundedSide (Set.range r) ↔
        xLower ∉
            Submission.JordanSignedDistance.boundedSide (Set.range r)) := by
  obtain
      ⟨xUpper, xLower, _hxUpperBand, _hxLowerBand,
        _hxUpperSweep, _hxLowerSweep,
        hxUpper, hxLower, hOpposite⟩ :=
    exists_opposite_side_samples_of_local_graph_with_memberships
      k hg r hcont hinj hb hlocal hx₀range hx₀full
  exact ⟨xUpper, xLower, hxUpper, hxLower, hOpposite⟩

end Submission.SectorLocalSides
