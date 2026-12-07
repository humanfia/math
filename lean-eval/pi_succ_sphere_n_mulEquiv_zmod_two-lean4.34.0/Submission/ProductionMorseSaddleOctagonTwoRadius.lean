import Submission.ProductionMorseSaddleOctagonSplit
import Submission.ProductionMorseSaddleScaleLayer

/-!
# The octagon chart reading with a separate before-arc radius

`saddleBandOctagonReading_merge` and `…_split` read the two *before*
complementary arcs of the band in the event chart at the **same** radius `ρ`
that carries the marking, the orbit indices and the chart-boundary ends.  That
coupling is an accident of the proof, not of the mathematics: inside those
proofs `ρ` controls the two before arcs only through

* `‖eta₁ u‖ < M.radius`, needed to invert the chart, and
* the placement radius of `OctagonPlacement`, which is existentially quantified
  in `SaddleBandOctagonReading` and is already the *maximum* of the two radii
  the theorem is handed.

In particular `mem_saddleNegativeBranchOrbit_of_chartParam` — the one lemma
which ties a before arc to a branch orbit index — asks only for
`‖u‖ < M.radius`, and reads the branch off the *sign* of a chart coordinate,
never off the radius.

This file is therefore the same two theorems with a third, independent radius
`rA` for the two before arcs.  It is what makes the before-arc residual
statable with the local branch segments taken at a radius **strictly larger**
than the marking radius — which is exactly what the backward slab flow of a
chart-boundary end of parameter norm `ρ` needs, its own parameter norm being
only known to be `< chronologicalSaddleEndpointParamRadius > ρ`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

noncomputable section

open Set Function
open scoped unitInterval

namespace Submission

/-! ## The merge-side reading -/

section Merge

variable {n : ℕ} {C : FramedLevelCobordism n}
variable {center : EuclideanSpace ℝ (Fin (n + 2))}
variable {M : StandardMorseEventAt (n := n) C center}

open StandardMorseEventAt.EmbeddedShrink

/-- **The octagon chart reading of a pinned merge-side band.** -/
theorem saddleBandOctagonReading_merge_twoRadius
    (T : M.EmbeddedShrink) (Hs : M.FullRadiusSmooth) (hindex : M.index = .saddle)
    {ρ eps s rE rA : ℝ} (hρ : 0 < ρ) (hb : 0 < s) (hs : s ^ 2 < ρ ^ 2)
    (hρrad : ρ < T.radius) (hErad : rE < T.radius)
    (hArad : rA < T.radius)
    (hregneg : sliceRegular C.G (tcoord center - s ^ 2))
    (hregpos : sliceRegular C.G (tcoord center + s ^ 2))
    (Vneg : TamedField (T.saddleNegativeSlice s hregneg))
    (Vpos : TamedField (T.saddlePositiveSlice s hregpos))
    (R : CompactTimeTamedField C.toLevelCobordismData
      (criticalSliceExteriorCore C.toLevelCobordismData center
        (tcoord center) (eps / 2)))
    {e₁ e₂ : SaddleBranch} (hlab : e₁ ≠ e₂)
    (hne : T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
        hregneg Vneg ≠
      T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
        hregneg Vneg)
    (F : SaddleFlowBandMarking R hregneg hregpos Vneg Vpos
      (T.saddleNegativeBranchOrbitIndex hindex e₁ ρ s hρ hs hρrad hregneg Vneg)
      (T.saddleNegativeBranchOrbitIndex hindex e₂ ρ s hρ hs hρrad hregneg Vneg)
      (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
        hregpos Vpos))
    (hprov : T.RebasedMergeBandProvenance hindex hρ hs hρrad hregneg hregpos
      Vneg Vpos R F)
    (hconn : ∀ (p : SaddleBranch × SaddleBranch)
      (x₀ : EuclideanSpace ℝ (Fin (n + 2))) (dt : C(I, ℝ)),
      x₀ ∈ criticalSliceExteriorCore C.toLevelCobordismData center
        (tcoord center) (eps / 2) →
      x₀ = R.base.flow (M.saddlePositiveBoundaryEnd p.1 p.2 ρ s) (-(s ^ 2)) →
      (∀ w : I, |dt w| ≤ s ^ 2) →
      ∃ η : C(I, EuclideanSpace ℝ (Fin 2)), (∀ w : I, ‖η w‖ ≤ rE) ∧
        (∀ w : I, 0 < signedBranch p.1 (η w 0)) ∧
        (∀ w : I, 0 < signedBranch p.2 (η w 1)) ∧
        (∀ w : I, M.localPoint (η w) = R.base.flow x₀ (dt w)))
    (harc₁ : ∃ η : C(I, EuclideanSpace ℝ (Fin 2)), (∀ u : I, ‖η u‖ ≤ rA) ∧
      ∀ u : I, M.localPoint (η u) = ambientOfRegularPath (bandArc₁ F) u)
    (harc₅ : ∃ η : C(I, EuclideanSpace ℝ (Fin 2)), (∀ u : I, ‖η u‖ ≤ rA) ∧
      ∀ u : I, M.localPoint (η u) = ambientOfRegularPath (bandArc₅ F) u) :
    SaddleBandOctagonReading T F := by
  classical
  have hs0 : s ≠ 0 := ne_of_gt hb
  have hρM : ρ < M.radius := hρrad.trans_le T.radius_le
  have hAM : rA < M.radius := hArad.trans_le T.radius_le
  have hEM : rE < M.radius := hErad.trans_le T.radius_le
  obtain ⟨hdb, hda, hcut3, hafter3, hafter7, hafterEnd,
    ⟨p₀, hp₀⟩, ⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩, ⟨p₃, hp₃⟩⟩ := hprov
  -- the two ambient loops, read spatially
  have hafterSpace : ∀ v : I,
      spacePart (((F.ambientAfterLoop v :
        ↥C.toLevelCobordismData.regularPoints) :
        EuclideanSpace ℝ (Fin (n + 2)))) = F.afterParam.curve v := by
    intro v
    rw [F.ambientAfterLoop_coe v]
    exact spacePart_spaceTime _ _
  have hafterTime : ∀ v : I,
      tcoord (((F.ambientAfterLoop v :
        ↥C.toLevelCobordismData.regularPoints) :
        EuclideanSpace ℝ (Fin (n + 2)))) = tcoord center + s ^ 2 := by
    intro v
    rw [F.ambientAfterLoop_coe v]
    exact tcoord_spaceTime _ _
  -- ARC 3
  have hmem₃ : ∀ u : I, spacePart (ambientOfRegularPath (bandArc₃ F) u) ∈
      Set.range (T.saddlePositiveSpatialSegment .positive ρ s hρ hs hρrad) := by
    intro u
    have h : ambientOfRegularPath (bandArc₃ F) u =
        (((F.ambientAfterLoop
          (Set.Icc.convexComb F.afterCut₁ F.afterCut₂ u) :
          ↥C.toLevelCobordismData.regularPoints) :
          EuclideanSpace ℝ (Fin (n + 2)))) := rfl
    rw [h, hafterSpace]
    exact hafter3 u
  have htime₃ : ∀ u : I,
      tcoord (ambientOfRegularPath (bandArc₃ F) u) = tcoord center + s ^ 2 := by
    intro u
    have h : ambientOfRegularPath (bandArc₃ F) u =
        (((F.ambientAfterLoop
          (Set.Icc.convexComb F.afterCut₁ F.afterCut₂ u) :
          ↥C.toLevelCobordismData.regularPoints) :
          EuclideanSpace ℝ (Fin (n + 2)))) := rfl
    rw [h, hafterTime]
  obtain ⟨eta₃, hn₃, hsg₃, hc₃⟩ :=
    T.exists_chartMap_sign_of_saddlePositiveSpatialSegment hindex .positive hρ
      hs0 hs hρrad (ambientOfRegularPath (bandArc₃ F)) hmem₃ htime₃
  have hx₃ : ∀ u : I, 0 < eta₃ u 0 := fun u => hsg₃ u
  -- ARC 7
  have harc₇val : ∀ u : I, ∃ v : I,
      ambientOfRegularPath (bandArc₇ F) u =
        (((F.ambientAfterLoop v : ↥C.toLevelCobordismData.regularPoints) :
          EuclideanSpace ℝ (Fin (n + 2)))) ∧
      F.afterParam.curve v ∈
        Set.range (T.saddlePositiveSpatialSegment .negative ρ s hρ hs hρrad) := by
    intro u
    show ∃ v : I,
      ((((Submission.loopWrap F.ambientAfterLoop F.afterCut₃ F.afterCut₀) u :
        ↥C.toLevelCobordismData.regularPoints) :
        EuclideanSpace ℝ (Fin (n + 2)))) = _ ∧ _
    rw [Submission.loopWrap, Path.trans_apply]
    split_ifs with hcase
    · refine ⟨Set.Icc.convexComb F.afterCut₃ (1 : I) _, rfl, ?_⟩
      have hone : Set.Icc.convexComb F.afterCut₃ (1 : I)
          (⟨2 * (u : ℝ), by constructor <;> [linarith [u.2.1]; linarith]⟩ : I)
            = (1 : I) := by
        apply Subtype.ext
        show (1 - (2 * (u : ℝ))) * (F.afterCut₃ : ℝ) + (2 * (u : ℝ)) * 1 = 1
        rw [hcut3]
        show (1 - (2 * (u : ℝ))) * (1 : ℝ) + (2 * (u : ℝ)) * 1 = 1
        ring
      rw [hone]
      exact hafterEnd
    · exact ⟨Set.Icc.convexComb (0 : I) F.afterCut₀ _, rfl, hafter7 _⟩
  have hmem₇ : ∀ u : I, spacePart (ambientOfRegularPath (bandArc₇ F) u) ∈
      Set.range (T.saddlePositiveSpatialSegment .negative ρ s hρ hs hρrad) := by
    intro u
    obtain ⟨v, hv, hvmem⟩ := harc₇val u
    rw [hv, hafterSpace]
    exact hvmem
  have htime₇ : ∀ u : I,
      tcoord (ambientOfRegularPath (bandArc₇ F) u) = tcoord center + s ^ 2 := by
    intro u
    obtain ⟨v, hv, -⟩ := harc₇val u
    rw [hv, hafterTime]
  obtain ⟨eta₇, hn₇, hsg₇, hc₇⟩ :=
    T.exists_chartMap_sign_of_saddlePositiveSpatialSegment hindex .negative hρ
      hs0 hs hρrad (ambientOfRegularPath (bandArc₇ F)) hmem₇ htime₇
  have hx₇ : ∀ u : I, eta₇ u 0 < 0 := fun u =>
    neg_of_signedBranch_pos_negative (hsg₇ u)
  -- the connector flow-time bound
  have hdtbound : ∀ w : I, |bandConnectorTime F w| ≤ s ^ 2 := by
    intro w
    change |(1 - (w : ℝ)) * F.dbefore + (w : ℝ) * F.dafter| ≤ s ^ 2
    rw [hdb, hda, abs_le]
    have h0 : (0 : ℝ) ≤ (w : ℝ) := w.2.1
    have h1 : (w : ℝ) ≤ 1 := w.2.2
    have hsq : (0 : ℝ) ≤ s ^ 2 := sq_nonneg s
    constructor <;> nlinarith
  have hdtbound' : ∀ w : I, |bandConnectorTimeRev F w| ≤ s ^ 2 := fun w =>
    hdtbound _
  -- CONNECTORS
  obtain ⟨eta₂, hn₂, hq₂a, hq₂b, hc₂⟩ :=
    hconn p₁ (F.coreArc₁ 1) (bandConnectorTime F) (F.coreArc₁_mem 1) hp₁ hdtbound
  obtain ⟨eta₄, hn₄, hq₄a, hq₄b, hc₄⟩ :=
    hconn p₂ (F.coreArc₂ 0) (bandConnectorTimeRev F) (F.coreArc₂_mem 0) hp₂ hdtbound'
  obtain ⟨eta₆, hn₆, hq₆a, hq₆b, hc₆⟩ :=
    hconn p₃ (F.coreArc₂ 1) (bandConnectorTime F) (F.coreArc₂_mem 1) hp₃ hdtbound
  obtain ⟨eta₈, hn₈, hq₈a, hq₈b, hc₈⟩ :=
    hconn p₀ (F.coreArc₁ 0) (bandConnectorTimeRev F) (F.coreArc₁_mem 0) hp₀ hdtbound'
  -- BEFORE ARCS
  obtain ⟨eta₁, hn₁, hc₁⟩ := harc₁
  obtain ⟨eta₅, hn₅, hc₅⟩ := harc₅
  -- the placement
  set r : ℝ := max (max ρ rE) rA with hrdef
  have hr : r < T.radius := max_lt (max_lt hρrad hErad) hArad
  have hbeforeSpace : ∀ v : I,
      spacePart (((F.ambientBefore₁Loop v :
        ↥C.toLevelCobordismData.regularPoints) :
        EuclideanSpace ℝ (Fin (n + 2)))) = F.before₁Param.curve v := by
    intro v
    rw [F.ambientBefore₁Loop_coe v]
    exact spacePart_spaceTime _ _
  have hbeforeSpace₂ : ∀ v : I,
      spacePart (((F.ambientBefore₂Loop v :
        ↥C.toLevelCobordismData.regularPoints) :
        EuclideanSpace ℝ (Fin (n + 2)))) = F.before₂Param.curve v := by
    intro v
    rw [F.ambientBefore₂Loop_coe v]
    exact spacePart_spaceTime _ _
  have hlvl₁ : PathAll (fun x : ↥C.toLevelCobordismData.regularPoints =>
      tcoord ((x : EuclideanSpace ℝ (Fin (n + 2)))) = tcoord center - s ^ 2)
      F.ambientBefore₁Loop := by
    intro v
    rw [F.ambientBefore₁Loop_coe v]
    exact tcoord_spaceTime _ _
  have hlvl₂ : PathAll (fun x : ↥C.toLevelCobordismData.regularPoints =>
      tcoord ((x : EuclideanSpace ℝ (Fin (n + 2)))) = tcoord center - s ^ 2)
      F.ambientBefore₂Loop := by
    intro v
    rw [F.ambientBefore₂Loop_coe v]
    exact tcoord_spaceTime _ _
  have hOrb₁ : PathAll (fun x : ↥C.toLevelCobordismData.regularPoints =>
      spacePart ((x : EuclideanSpace ℝ (Fin (n + 2)))) ∈
        ((T.saddleNegativeBranchOrbitIndex hindex e₁ ρ s hρ hs hρrad hregneg
          Vneg : Vneg.OrbitIndex) :
          Set (EuclideanSpace ℝ (Fin (n + 1))))) F.ambientBefore₁Loop := by
    intro v
    rw [hbeforeSpace v, Vneg.orbitPoint_orbit _]
    exact (Vneg.orbit_eq_of_mem F.before₁Param_orbit).ge
      (F.before₁Param.curve_mem_orbit v)
  have hOrb₂ : PathAll (fun x : ↥C.toLevelCobordismData.regularPoints =>
      spacePart ((x : EuclideanSpace ℝ (Fin (n + 2)))) ∈
        ((T.saddleNegativeBranchOrbitIndex hindex e₂ ρ s hρ hs hρrad hregneg
          Vneg : Vneg.OrbitIndex) :
          Set (EuclideanSpace ℝ (Fin (n + 1))))) F.ambientBefore₂Loop := by
    intro v
    rw [hbeforeSpace₂ v, Vneg.orbitPoint_orbit _]
    exact (Vneg.orbit_eq_of_mem F.before₂Param_orbit).ge
      (F.before₂Param.curve_mem_orbit v)
  have htime₁ : ∀ u : I,
      tcoord (M.localPoint (eta₁ u)) = tcoord center - s ^ 2 := by
    intro u
    rw [hc₁ u]
    exact ((hlvl₁.loopWrap F.before₁Cut₁ F.before₁Cut₀).symm) u
  have htime₅ : ∀ u : I,
      tcoord (M.localPoint (eta₅ u)) = tcoord center - s ^ 2 := by
    intro u
    rw [hc₅ u]
    exact ((hlvl₂.loopWrap F.before₂Cut₁ F.before₂Cut₀).symm) u
  have hmemO₁ : ∀ u : I, spacePart (M.localPoint (eta₁ u)) ∈
      ((T.saddleNegativeBranchOrbitIndex hindex e₁ ρ s hρ hs hρrad hregneg
        Vneg : Vneg.OrbitIndex) :
        Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    intro u
    rw [hc₁ u]
    exact ((hOrb₁.loopWrap F.before₁Cut₁ F.before₁Cut₀).symm) u
  have hmemO₂ : ∀ u : I, spacePart (M.localPoint (eta₅ u)) ∈
      ((T.saddleNegativeBranchOrbitIndex hindex e₂ ρ s hρ hs hρrad hregneg
        Vneg : Vneg.OrbitIndex) :
        Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    intro u
    rw [hc₅ u]
    exact ((hOrb₂.loopWrap F.before₂Cut₁ F.before₂Cut₀).symm) u
  have hnorm₁ : ∀ u : I, ‖eta₁ u‖ < M.radius := fun u => (hn₁ u).trans_lt hAM
  have hnorm₅ : ∀ u : I, ‖eta₅ u‖ < M.radius := fun u => (hn₅ u).trans_lt hAM
  have hsg : (∀ u : I, 0 < eta₁ u 1) ∨ (∀ u : I, eta₁ u 1 < 0) :=
    chartMap_before_snd_sign (M := M) hindex hs0 eta₁ hnorm₁ htime₁
  have htg : (∀ u : I, 0 < eta₅ u 1) ∨ (∀ u : I, eta₅ u 1 < 0) :=
    chartMap_before_snd_sign (M := M) hindex hs0 eta₅ hnorm₅ htime₅
  -- the branch label of a before arc is read off the sign of its second
  -- coordinate
  have hbranch₁ : ∀ b : SaddleBranch, 0 < signedBranch b (eta₁ 0 1) →
      T.saddleNegativeBranchOrbitIndex hindex e₁ ρ s hρ hs hρrad hregneg Vneg =
        T.saddleNegativeBranchOrbitIndex hindex b ρ s hρ hs hρrad hregneg
          Vneg := by
    intro b hbsign
    have hmemb : spacePart (M.param (eta₁ 0)) ∈
        ((T.saddleNegativeBranchOrbitIndex hindex b ρ s hρ hs hρrad hregneg
          Vneg : Vneg.OrbitIndex) :
          Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
      T.mem_saddleNegativeBranchOrbit_of_chartParam Hs hindex b ρ s (eta₁ 0)
        (chartParam_quadratic_before (M := M) hindex (hnorm₁ 0) (htime₁ 0))
        hbsign hρ hs hρrad (hnorm₁ 0) hregneg Vneg rfl
    by_contra hcon
    exact Set.disjoint_left.mp
      (Vneg.orbitFinset_pairwise_disjoint _
        (T.saddleNegativeBranchOrbitIndex hindex e₁ ρ s hρ hs hρrad hregneg
          Vneg).property _
        (T.saddleNegativeBranchOrbitIndex hindex b ρ s hρ hs hρrad hregneg
          Vneg).property (fun h => hcon (Subtype.ext h)))
      (hmemO₁ 0) hmemb
  have hbranch₅ : ∀ b : SaddleBranch, 0 < signedBranch b (eta₅ 0 1) →
      T.saddleNegativeBranchOrbitIndex hindex e₂ ρ s hρ hs hρrad hregneg Vneg =
        T.saddleNegativeBranchOrbitIndex hindex b ρ s hρ hs hρrad hregneg
          Vneg := by
    intro b hbsign
    have hmemb : spacePart (M.param (eta₅ 0)) ∈
        ((T.saddleNegativeBranchOrbitIndex hindex b ρ s hρ hs hρrad hregneg
          Vneg : Vneg.OrbitIndex) :
          Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
      T.mem_saddleNegativeBranchOrbit_of_chartParam Hs hindex b ρ s (eta₅ 0)
        (chartParam_quadratic_before (M := M) hindex (hnorm₅ 0) (htime₅ 0))
        hbsign hρ hs hρrad (hnorm₅ 0) hregneg Vneg rfl
    by_contra hcon
    exact Set.disjoint_left.mp
      (Vneg.orbitFinset_pairwise_disjoint _
        (T.saddleNegativeBranchOrbitIndex hindex e₂ ρ s hρ hs hρrad hregneg
          Vneg).property _
        (T.saddleNegativeBranchOrbitIndex hindex b ρ s hρ hs hρrad hregneg
          Vneg).property (fun h => hcon (Subtype.ext h)))
      (hmemO₂ 0) hmemb
  have hnoteq : T.saddleNegativeBranchOrbitIndex hindex e₁ ρ s hρ hs hρrad
        hregneg Vneg =
      T.saddleNegativeBranchOrbitIndex hindex e₂ ρ s hρ hs hρrad hregneg
        Vneg → False := by
    intro heq12
    cases e₁ <;> cases e₂ <;>
      first
        | exact hlab rfl
        | exact hne heq12
        | exact hne heq12.symm
  refine ⟨r, hr, ?_⟩
  refine ⟨{ eta₁ := eta₁, eta₂ := eta₂, eta₃ := eta₃, eta₄ := eta₄,
            eta₅ := eta₅, eta₆ := eta₆, eta₇ := eta₇, eta₈ := eta₈
            norm₁ := fun u => (hn₁ u).trans (le_max_right (max ρ rE) rA)
            norm₂ := fun u => (hn₂ u).trans ((le_max_right ρ rE).trans (le_max_left (max ρ rE) rA))
            norm₃ := fun u => (hn₃ u).trans ((le_max_left ρ rE).trans (le_max_left (max ρ rE) rA))
            norm₄ := fun u => (hn₄ u).trans ((le_max_right ρ rE).trans (le_max_left (max ρ rE) rA))
            norm₅ := fun u => (hn₅ u).trans (le_max_right (max ρ rE) rA)
            norm₆ := fun u => (hn₆ u).trans ((le_max_right ρ rE).trans (le_max_left (max ρ rE) rA))
            norm₇ := fun u => (hn₇ u).trans ((le_max_left ρ rE).trans (le_max_left (max ρ rE) rA))
            norm₈ := fun u => (hn₈ u).trans ((le_max_right ρ rE).trans (le_max_left (max ρ rE) rA))
            chart₁ := hc₁
            chart₂ := fun u => (hc₂ u).trans rfl
            chart₃ := hc₃
            chart₄ := fun u => (hc₄ u).trans rfl
            chart₅ := hc₅
            chart₆ := fun u => (hc₆ u).trans rfl
            chart₇ := hc₇
            chart₈ := fun u => (hc₈ u).trans rfl }, ?_⟩
  set P : OctagonPlacement T F r :=
    { eta₁ := eta₁, eta₂ := eta₂, eta₃ := eta₃, eta₄ := eta₄,
      eta₅ := eta₅, eta₆ := eta₆, eta₇ := eta₇, eta₈ := eta₈
      norm₁ := fun u => (hn₁ u).trans (le_max_right (max ρ rE) rA)
      norm₂ := fun u => (hn₂ u).trans ((le_max_right ρ rE).trans (le_max_left (max ρ rE) rA))
      norm₃ := fun u => (hn₃ u).trans ((le_max_left ρ rE).trans (le_max_left (max ρ rE) rA))
      norm₄ := fun u => (hn₄ u).trans ((le_max_right ρ rE).trans (le_max_left (max ρ rE) rA))
      norm₅ := fun u => (hn₅ u).trans (le_max_right (max ρ rE) rA)
      norm₆ := fun u => (hn₆ u).trans ((le_max_right ρ rE).trans (le_max_left (max ρ rE) rA))
      norm₇ := fun u => (hn₇ u).trans ((le_max_left ρ rE).trans (le_max_left (max ρ rE) rA))
      norm₈ := fun u => (hn₈ u).trans ((le_max_right ρ rE).trans (le_max_left (max ρ rE) rA))
      chart₁ := hc₁
      chart₂ := fun u => (hc₂ u).trans rfl
      chart₃ := hc₃
      chart₄ := fun u => (hc₄ u).trans rfl
      chart₅ := hc₅
      chart₆ := fun u => (hc₆ u).trans rfl
      chart₇ := hc₇
      chart₈ := fun u => (hc₈ u).trans rfl } with hPdef
  have j12 : eta₁ 1 = eta₂ 0 := P.join₁₂ hr
  have j23 : eta₂ 1 = eta₃ 0 := P.join₂₃ hr
  have j34 : eta₃ 1 = eta₄ 0 := P.join₃₄ hr
  have j45 : eta₄ 1 = eta₅ 0 := P.join₄₅ hr
  have j56 : eta₅ 1 = eta₆ 0 := P.join₅₆ hr
  have j67 : eta₆ 1 = eta₇ 0 := P.join₆₇ hr
  have j78 : eta₇ 1 = eta₈ 0 := P.join₇₈ hr
  have j81 : eta₈ 1 = eta₁ 0 := P.join₈₁ hr
  -- the four connectors have their first label forced by the after arcs
  have hlp₁ : p₁.1 = .positive := by
    refine eq_positive_of_signedBranch_pos (hq₂a 1) ?_
    rw [j23]; exact hx₃ 0
  have hlp₂ : p₂.1 = .positive := by
    refine eq_positive_of_signedBranch_pos (hq₄a 0) ?_
    rw [← j34]; exact hx₃ 1
  have hlp₃ : p₃.1 = .negative := by
    refine eq_negative_of_signedBranch_pos (hq₆a 1) ?_
    rw [j67]; exact hx₇ 0
  have hlp₀ : p₀.1 = .negative := by
    refine eq_negative_of_signedBranch_pos (hq₈a 0) ?_
    rw [← j78]; exact hx₇ 1
  have hx₂ : ∀ u : I, 0 < eta₂ u 0 := by
    intro u; have h := hq₂a u; rw [hlp₁] at h; exact h
  have hx₄ : ∀ u : I, 0 < eta₄ u 0 := by
    intro u; have h := hq₄a u; rw [hlp₂] at h; exact h
  have hx₆ : ∀ u : I, eta₆ u 0 < 0 := by
    intro u; have h := hq₆a u; rw [hlp₃] at h
    exact neg_of_signedBranch_pos_negative h
  have hx₈ : ∀ u : I, eta₈ u 0 < 0 := by
    intro u; have h := hq₈a u; rw [hlp₀] at h
    exact neg_of_signedBranch_pos_negative h
  rcases hsg with hsg | hsg <;> rcases htg with htg | htg
  · exfalso
    refine hnoteq ?_
    rw [hbranch₁ .positive (hsg 0), hbranch₅ .positive (htg 0)]
  · -- clockwise
    have hlq₁ : p₁.2 = .positive := by
      refine eq_positive_of_signedBranch_pos (hq₂b 0) ?_
      rw [← j12]; exact hsg 1
    have hlq₂ : p₂.2 = .negative := by
      refine eq_negative_of_signedBranch_pos (hq₄b 1) ?_
      rw [j45]; exact htg 0
    have hlq₃ : p₃.2 = .negative := by
      refine eq_negative_of_signedBranch_pos (hq₆b 0) ?_
      rw [← j56]; exact htg 1
    have hlq₀ : p₀.2 = .positive := by
      refine eq_positive_of_signedBranch_pos (hq₈b 1) ?_
      rw [j81]; exact hsg 0
    refine Or.inr (Or.inl ⟨hsg, hx₂, ?_, hx₃, hx₄, ?_, htg, hx₆, ?_, hx₇,
      hx₈, ?_⟩)
    · intro u; have h := hq₂b u; rw [hlq₁] at h; exact h
    · intro u; have h := hq₄b u; rw [hlq₂] at h
      exact neg_of_signedBranch_pos_negative h
    · intro u; have h := hq₆b u; rw [hlq₃] at h
      exact neg_of_signedBranch_pos_negative h
    · intro u; have h := hq₈b u; rw [hlq₀] at h; exact h
  · -- south
    have hlq₁ : p₁.2 = .negative := by
      refine eq_negative_of_signedBranch_pos (hq₂b 0) ?_
      rw [← j12]; exact hsg 1
    have hlq₂ : p₂.2 = .positive := by
      refine eq_positive_of_signedBranch_pos (hq₄b 1) ?_
      rw [j45]; exact htg 0
    have hlq₃ : p₃.2 = .positive := by
      refine eq_positive_of_signedBranch_pos (hq₆b 0) ?_
      rw [← j56]; exact htg 1
    have hlq₀ : p₀.2 = .negative := by
      refine eq_negative_of_signedBranch_pos (hq₈b 1) ?_
      rw [j81]; exact hsg 0
    refine Or.inr (Or.inr (Or.inl ⟨hsg, hx₂, ?_, hx₃, hx₄, ?_, htg, hx₆, ?_,
      hx₇, hx₈, ?_⟩))
    · intro u; have h := hq₂b u; rw [hlq₁] at h
      exact neg_of_signedBranch_pos_negative h
    · intro u; have h := hq₄b u; rw [hlq₂] at h; exact h
    · intro u; have h := hq₆b u; rw [hlq₃] at h; exact h
    · intro u; have h := hq₈b u; rw [hlq₀] at h
      exact neg_of_signedBranch_pos_negative h
  · exfalso
    refine hnoteq ?_
    rw [hbranch₁ .negative (by
        have := hsg 0
        show (0:ℝ) < -(eta₁ 0 1)
        linarith),
      hbranch₅ .negative (by
        have := htg 0
        show (0:ℝ) < -(eta₅ 0 1)
        linarith)]

end Merge

section Split

variable {n : ℕ} {C : FramedLevelCobordism n}
variable {center : EuclideanSpace ℝ (Fin (n + 2))}
variable {M : StandardMorseEventAt (n := n) C center}

open StandardMorseEventAt.EmbeddedShrink

/-- **The octagon chart reading of a pinned split-side band.** -/
theorem saddleBandOctagonReading_split_twoRadius
    (T : M.EmbeddedShrink) (Hs : M.FullRadiusSmooth) (hindex : M.index = .saddle)
    {ρ eps s rE rA : ℝ} (hρ : 0 < ρ) (hb : 0 < s) (hs : s ^ 2 < ρ ^ 2)
    (hρrad : ρ < T.radius) (hErad : rE < T.radius)
    (hArad : rA < T.radius)
    (hregneg : sliceRegular C.G (tcoord center - s ^ 2))
    (hregpos : sliceRegular C.G (tcoord center + s ^ 2))
    (Vneg : TamedField (T.saddleNegativeSlice s hregneg))
    (Vpos : TamedField (T.saddlePositiveSlice s hregpos))
    (R : CompactTimeTamedField C.toLevelCobordismData
      (criticalSliceExteriorCore C.toLevelCobordismData center
        (tcoord center) (eps / 2)))
    {e₁ e₂ : SaddleBranch} (hlab : e₁ ≠ e₂)
    (hne : T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
        hregpos Vpos ≠
      T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
        hregpos Vpos)
    (F : SaddleFlowBandMarking R hregpos hregneg Vpos Vneg
      (T.saddlePositiveBranchOrbitIndex hindex e₁ ρ s hρ hs hρrad hregpos Vpos)
      (T.saddlePositiveBranchOrbitIndex hindex e₂ ρ s hρ hs hρrad hregpos Vpos)
      (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
        hregneg Vneg))
    (hprov : T.RebasedSplitBandProvenance hindex hρ hs hρrad hregneg hregpos
      Vneg Vpos R F)
    (hconn : ∀ (p : SaddleBranch × SaddleBranch)
      (x₀ : EuclideanSpace ℝ (Fin (n + 2))) (dt : C(I, ℝ)),
      x₀ ∈ criticalSliceExteriorCore C.toLevelCobordismData center
        (tcoord center) (eps / 2) →
      x₀ = R.base.flow (M.saddleNegativeBoundaryEnd p.2 p.1 ρ s) (-(-(s ^ 2))) →
      (∀ w : I, |dt w| ≤ s ^ 2) →
      ∃ η : C(I, EuclideanSpace ℝ (Fin 2)), (∀ w : I, ‖η w‖ ≤ rE) ∧
        (∀ w : I, 0 < signedBranch p.1 (η w 0)) ∧
        (∀ w : I, 0 < signedBranch p.2 (η w 1)) ∧
        (∀ w : I, M.localPoint (η w) = R.base.flow x₀ (dt w)))
    (harc₁ : ∃ η : C(I, EuclideanSpace ℝ (Fin 2)), (∀ u : I, ‖η u‖ ≤ rA) ∧
      ∀ u : I, M.localPoint (η u) = ambientOfRegularPath (bandArc₁ F) u)
    (harc₅ : ∃ η : C(I, EuclideanSpace ℝ (Fin 2)), (∀ u : I, ‖η u‖ ≤ rA) ∧
      ∀ u : I, M.localPoint (η u) = ambientOfRegularPath (bandArc₅ F) u) :
    SaddleBandOctagonReading T F := by
  classical
  have hs0 : s ≠ 0 := ne_of_gt hb
  have hρM : ρ < M.radius := hρrad.trans_le T.radius_le
  have hAM : rA < M.radius := hArad.trans_le T.radius_le
  have hEM : rE < M.radius := hErad.trans_le T.radius_le
  obtain ⟨hdb, hda, hcut3, hafter3, hafter7, hafterEnd,
    ⟨p₀, hp₀⟩, ⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩, ⟨p₃, hp₃⟩⟩ := hprov
  have hafterSpace : ∀ v : I,
      spacePart (((F.ambientAfterLoop v :
        ↥C.toLevelCobordismData.regularPoints) :
        EuclideanSpace ℝ (Fin (n + 2)))) = F.afterParam.curve v := by
    intro v
    rw [F.ambientAfterLoop_coe v]
    exact spacePart_spaceTime _ _
  have hafterTime : ∀ v : I,
      tcoord (((F.ambientAfterLoop v :
        ↥C.toLevelCobordismData.regularPoints) :
        EuclideanSpace ℝ (Fin (n + 2)))) = tcoord center - s ^ 2 := by
    intro v
    rw [F.ambientAfterLoop_coe v]
    exact tcoord_spaceTime _ _
  -- ARC 3
  have hmem₃ : ∀ u : I, spacePart (ambientOfRegularPath (bandArc₃ F) u) ∈
      Set.range (T.saddleNegativeSpatialSegment .positive ρ s hρ hs hρrad) := by
    intro u
    have h : ambientOfRegularPath (bandArc₃ F) u =
        (((F.ambientAfterLoop
          (Set.Icc.convexComb F.afterCut₁ F.afterCut₂ u) :
          ↥C.toLevelCobordismData.regularPoints) :
          EuclideanSpace ℝ (Fin (n + 2)))) := rfl
    rw [h, hafterSpace]
    exact hafter3 u
  have htime₃ : ∀ u : I,
      tcoord (ambientOfRegularPath (bandArc₃ F) u) = tcoord center - s ^ 2 := by
    intro u
    have h : ambientOfRegularPath (bandArc₃ F) u =
        (((F.ambientAfterLoop
          (Set.Icc.convexComb F.afterCut₁ F.afterCut₂ u) :
          ↥C.toLevelCobordismData.regularPoints) :
          EuclideanSpace ℝ (Fin (n + 2)))) := rfl
    rw [h, hafterTime]
  obtain ⟨eta₃, hn₃, hsg₃, hc₃⟩ :=
    T.exists_chartMap_sign_of_saddleNegativeSpatialSegment hindex .positive hρ
      hs0 hs hρrad (ambientOfRegularPath (bandArc₃ F)) hmem₃ htime₃
  have hx₃ : ∀ u : I, 0 < eta₃ u 1 := fun u => hsg₃ u
  -- ARC 7
  have harc₇val : ∀ u : I, ∃ v : I,
      ambientOfRegularPath (bandArc₇ F) u =
        (((F.ambientAfterLoop v : ↥C.toLevelCobordismData.regularPoints) :
          EuclideanSpace ℝ (Fin (n + 2)))) ∧
      F.afterParam.curve v ∈
        Set.range (T.saddleNegativeSpatialSegment .negative ρ s hρ hs hρrad) := by
    intro u
    show ∃ v : I,
      ((((Submission.loopWrap F.ambientAfterLoop F.afterCut₃ F.afterCut₀) u :
        ↥C.toLevelCobordismData.regularPoints) :
        EuclideanSpace ℝ (Fin (n + 2)))) = _ ∧ _
    rw [Submission.loopWrap, Path.trans_apply]
    split_ifs with hcase
    · refine ⟨Set.Icc.convexComb F.afterCut₃ (1 : I) _, rfl, ?_⟩
      have hone : Set.Icc.convexComb F.afterCut₃ (1 : I)
          (⟨2 * (u : ℝ), by constructor <;> [linarith [u.2.1]; linarith]⟩ : I)
            = (1 : I) := by
        apply Subtype.ext
        show (1 - (2 * (u : ℝ))) * (F.afterCut₃ : ℝ) + (2 * (u : ℝ)) * 1 = 1
        rw [hcut3]
        show (1 - (2 * (u : ℝ))) * (1 : ℝ) + (2 * (u : ℝ)) * 1 = 1
        ring
      rw [hone]
      exact hafterEnd
    · exact ⟨Set.Icc.convexComb (0 : I) F.afterCut₀ _, rfl, hafter7 _⟩
  have hmem₇ : ∀ u : I, spacePart (ambientOfRegularPath (bandArc₇ F) u) ∈
      Set.range (T.saddleNegativeSpatialSegment .negative ρ s hρ hs hρrad) := by
    intro u
    obtain ⟨v, hv, hvmem⟩ := harc₇val u
    rw [hv, hafterSpace]
    exact hvmem
  have htime₇ : ∀ u : I,
      tcoord (ambientOfRegularPath (bandArc₇ F) u) = tcoord center - s ^ 2 := by
    intro u
    obtain ⟨v, hv, -⟩ := harc₇val u
    rw [hv, hafterTime]
  obtain ⟨eta₇, hn₇, hsg₇, hc₇⟩ :=
    T.exists_chartMap_sign_of_saddleNegativeSpatialSegment hindex .negative hρ
      hs0 hs hρrad (ambientOfRegularPath (bandArc₇ F)) hmem₇ htime₇
  have hx₇ : ∀ u : I, eta₇ u 1 < 0 := fun u =>
    neg_of_signedBranch_pos_negative (hsg₇ u)
  -- the connector flow-time bound
  have hdtbound : ∀ w : I, |bandConnectorTime F w| ≤ s ^ 2 := by
    intro w
    change |(1 - (w : ℝ)) * F.dbefore + (w : ℝ) * F.dafter| ≤ s ^ 2
    rw [hdb, hda, abs_le]
    have h0 : (0 : ℝ) ≤ (w : ℝ) := w.2.1
    have h1 : (w : ℝ) ≤ 1 := w.2.2
    have hsq : (0 : ℝ) ≤ s ^ 2 := sq_nonneg s
    constructor <;> nlinarith
  have hdtbound' : ∀ w : I, |bandConnectorTimeRev F w| ≤ s ^ 2 := fun w =>
    hdtbound _
  -- CONNECTORS
  obtain ⟨eta₂, hn₂, hq₂a, hq₂b, hc₂⟩ :=
    hconn p₁ (F.coreArc₁ 1) (bandConnectorTime F) (F.coreArc₁_mem 1) hp₁ hdtbound
  obtain ⟨eta₄, hn₄, hq₄a, hq₄b, hc₄⟩ :=
    hconn p₂ (F.coreArc₂ 0) (bandConnectorTimeRev F) (F.coreArc₂_mem 0) hp₂ hdtbound'
  obtain ⟨eta₆, hn₆, hq₆a, hq₆b, hc₆⟩ :=
    hconn p₃ (F.coreArc₂ 1) (bandConnectorTime F) (F.coreArc₂_mem 1) hp₃ hdtbound
  obtain ⟨eta₈, hn₈, hq₈a, hq₈b, hc₈⟩ :=
    hconn p₀ (F.coreArc₁ 0) (bandConnectorTimeRev F) (F.coreArc₁_mem 0) hp₀ hdtbound'
  -- BEFORE ARCS
  obtain ⟨eta₁, hn₁, hc₁⟩ := harc₁
  obtain ⟨eta₅, hn₅, hc₅⟩ := harc₅
  have hbeforeSpace : ∀ v : I,
      spacePart (((F.ambientBefore₁Loop v :
        ↥C.toLevelCobordismData.regularPoints) :
        EuclideanSpace ℝ (Fin (n + 2)))) = F.before₁Param.curve v := by
    intro v
    rw [F.ambientBefore₁Loop_coe v]
    exact spacePart_spaceTime _ _
  have hbeforeSpace₂ : ∀ v : I,
      spacePart (((F.ambientBefore₂Loop v :
        ↥C.toLevelCobordismData.regularPoints) :
        EuclideanSpace ℝ (Fin (n + 2)))) = F.before₂Param.curve v := by
    intro v
    rw [F.ambientBefore₂Loop_coe v]
    exact spacePart_spaceTime _ _
  have hlvl₁ : PathAll (fun x : ↥C.toLevelCobordismData.regularPoints =>
      tcoord ((x : EuclideanSpace ℝ (Fin (n + 2)))) = tcoord center + s ^ 2)
      F.ambientBefore₁Loop := by
    intro v
    rw [F.ambientBefore₁Loop_coe v]
    exact tcoord_spaceTime _ _
  have hlvl₂ : PathAll (fun x : ↥C.toLevelCobordismData.regularPoints =>
      tcoord ((x : EuclideanSpace ℝ (Fin (n + 2)))) = tcoord center + s ^ 2)
      F.ambientBefore₂Loop := by
    intro v
    rw [F.ambientBefore₂Loop_coe v]
    exact tcoord_spaceTime _ _
  have hOrb₁ : PathAll (fun x : ↥C.toLevelCobordismData.regularPoints =>
      spacePart ((x : EuclideanSpace ℝ (Fin (n + 2)))) ∈
        ((T.saddlePositiveBranchOrbitIndex hindex e₁ ρ s hρ hs hρrad hregpos
          Vpos : Vpos.OrbitIndex) :
          Set (EuclideanSpace ℝ (Fin (n + 1))))) F.ambientBefore₁Loop := by
    intro v
    rw [hbeforeSpace v, Vpos.orbitPoint_orbit _]
    exact (Vpos.orbit_eq_of_mem F.before₁Param_orbit).ge
      (F.before₁Param.curve_mem_orbit v)
  have hOrb₂ : PathAll (fun x : ↥C.toLevelCobordismData.regularPoints =>
      spacePart ((x : EuclideanSpace ℝ (Fin (n + 2)))) ∈
        ((T.saddlePositiveBranchOrbitIndex hindex e₂ ρ s hρ hs hρrad hregpos
          Vpos : Vpos.OrbitIndex) :
          Set (EuclideanSpace ℝ (Fin (n + 1))))) F.ambientBefore₂Loop := by
    intro v
    rw [hbeforeSpace₂ v, Vpos.orbitPoint_orbit _]
    exact (Vpos.orbit_eq_of_mem F.before₂Param_orbit).ge
      (F.before₂Param.curve_mem_orbit v)
  have htime₁ : ∀ u : I,
      tcoord (M.localPoint (eta₁ u)) = tcoord center + s ^ 2 := by
    intro u
    rw [hc₁ u]
    exact ((hlvl₁.loopWrap F.before₁Cut₁ F.before₁Cut₀).symm) u
  have htime₅ : ∀ u : I,
      tcoord (M.localPoint (eta₅ u)) = tcoord center + s ^ 2 := by
    intro u
    rw [hc₅ u]
    exact ((hlvl₂.loopWrap F.before₂Cut₁ F.before₂Cut₀).symm) u
  have hmemO₁ : ∀ u : I, spacePart (M.localPoint (eta₁ u)) ∈
      ((T.saddlePositiveBranchOrbitIndex hindex e₁ ρ s hρ hs hρrad hregpos
        Vpos : Vpos.OrbitIndex) :
        Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    intro u
    rw [hc₁ u]
    exact ((hOrb₁.loopWrap F.before₁Cut₁ F.before₁Cut₀).symm) u
  have hmemO₂ : ∀ u : I, spacePart (M.localPoint (eta₅ u)) ∈
      ((T.saddlePositiveBranchOrbitIndex hindex e₂ ρ s hρ hs hρrad hregpos
        Vpos : Vpos.OrbitIndex) :
        Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    intro u
    rw [hc₅ u]
    exact ((hOrb₂.loopWrap F.before₂Cut₁ F.before₂Cut₀).symm) u
  have hnorm₁ : ∀ u : I, ‖eta₁ u‖ < M.radius := fun u => (hn₁ u).trans_lt hAM
  have hnorm₅ : ∀ u : I, ‖eta₅ u‖ < M.radius := fun u => (hn₅ u).trans_lt hAM
  have hsg : (∀ u : I, 0 < eta₁ u 0) ∨ (∀ u : I, eta₁ u 0 < 0) :=
    chartMap_after_fst_sign (M := M) hindex hs0 eta₁ hnorm₁ htime₁
  have htg : (∀ u : I, 0 < eta₅ u 0) ∨ (∀ u : I, eta₅ u 0 < 0) :=
    chartMap_after_fst_sign (M := M) hindex hs0 eta₅ hnorm₅ htime₅
  have hbranch₁ : ∀ b : SaddleBranch, 0 < signedBranch b (eta₁ 0 0) →
      T.saddlePositiveBranchOrbitIndex hindex e₁ ρ s hρ hs hρrad hregpos Vpos =
        T.saddlePositiveBranchOrbitIndex hindex b ρ s hρ hs hρrad hregpos
          Vpos := by
    intro b hbsign
    have hmemb : spacePart (M.param (eta₁ 0)) ∈
        ((T.saddlePositiveBranchOrbitIndex hindex b ρ s hρ hs hρrad hregpos
          Vpos : Vpos.OrbitIndex) :
          Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
      T.mem_saddlePositiveBranchOrbit_of_chartParam Hs hindex b ρ s (eta₁ 0)
        (chartParam_quadratic_after (M := M) hindex (hnorm₁ 0) (htime₁ 0))
        hbsign hρ hs hρrad (hnorm₁ 0) hregpos Vpos rfl
    by_contra hcon
    exact Set.disjoint_left.mp
      (Vpos.orbitFinset_pairwise_disjoint _
        (T.saddlePositiveBranchOrbitIndex hindex e₁ ρ s hρ hs hρrad hregpos
          Vpos).property _
        (T.saddlePositiveBranchOrbitIndex hindex b ρ s hρ hs hρrad hregpos
          Vpos).property (fun h => hcon (Subtype.ext h)))
      (hmemO₁ 0) hmemb
  have hbranch₅ : ∀ b : SaddleBranch, 0 < signedBranch b (eta₅ 0 0) →
      T.saddlePositiveBranchOrbitIndex hindex e₂ ρ s hρ hs hρrad hregpos Vpos =
        T.saddlePositiveBranchOrbitIndex hindex b ρ s hρ hs hρrad hregpos
          Vpos := by
    intro b hbsign
    have hmemb : spacePart (M.param (eta₅ 0)) ∈
        ((T.saddlePositiveBranchOrbitIndex hindex b ρ s hρ hs hρrad hregpos
          Vpos : Vpos.OrbitIndex) :
          Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
      T.mem_saddlePositiveBranchOrbit_of_chartParam Hs hindex b ρ s (eta₅ 0)
        (chartParam_quadratic_after (M := M) hindex (hnorm₅ 0) (htime₅ 0))
        hbsign hρ hs hρrad (hnorm₅ 0) hregpos Vpos rfl
    by_contra hcon
    exact Set.disjoint_left.mp
      (Vpos.orbitFinset_pairwise_disjoint _
        (T.saddlePositiveBranchOrbitIndex hindex e₂ ρ s hρ hs hρrad hregpos
          Vpos).property _
        (T.saddlePositiveBranchOrbitIndex hindex b ρ s hρ hs hρrad hregpos
          Vpos).property (fun h => hcon (Subtype.ext h)))
      (hmemO₂ 0) hmemb
  have hnoteq : T.saddlePositiveBranchOrbitIndex hindex e₁ ρ s hρ hs hρrad
        hregpos Vpos =
      T.saddlePositiveBranchOrbitIndex hindex e₂ ρ s hρ hs hρrad hregpos
        Vpos → False := by
    intro heq12
    cases e₁ <;> cases e₂ <;>
      first
        | exact hlab rfl
        | exact hne heq12
        | exact hne heq12.symm
  set r : ℝ := max (max ρ rE) rA with hrdef
  have hr : r < T.radius := max_lt (max_lt hρrad hErad) hArad
  refine ⟨r, hr, ?_⟩
  set P : OctagonPlacement T F r :=
    { eta₁ := eta₁, eta₂ := eta₂, eta₃ := eta₃, eta₄ := eta₄,
      eta₅ := eta₅, eta₆ := eta₆, eta₇ := eta₇, eta₈ := eta₈
      norm₁ := fun u => (hn₁ u).trans (le_max_right (max ρ rE) rA)
      norm₂ := fun u => (hn₂ u).trans ((le_max_right ρ rE).trans (le_max_left (max ρ rE) rA))
      norm₃ := fun u => (hn₃ u).trans ((le_max_left ρ rE).trans (le_max_left (max ρ rE) rA))
      norm₄ := fun u => (hn₄ u).trans ((le_max_right ρ rE).trans (le_max_left (max ρ rE) rA))
      norm₅ := fun u => (hn₅ u).trans (le_max_right (max ρ rE) rA)
      norm₆ := fun u => (hn₆ u).trans ((le_max_right ρ rE).trans (le_max_left (max ρ rE) rA))
      norm₇ := fun u => (hn₇ u).trans ((le_max_left ρ rE).trans (le_max_left (max ρ rE) rA))
      norm₈ := fun u => (hn₈ u).trans ((le_max_right ρ rE).trans (le_max_left (max ρ rE) rA))
      chart₁ := hc₁
      chart₂ := fun u => (hc₂ u).trans rfl
      chart₃ := hc₃
      chart₄ := fun u => (hc₄ u).trans rfl
      chart₅ := hc₅
      chart₆ := fun u => (hc₆ u).trans rfl
      chart₇ := hc₇
      chart₈ := fun u => (hc₈ u).trans rfl } with hPdef
  refine ⟨P, ?_⟩
  have j12 : eta₁ 1 = eta₂ 0 := P.join₁₂ hr
  have j23 : eta₂ 1 = eta₃ 0 := P.join₂₃ hr
  have j34 : eta₃ 1 = eta₄ 0 := P.join₃₄ hr
  have j45 : eta₄ 1 = eta₅ 0 := P.join₄₅ hr
  have j56 : eta₅ 1 = eta₆ 0 := P.join₅₆ hr
  have j67 : eta₆ 1 = eta₇ 0 := P.join₆₇ hr
  have j78 : eta₇ 1 = eta₈ 0 := P.join₇₈ hr
  have j81 : eta₈ 1 = eta₁ 0 := P.join₈₁ hr
  have hlq₁ : p₁.2 = .positive := by
    refine eq_positive_of_signedBranch_pos (hq₂b 1) ?_
    rw [j23]; exact hx₃ 0
  have hlq₂ : p₂.2 = .positive := by
    refine eq_positive_of_signedBranch_pos (hq₄b 0) ?_
    rw [← j34]; exact hx₃ 1
  have hlq₃ : p₃.2 = .negative := by
    refine eq_negative_of_signedBranch_pos (hq₆b 1) ?_
    rw [j67]; exact hx₇ 0
  have hlq₀ : p₀.2 = .negative := by
    refine eq_negative_of_signedBranch_pos (hq₈b 0) ?_
    rw [← j78]; exact hx₇ 1
  have hy₂ : ∀ u : I, 0 < eta₂ u 1 := by
    intro u; have h := hq₂b u; rw [hlq₁] at h; exact h
  have hy₄ : ∀ u : I, 0 < eta₄ u 1 := by
    intro u; have h := hq₄b u; rw [hlq₂] at h; exact h
  have hy₆ : ∀ u : I, eta₆ u 1 < 0 := by
    intro u; have h := hq₆b u; rw [hlq₃] at h
    exact neg_of_signedBranch_pos_negative h
  have hy₈ : ∀ u : I, eta₈ u 1 < 0 := by
    intro u; have h := hq₈b u; rw [hlq₀] at h
    exact neg_of_signedBranch_pos_negative h
  rcases hsg with hsg | hsg <;> rcases htg with htg | htg
  · exfalso
    refine hnoteq ?_
    rw [hbranch₁ .positive (hsg 0), hbranch₅ .positive (htg 0)]
  · -- east
    have hlp₁ : p₁.1 = .positive := by
      refine eq_positive_of_signedBranch_pos (hq₂a 0) ?_
      rw [← j12]; exact hsg 1
    have hlp₂ : p₂.1 = .negative := by
      refine eq_negative_of_signedBranch_pos (hq₄a 1) ?_
      rw [j45]; exact htg 0
    have hlp₃ : p₃.1 = .negative := by
      refine eq_negative_of_signedBranch_pos (hq₆a 0) ?_
      rw [← j56]; exact htg 1
    have hlp₀ : p₀.1 = .positive := by
      refine eq_positive_of_signedBranch_pos (hq₈a 1) ?_
      rw [j81]; exact hsg 0
    refine Or.inr (Or.inr (Or.inr (Or.inl
      ⟨hsg, ?_, hy₂, hx₃, ?_, hy₄, htg, ?_, hy₆, hx₇, ?_, hy₈⟩)))
    · intro u; have h := hq₂a u; rw [hlp₁] at h; exact h
    · intro u; have h := hq₄a u; rw [hlp₂] at h
      exact neg_of_signedBranch_pos_negative h
    · intro u; have h := hq₆a u; rw [hlp₃] at h
      exact neg_of_signedBranch_pos_negative h
    · intro u; have h := hq₈a u; rw [hlp₀] at h; exact h
  · -- west
    have hlp₁ : p₁.1 = .negative := by
      refine eq_negative_of_signedBranch_pos (hq₂a 0) ?_
      rw [← j12]; exact hsg 1
    have hlp₂ : p₂.1 = .positive := by
      refine eq_positive_of_signedBranch_pos (hq₄a 1) ?_
      rw [j45]; exact htg 0
    have hlp₃ : p₃.1 = .positive := by
      refine eq_positive_of_signedBranch_pos (hq₆a 0) ?_
      rw [← j56]; exact htg 1
    have hlp₀ : p₀.1 = .negative := by
      refine eq_negative_of_signedBranch_pos (hq₈a 1) ?_
      rw [j81]; exact hsg 0
    refine Or.inr (Or.inr (Or.inr (Or.inr
      ⟨hsg, ?_, hy₂, hx₃, ?_, hy₄, htg, ?_, hy₆, hx₇, ?_, hy₈⟩)))
    · intro u; have h := hq₂a u; rw [hlp₁] at h
      exact neg_of_signedBranch_pos_negative h
    · intro u; have h := hq₄a u; rw [hlp₂] at h; exact h
    · intro u; have h := hq₆a u; rw [hlp₃] at h; exact h
    · intro u; have h := hq₈a u; rw [hlp₀] at h
      exact neg_of_signedBranch_pos_negative h
  · exfalso
    refine hnoteq ?_
    rw [hbranch₁ .negative (by
        have := hsg 0
        show (0:ℝ) < -(eta₁ 0 0)
        linarith),
      hbranch₅ .negative (by
        have := htg 0
        show (0:ℝ) < -(eta₅ 0 0)
        linarith)]

end Split

end Submission
