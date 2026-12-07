import Submission.ProductionMorseSaddleBeforeArcCircleCut

/-!
# The covering inclusion from the two chart-boundary endpoints

`ProductionMorseSaddleBeforeArcCircleCut` proved the topological step.  This
file instantiates it on a before component of a saddle event, turning the
covering inclusion of `SaddleBandBeforeArcsCovering` into the single
membership statement

> **both chart-boundary ends of the local branch `b` at radius `ρ` lie on the
> first half of the before parametrization.**

Concretely, for a once-around parametrization `P` of the before component
`O = saddleNegativeBranchOrbitIndex hindex b ρ s` whose first half
`z ↦ P.curve (Set.Icc.convexComb 0 halfI z)` is the band's transported exterior
cut `psi`, `saddleNegativeBranchOrbit_diff_segment_subset_halfArc` gives

```
(O : Set _) ∖ Set.range (saddleNegativeSpatialSegment b ρ s) ⊆ Set.range psi
```

from

* `P.curve 0 ∈ Set.range (saddleNegativeSpatialSegment b ρ s)` — the base point
  of the transported cut is chart local, which
  `exists_saddleEndpointLevelParamCapture` together with
  `spacePart_param_mem_own_saddleNegativeSpatialSegment` supplies;
* `P.curve 0` is neither of the two chart-boundary ends at radius `ρ` — the
  same capture, through
  `spacePart_param_ne_saddleNegativeBoundaryEnd_of_norm_lt`, since the captured
  parameter norm is *strictly* below `ρ`;
* **the two chart-boundary ends at radius `ρ` lie on `Set.range psi`.**

Only the last item is not already a theorem of the development; it is the
whole remaining content of the saddle side, and it is what
`SaddleBandBeforeArcEndpointsCaptured` below names.

The dual statement for a positive-slice branch (the split side) is proved the
same way.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

open Set Function Metric Filter
open scoped Topology unitInterval

namespace Submission

/-! ## The first half of a once-around parametrization is embedded -/

section HalfArc

variable {n : ℕ} {X : FramedLevelSet n} {V : TamedField X}

theorem zero_ne_halfI : (0 : I) ≠ halfI := by
  intro h
  have h' : ((0 : I) : ℝ) = ((halfI : I) : ℝ) := congrArg Subtype.val h
  rw [show ((0 : I) : ℝ) = 0 from rfl, show ((halfI : I) : ℝ) = 1 / 2 from rfl]
    at h'
  norm_num at h'

theorem coe_convexComb_zero_halfI (z : I) :
    ((Set.Icc.convexComb (0 : I) halfI z : I) : ℝ) = (z : ℝ) / 2 := by
  rw [Set.Icc.coe_convexComb]
  show (1 - (z : ℝ)) * (0 : ℝ) + (z : ℝ) * (1 / 2 : ℝ) = (z : ℝ) / 2
  ring

/-- **The first half of a once-around parametrization is injective.**  A
coincidence of `curve` values can only come from the identification of the two
interval ends, and no point of `[0, 1/2]` is `1`. -/
theorem injective_halfArc (P : SimpleClosedOrbitParam X V) :
    Function.Injective
      (fun z : I => P.curve (Set.Icc.convexComb (0 : I) halfI z)) := by
  intro z z' h
  have hone : ((1 : I) : ℝ) = 1 := rfl
  rcases P.curve_eq_cases h with hcase | ⟨_, hc2⟩ | ⟨hc1, _⟩
  · exact injective_convexComb zero_ne_halfI hcase
  · have hval := congrArg Subtype.val hc2
    rw [coe_convexComb_zero_halfI, hone] at hval
    have := z'.2.2
    linarith
  · have hval := congrArg Subtype.val hc1
    rw [coe_convexComb_zero_halfI, hone] at hval
    have := z.2.2
    linarith

/-- The first half of a once-around parametrization, as a continuous map. -/
def halfArc (P : SimpleClosedOrbitParam X V) :
    C(I, EuclideanSpace ℝ (Fin (n + 1))) where
  toFun z := P.curve (Set.Icc.convexComb (0 : I) halfI z)
  continuous_toFun :=
    P.curve.continuous.comp (Set.Icc.continuous_convexComb _ _)

@[simp] theorem halfArc_apply (P : SimpleClosedOrbitParam X V) (z : I) :
    halfArc P z = P.curve (Set.Icc.convexComb (0 : I) halfI z) := rfl

theorem halfArc_zero (P : SimpleClosedOrbitParam X V) :
    halfArc P 0 = P.curve 0 := by
  rw [halfArc_apply, Set.Icc.convexComb_zero]

end HalfArc

/-! ## The covering inclusion on one before component -/

namespace StandardMorseEventAt.EmbeddedShrink

variable {n : ℕ} {C : FramedLevelCobordism n}
variable {center : EuclideanSpace ℝ (Fin (n + 2))}
variable {M : StandardMorseEventAt (n := n) C center}

/-- **The covering inclusion on a negative-slice branch component.**

Everything on the component `O` outside the local branch segment lies on the
first half of `P`, provided the first half passes through both chart-boundary
ends of the branch and `P.curve 0` is an interior chart point of the
segment. -/
theorem saddleNegativeBranchOrbit_diff_segment_subset_halfArc
    (T : M.EmbeddedShrink) (hindex : M.index = .saddle) (b : SaddleBranch)
    {ρ s : ℝ} (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2) (hρrad : ρ < T.radius)
    (hreg : sliceRegular C.G (tcoord center - s ^ 2))
    (V : TamedField (T.saddleNegativeSlice s hreg))
    (P : SimpleClosedOrbitParam (T.saddleNegativeSlice s hreg) V)
    (hP : V.orbitPoint (T.saddleNegativeBranchOrbitIndex hindex b ρ s hρ hs
        hρrad hreg V) ∈ V.orbit P.p)
    (hstart : P.curve 0 ∈
      Set.range (T.saddleNegativeSpatialSegment b ρ s hρ hs hρrad))
    (hstartne : ∀ e : SaddleBranch,
      P.curve 0 ≠ spacePart (M.saddleNegativeBoundaryEnd b e ρ s))
    (hmark : ∀ e : SaddleBranch,
      spacePart (M.saddleNegativeBoundaryEnd b e ρ s) ∈
        Set.range (halfArc P)) :
    ((T.saddleNegativeBranchOrbitIndex hindex b ρ s hρ hs hρrad hreg V :
        V.OrbitIndex) : Set (EuclideanSpace ℝ (Fin (n + 1)))) \
        Set.range (T.saddleNegativeSpatialSegment b ρ s hρ hs hρrad) ⊆
      Set.range (halfArc P) := by
  classical
  set O := T.saddleNegativeBranchOrbitIndex hindex b ρ s hρ hs hρrad hreg V
    with hO
  set A := T.saddleNegativeBranchCyclicMarking hindex b ρ s hρ hs hρrad hreg V
    with hA
  -- the orbit of the marking's base point is the component `O`
  have horbitEq : (O : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      V.orbit P.p := by
    rw [V.orbitPoint_orbit O, V.orbit_eq_of_mem hP]
  have hbase : (T.saddleNegativeBranchOrbitParam hindex b ρ s hρ hs hρrad
      hreg V).p = V.orbitPoint O := rfl
  have horbitBase : V.orbit
      (T.saddleNegativeBranchOrbitParam hindex b ρ s hρ hs hρrad hreg V).p =
      V.orbit P.p := by
    rw [hbase, ← V.orbitPoint_orbit O, horbitEq]
  have hgamma : ∀ u : I, halfArc P u ∈ V.orbit
      (T.saddleNegativeBranchOrbitParam hindex b ρ s hρ hs hρrad hreg V).p := by
    intro u
    rw [horbitBase]
    exact P.curve_mem_orbit _
  have hinj : Function.Injective (halfArc P) := injective_halfArc P
  have hpoint : ∀ i : Fin 2, A.point i =
      spacePart (M.saddleNegativeBoundaryEnd b (saddleBranchOfFinTwo i) ρ s) :=
    fun _ => rfl
  have h0 : A.point 0 ∈ Set.range (halfArc P) := by
    rw [hpoint 0, saddleBranchOfFinTwo_zero]
    exact hmark .negative
  have h1 : A.point 1 ∈ Set.range (halfArc P) := by
    rw [hpoint 1, saddleBranchOfFinTwo_one]
    exact hmark .positive
  have hs0 : halfArc P 0 ≠ A.point 0 := by
    rw [halfArc_zero, hpoint 0, saddleBranchOfFinTwo_zero]
    exact hstartne .negative
  have hs1 : halfArc P 0 ≠ A.point 1 := by
    rw [halfArc_zero, hpoint 1, saddleBranchOfFinTwo_one]
    exact hstartne .positive
  have hcut := T.saddleNegativeBranch_localSegment_range_eq_cut hindex b ρ s
    hρ hs hρrad hreg V
  have hstart' : halfArc P 0 ∈
      Set.range (T.saddleNegativeSpatialSegment b ρ s hρ hs hρrad) := by
    rw [halfArc_zero]; exact hstart
  refine A.orbit_diff_subset_range_of_marks_mem (halfArc P) hgamma hinj h0 h1
    hs0 hs1 hcut hstart' ?_
  intro x hx
  rw [horbitEq] at hx
  rwa [horbitBase]

/-- **The covering inclusion on a positive-slice branch component.** -/
theorem saddlePositiveBranchOrbit_diff_segment_subset_halfArc
    (T : M.EmbeddedShrink) (hindex : M.index = .saddle) (b : SaddleBranch)
    {ρ s : ℝ} (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2) (hρrad : ρ < T.radius)
    (hreg : sliceRegular C.G (tcoord center + s ^ 2))
    (V : TamedField (T.saddlePositiveSlice s hreg))
    (P : SimpleClosedOrbitParam (T.saddlePositiveSlice s hreg) V)
    (hP : V.orbitPoint (T.saddlePositiveBranchOrbitIndex hindex b ρ s hρ hs
        hρrad hreg V) ∈ V.orbit P.p)
    (hstart : P.curve 0 ∈
      Set.range (T.saddlePositiveSpatialSegment b ρ s hρ hs hρrad))
    (hstartne : ∀ e : SaddleBranch,
      P.curve 0 ≠ spacePart (M.saddlePositiveBoundaryEnd b e ρ s))
    (hmark : ∀ e : SaddleBranch,
      spacePart (M.saddlePositiveBoundaryEnd b e ρ s) ∈
        Set.range (halfArc P)) :
    ((T.saddlePositiveBranchOrbitIndex hindex b ρ s hρ hs hρrad hreg V :
        V.OrbitIndex) : Set (EuclideanSpace ℝ (Fin (n + 1)))) \
        Set.range (T.saddlePositiveSpatialSegment b ρ s hρ hs hρrad) ⊆
      Set.range (halfArc P) := by
  classical
  set O := T.saddlePositiveBranchOrbitIndex hindex b ρ s hρ hs hρrad hreg V
    with hO
  set A := T.saddlePositiveBranchCyclicMarking hindex b ρ s hρ hs hρrad hreg V
    with hA
  have horbitEq : (O : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      V.orbit P.p := by
    rw [V.orbitPoint_orbit O, V.orbit_eq_of_mem hP]
  have hbase : (T.saddlePositiveBranchOrbitParam hindex b ρ s hρ hs hρrad
      hreg V).p = V.orbitPoint O := rfl
  have horbitBase : V.orbit
      (T.saddlePositiveBranchOrbitParam hindex b ρ s hρ hs hρrad hreg V).p =
      V.orbit P.p := by
    rw [hbase, ← V.orbitPoint_orbit O, horbitEq]
  have hgamma : ∀ u : I, halfArc P u ∈ V.orbit
      (T.saddlePositiveBranchOrbitParam hindex b ρ s hρ hs hρrad hreg V).p := by
    intro u
    rw [horbitBase]
    exact P.curve_mem_orbit _
  have hinj : Function.Injective (halfArc P) := injective_halfArc P
  have hpoint : ∀ i : Fin 2, A.point i =
      spacePart (M.saddlePositiveBoundaryEnd b (saddleBranchOfFinTwo i) ρ s) :=
    fun _ => rfl
  have h0 : A.point 0 ∈ Set.range (halfArc P) := by
    rw [hpoint 0, saddleBranchOfFinTwo_zero]
    exact hmark .negative
  have h1 : A.point 1 ∈ Set.range (halfArc P) := by
    rw [hpoint 1, saddleBranchOfFinTwo_one]
    exact hmark .positive
  have hs0 : halfArc P 0 ≠ A.point 0 := by
    rw [halfArc_zero, hpoint 0, saddleBranchOfFinTwo_zero]
    exact hstartne .negative
  have hs1 : halfArc P 0 ≠ A.point 1 := by
    rw [halfArc_zero, hpoint 1, saddleBranchOfFinTwo_one]
    exact hstartne .positive
  have hcut := T.saddlePositiveBranch_localSegment_range_eq_cut hindex b ρ s
    hρ hs hρrad hreg V
  have hstart' : halfArc P 0 ∈
      Set.range (T.saddlePositiveSpatialSegment b ρ s hρ hs hρrad) := by
    rw [halfArc_zero]; exact hstart
  refine A.orbit_diff_subset_range_of_marks_mem (halfArc P) hgamma hinj h0 h1
    hs0 hs1 hcut hstart' ?_
  intro x hx
  rw [horbitEq] at hx
  rwa [horbitBase]

/-! ## The covering residual of a pinned band -/

section Band

variable {K : Set (EuclideanSpace ℝ (Fin (n + 2)))}

/-- **The covering residual of a pinned merge-side band, from the four
endpoint memberships.**

The band's two before components are read at the *larger* radius `ρ'`; the
band itself, and hence the orbit indices, are read at `ρ`.  The orbit indices
do not depend on the radius (`saddleNegativeBranchOrbitIndex_radius_le`), so
the two readings agree. -/
theorem saddleBandBeforeArcsCovering_of_endpoints_merge
    (T : M.EmbeddedShrink) (hindex : M.index = .saddle)
    {ρ ρ' s : ℝ} (hs0 : s ≠ 0)
    (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2) (hρrad : ρ < T.radius)
    (hρ' : 0 < ρ') (hs' : s ^ 2 < ρ' ^ 2) (hρ'rad : ρ' < T.radius)
    (hle : ρ ≤ ρ')
    {hregneg : sliceRegular C.G (tcoord center - s ^ 2)}
    {hregpos : sliceRegular C.G (tcoord center + s ^ 2)}
    {Vneg : TamedField (T.saddleNegativeSlice s hregneg)}
    {Vpos : TamedField (T.saddlePositiveSlice s hregpos)}
    {e₁ e₂ : SaddleBranch} {Ohat : Vpos.OrbitIndex}
    {R : CompactTimeTamedField C.toLevelCobordismData K}
    (F : SaddleFlowBandMarking R hregneg hregpos Vneg Vpos
      (T.saddleNegativeBranchOrbitIndex hindex e₁ ρ s hρ hs hρrad hregneg Vneg)
      (T.saddleNegativeBranchOrbitIndex hindex e₂ ρ s hρ hs hρrad hregneg Vneg)
      Ohat)
    (hpin : SaddleBandBeforeCutsPinned F)
    (hstart₁ : F.before₁Param.curve 0 ∈
      Set.range (T.saddleNegativeSpatialSegment e₁ ρ' s hρ' hs' hρ'rad))
    (hstartne₁ : ∀ e : SaddleBranch, F.before₁Param.curve 0 ≠
      spacePart (M.saddleNegativeBoundaryEnd e₁ e ρ' s))
    (hmark₁ : ∀ e : SaddleBranch,
      spacePart (M.saddleNegativeBoundaryEnd e₁ e ρ' s) ∈
        Set.range (halfArc F.before₁Param))
    (hstart₂ : F.before₂Param.curve 0 ∈
      Set.range (T.saddleNegativeSpatialSegment e₂ ρ' s hρ' hs' hρ'rad))
    (hstartne₂ : ∀ e : SaddleBranch, F.before₂Param.curve 0 ≠
      spacePart (M.saddleNegativeBoundaryEnd e₂ e ρ' s))
    (hmark₂ : ∀ e : SaddleBranch,
      spacePart (M.saddleNegativeBoundaryEnd e₂ e ρ' s) ∈
        Set.range (halfArc F.before₂Param)) :
    SaddleBandBeforeArcsCovering F
      (Set.range (T.saddleNegativeSpatialSegment e₁ ρ' s hρ' hs' hρ'rad))
      (Set.range (T.saddleNegativeSpatialSegment e₂ ρ' s hρ' hs' hρ'rad)) := by
  obtain ⟨-, hcut₁, -, hcut₂⟩ := hpin
  have hidx₁ := T.saddleNegativeBranchOrbitIndex_radius_le hindex e₁ hs0
    hρ hs hρrad hρ' hs' hρ'rad hle hregneg Vneg
  have hidx₂ := T.saddleNegativeBranchOrbitIndex_radius_le hindex e₂ hs0
    hρ hs hρrad hρ' hs' hρ'rad hle hregneg Vneg
  have hset₁ : ((T.saddleNegativeBranchOrbitIndex hindex e₁ ρ s hρ hs hρrad
        hregneg Vneg : Vneg.OrbitIndex) :
        Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      ((T.saddleNegativeBranchOrbitIndex hindex e₁ ρ' s hρ' hs' hρ'rad
        hregneg Vneg : Vneg.OrbitIndex) :
        Set (EuclideanSpace ℝ (Fin (n + 1)))) := congrArg Subtype.val hidx₁
  have hset₂ : ((T.saddleNegativeBranchOrbitIndex hindex e₂ ρ s hρ hs hρrad
        hregneg Vneg : Vneg.OrbitIndex) :
        Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      ((T.saddleNegativeBranchOrbitIndex hindex e₂ ρ' s hρ' hs' hρ'rad
        hregneg Vneg : Vneg.OrbitIndex) :
        Set (EuclideanSpace ℝ (Fin (n + 1)))) := congrArg Subtype.val hidx₂
  have hpt₁ : Vneg.orbitPoint (T.saddleNegativeBranchOrbitIndex hindex e₁ ρ' s
      hρ' hs' hρ'rad hregneg Vneg) =
      Vneg.orbitPoint (T.saddleNegativeBranchOrbitIndex hindex e₁ ρ s
      hρ hs hρrad hregneg Vneg) := congrArg Vneg.orbitPoint hidx₁.symm
  have horb₁ : Vneg.orbitPoint (T.saddleNegativeBranchOrbitIndex hindex e₁ ρ' s
      hρ' hs' hρ'rad hregneg Vneg) ∈ Vneg.orbit F.before₁Param.p := by
    rw [hpt₁]
    exact F.before₁Param_orbit
  have hpt₂ : Vneg.orbitPoint (T.saddleNegativeBranchOrbitIndex hindex e₂ ρ' s
      hρ' hs' hρ'rad hregneg Vneg) =
      Vneg.orbitPoint (T.saddleNegativeBranchOrbitIndex hindex e₂ ρ s
      hρ hs hρrad hregneg Vneg) := congrArg Vneg.orbitPoint hidx₂.symm
  have horb₂ : Vneg.orbitPoint (T.saddleNegativeBranchOrbitIndex hindex e₂ ρ' s
      hρ' hs' hρ'rad hregneg Vneg) ∈ Vneg.orbit F.before₂Param.p := by
    rw [hpt₂]
    exact F.before₂Param_orbit
  constructor
  · rw [hcut₁, hset₁]
    exact T.saddleNegativeBranchOrbit_diff_segment_subset_halfArc hindex e₁
      hρ' hs' hρ'rad hregneg Vneg F.before₁Param horb₁ hstart₁ hstartne₁ hmark₁
  · rw [hcut₂, hset₂]
    exact T.saddleNegativeBranchOrbit_diff_segment_subset_halfArc hindex e₂
      hρ' hs' hρ'rad hregneg Vneg F.before₂Param horb₂ hstart₂ hstartne₂ hmark₂

/-- **The covering residual of a pinned split-side band.** -/
theorem saddleBandBeforeArcsCovering_of_endpoints_split
    (T : M.EmbeddedShrink) (hindex : M.index = .saddle)
    {ρ ρ' s : ℝ} (hs0 : s ≠ 0)
    (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2) (hρrad : ρ < T.radius)
    (hρ' : 0 < ρ') (hs' : s ^ 2 < ρ' ^ 2) (hρ'rad : ρ' < T.radius)
    (hle : ρ ≤ ρ')
    {hregneg : sliceRegular C.G (tcoord center - s ^ 2)}
    {hregpos : sliceRegular C.G (tcoord center + s ^ 2)}
    {Vneg : TamedField (T.saddleNegativeSlice s hregneg)}
    {Vpos : TamedField (T.saddlePositiveSlice s hregpos)}
    {e₁ e₂ : SaddleBranch} {Ohat : Vneg.OrbitIndex}
    {R : CompactTimeTamedField C.toLevelCobordismData K}
    (F : SaddleFlowBandMarking R hregpos hregneg Vpos Vneg
      (T.saddlePositiveBranchOrbitIndex hindex e₁ ρ s hρ hs hρrad hregpos Vpos)
      (T.saddlePositiveBranchOrbitIndex hindex e₂ ρ s hρ hs hρrad hregpos Vpos)
      Ohat)
    (hpin : SaddleBandBeforeCutsPinned F)
    (hstart₁ : F.before₁Param.curve 0 ∈
      Set.range (T.saddlePositiveSpatialSegment e₁ ρ' s hρ' hs' hρ'rad))
    (hstartne₁ : ∀ e : SaddleBranch, F.before₁Param.curve 0 ≠
      spacePart (M.saddlePositiveBoundaryEnd e₁ e ρ' s))
    (hmark₁ : ∀ e : SaddleBranch,
      spacePart (M.saddlePositiveBoundaryEnd e₁ e ρ' s) ∈
        Set.range (halfArc F.before₁Param))
    (hstart₂ : F.before₂Param.curve 0 ∈
      Set.range (T.saddlePositiveSpatialSegment e₂ ρ' s hρ' hs' hρ'rad))
    (hstartne₂ : ∀ e : SaddleBranch, F.before₂Param.curve 0 ≠
      spacePart (M.saddlePositiveBoundaryEnd e₂ e ρ' s))
    (hmark₂ : ∀ e : SaddleBranch,
      spacePart (M.saddlePositiveBoundaryEnd e₂ e ρ' s) ∈
        Set.range (halfArc F.before₂Param)) :
    SaddleBandBeforeArcsCovering F
      (Set.range (T.saddlePositiveSpatialSegment e₁ ρ' s hρ' hs' hρ'rad))
      (Set.range (T.saddlePositiveSpatialSegment e₂ ρ' s hρ' hs' hρ'rad)) := by
  obtain ⟨-, hcut₁, -, hcut₂⟩ := hpin
  have hidx₁ := T.saddlePositiveBranchOrbitIndex_radius_le hindex e₁ hs0
    hρ hs hρrad hρ' hs' hρ'rad hle hregpos Vpos
  have hidx₂ := T.saddlePositiveBranchOrbitIndex_radius_le hindex e₂ hs0
    hρ hs hρrad hρ' hs' hρ'rad hle hregpos Vpos
  have hset₁ : ((T.saddlePositiveBranchOrbitIndex hindex e₁ ρ s hρ hs hρrad
        hregpos Vpos : Vpos.OrbitIndex) :
        Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      ((T.saddlePositiveBranchOrbitIndex hindex e₁ ρ' s hρ' hs' hρ'rad
        hregpos Vpos : Vpos.OrbitIndex) :
        Set (EuclideanSpace ℝ (Fin (n + 1)))) := congrArg Subtype.val hidx₁
  have hset₂ : ((T.saddlePositiveBranchOrbitIndex hindex e₂ ρ s hρ hs hρrad
        hregpos Vpos : Vpos.OrbitIndex) :
        Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      ((T.saddlePositiveBranchOrbitIndex hindex e₂ ρ' s hρ' hs' hρ'rad
        hregpos Vpos : Vpos.OrbitIndex) :
        Set (EuclideanSpace ℝ (Fin (n + 1)))) := congrArg Subtype.val hidx₂
  have hpt₁ : Vpos.orbitPoint (T.saddlePositiveBranchOrbitIndex hindex e₁ ρ' s
      hρ' hs' hρ'rad hregpos Vpos) =
      Vpos.orbitPoint (T.saddlePositiveBranchOrbitIndex hindex e₁ ρ s
      hρ hs hρrad hregpos Vpos) := congrArg Vpos.orbitPoint hidx₁.symm
  have horb₁ : Vpos.orbitPoint (T.saddlePositiveBranchOrbitIndex hindex e₁ ρ' s
      hρ' hs' hρ'rad hregpos Vpos) ∈ Vpos.orbit F.before₁Param.p := by
    rw [hpt₁]
    exact F.before₁Param_orbit
  have hpt₂ : Vpos.orbitPoint (T.saddlePositiveBranchOrbitIndex hindex e₂ ρ' s
      hρ' hs' hρ'rad hregpos Vpos) =
      Vpos.orbitPoint (T.saddlePositiveBranchOrbitIndex hindex e₂ ρ s
      hρ hs hρrad hregpos Vpos) := congrArg Vpos.orbitPoint hidx₂.symm
  have horb₂ : Vpos.orbitPoint (T.saddlePositiveBranchOrbitIndex hindex e₂ ρ' s
      hρ' hs' hρ'rad hregpos Vpos) ∈ Vpos.orbit F.before₂Param.p := by
    rw [hpt₂]
    exact F.before₂Param_orbit
  constructor
  · rw [hcut₁, hset₁]
    exact T.saddlePositiveBranchOrbit_diff_segment_subset_halfArc hindex e₁
      hρ' hs' hρ'rad hregpos Vpos F.before₁Param horb₁ hstart₁ hstartne₁ hmark₁
  · rw [hcut₂, hset₂]
    exact T.saddlePositiveBranchOrbit_diff_segment_subset_halfArc hindex e₂
      hρ' hs' hρ'rad hregpos Vpos F.before₂Param horb₂ hstart₂ hstartne₂ hmark₂

end Band

end StandardMorseEventAt.EmbeddedShrink

end Submission
