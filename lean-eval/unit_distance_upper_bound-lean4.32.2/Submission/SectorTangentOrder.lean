import Submission.SectorRestrictedSweep
import Mathlib.Analysis.Calculus.Deriv.Slope

namespace Submission.SectorTangentOrder

open Filter Set
open scoped Topology
open Submission.CircleArcs Submission.SectorGeometry

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- If two real functions agree at a point and the derivative of the first
is smaller there, then the first function is strictly below the second one
immediately to the right. -/
lemma eventually_lt_right_of_hasDerivAt_lt
    {f g : ℝ → ℝ} {x f' g' : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x)
    (hvalue : f x = g x) (hderiv : f' < g') :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), f (x + t) < g (x + t) := by
  have hslope :
      Tendsto
        (fun t : ℝ =>
          t⁻¹ * ((g (x + t) - f (x + t)) - (g x - f x)))
        (𝓝[≠] (0 : ℝ)) (𝓝 (g' - f')) := by
    simpa [smul_eq_mul] using (hg.sub hf).tendsto_slope_zero
  have hpositive :
      ∀ᶠ t in 𝓝[>] (0 : ℝ),
        0 <
          t⁻¹ * ((g (x + t) - f (x + t)) -
            (g x - f x)) := by
    apply
      (hslope.mono_left (nhdsGT_le_nhdsNE (0 : ℝ))).eventually
    exact Ioi_mem_nhds (sub_pos.mpr hderiv)
  filter_upwards [self_mem_nhdsWithin, hpositive] with t ht hslopePos
  have htPos : 0 < t := ht
  have htInvPos : 0 < t⁻¹ := inv_pos.mpr htPos
  have hdiff :
      0 < g (x + t) - f (x + t) := by
    rw [hvalue, sub_self, sub_zero] at hslopePos
    rcases (mul_pos_iff.mp hslopePos) with h | h
    · exact h.2
    · exact False.elim ((not_lt_of_ge htInvPos.le) h.1)
  exact sub_pos.mp hdiff

/-- The corresponding one-sided statement on the left: the order reverses
because the displacement from the base point is negative. -/
lemma eventually_lt_left_of_hasDerivAt_lt
    {f g : ℝ → ℝ} {x f' g' : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x)
    (hvalue : f x = g x) (hderiv : f' < g') :
    ∀ᶠ t in 𝓝[<] (0 : ℝ), g (x + t) < f (x + t) := by
  have hslope :
      Tendsto
        (fun t : ℝ =>
          t⁻¹ * ((g (x + t) - f (x + t)) - (g x - f x)))
        (𝓝[≠] (0 : ℝ)) (𝓝 (g' - f')) := by
    simpa [smul_eq_mul] using (hg.sub hf).tendsto_slope_zero
  have hpositive :
      ∀ᶠ t in 𝓝[<] (0 : ℝ),
        0 <
          t⁻¹ * ((g (x + t) - f (x + t)) -
            (g x - f x)) := by
    apply
      (hslope.mono_left (nhdsLT_le_nhdsNE (0 : ℝ))).eventually
    exact Ioi_mem_nhds (sub_pos.mpr hderiv)
  filter_upwards [self_mem_nhdsWithin, hpositive] with t ht hslopePos
  have htNeg : t < 0 := ht
  have htInvNeg : t⁻¹ < (0 : ℝ) := inv_lt_zero.mpr htNeg
  have hdiff :
      g (x + t) - f (x + t) < 0 := by
    rw [hvalue, sub_self, sub_zero] at hslopePos
    rcases (mul_pos_iff.mp hslopePos) with h | h
    · exact False.elim ((not_lt_of_ge htInvNeg.le) h.1)
    · exact h.2
  exact sub_neg.mp hdiff

end Submission.SectorTangentOrder

namespace Submission.SectorGeometry.SectorIndex

open Filter Set
open scoped Topology
open Submission.CircleArcs Submission.SectorGeometry

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- At a point of its selected quarter-circle, the explicit circle graph
has derivative `-tan` of the centered polar angle. -/
lemma hasDerivAt_circleGraph_at_unitPoint
    (k : SectorIndex) {c x : Plane}
    (hx : dist x c = 1)
    (hθ : k.Contains (angleFrom c x)) :
    HasDerivAt (k.circleGraph c)
      (-Real.tan (angleFrom c x - k.middle))
      (k.sweepCoord x) := by
  let α := angleFrom c x - k.middle
  have hcosPos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo (k.sub_middle_mem_Ioo hθ)
  have hsqrt :
      Real.sqrt
          (1 - (k.sweepCoord x - k.sweepCoord c) ^ 2) =
        Real.cos α := by
    calc
      Real.sqrt
            (1 - (k.sweepCoord x - k.sweepCoord c) ^ 2) =
          k.crossCoord x - k.crossCoord c :=
        (k.crossCoord_sub_center_eq_sqrt hx hθ).symm
      _ = Real.cos α := by
        simpa [α] using k.crossCoord_sub_center_eq_cos hx
  have hradicand :
      1 - (k.sweepCoord x - k.sweepCoord c) ^ 2 ≠ 0 := by
    intro hzero
    rw [hzero] at hsqrt
    simp only [Real.sqrt_zero] at hsqrt
    linarith
  convert k.hasDerivAt_circleGraph c hradicand using 1
  rw [hsqrt, Real.tan_eq_sin_div_cos]
  have hsin :=
    k.sweepCoord_sub_center_eq_sin hx
  have hcosNe : Real.cos α ≠ 0 := ne_of_gt hcosPos
  rw [show
      k.sweepCoord x - k.sweepCoord c = Real.sin α by
        simpa [α] using hsin]
  dsimp [α] at hcosNe ⊢
  field_simp

/-- Evaluating the explicit circle graph at a selected point recovers its
transverse coordinate. -/
lemma circleGraph_sweepCoord_eq_crossCoord
    (k : SectorIndex) {c x : Plane}
    (hx : dist x c = 1)
    (hθ : k.Contains (angleFrom c x)) :
    k.circleGraph c (k.sweepCoord x) = k.crossCoord x := by
  rw [SectorIndex.circleGraph,
    ← k.crossCoord_sub_center_eq_sqrt hx hθ]
  ring

/-- Increasing the polar angle strictly decreases the slope of the selected
circle graph. -/
lemma circleGraph_deriv_lt_of_angle_lt
    (k : SectorIndex) {c d x : Plane}
    (hc : k.Contains (angleFrom c x))
    (hd : k.Contains (angleFrom d x))
    (hangle : angleFrom c x < angleFrom d x) :
    -Real.tan (angleFrom d x - k.middle) <
      -Real.tan (angleFrom c x - k.middle) := by
  have hcIoo := k.sub_middle_mem_Ioo hc
  have hdIoo := k.sub_middle_mem_Ioo hd
  have htan :
      Real.tan (angleFrom c x - k.middle) <
        Real.tan (angleFrom d x - k.middle) :=
    Real.tan_lt_tan_of_lt_of_lt_pi_div_two
      hcIoo.1 hdIoo.2 (sub_lt_sub_right hangle _)
  linarith

/-- Two selected unit-circle graphs through the same point are ordered
immediately to its right by their tangent angles. -/
lemma eventually_circleGraph_order_right
    (k : SectorIndex) {c d x : Plane}
    (hxc : dist x c = 1) (hxd : dist x d = 1)
    (hc : k.Contains (angleFrom c x))
    (hd : k.Contains (angleFrom d x))
    (hangle : angleFrom c x < angleFrom d x) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      k.circleGraph d (k.sweepCoord x + t) <
        k.circleGraph c (k.sweepCoord x + t) := by
  apply Submission.SectorTangentOrder.eventually_lt_right_of_hasDerivAt_lt
    (k.hasDerivAt_circleGraph_at_unitPoint hxd hd)
    (k.hasDerivAt_circleGraph_at_unitPoint hxc hc)
  · rw [k.circleGraph_sweepCoord_eq_crossCoord hxd hd,
      k.circleGraph_sweepCoord_eq_crossCoord hxc hc]
  · exact
      k.circleGraph_deriv_lt_of_angle_lt
        hc hd hangle

/-- On the left of the common point the same tangent-angle comparison gives
the reverse transverse order. -/
lemma eventually_circleGraph_order_left
    (k : SectorIndex) {c d x : Plane}
    (hxc : dist x c = 1) (hxd : dist x d = 1)
    (hc : k.Contains (angleFrom c x))
    (hd : k.Contains (angleFrom d x))
    (hangle : angleFrom c x < angleFrom d x) :
    ∀ᶠ t in 𝓝[<] (0 : ℝ),
      k.circleGraph c (k.sweepCoord x + t) <
        k.circleGraph d (k.sweepCoord x + t) := by
  apply Submission.SectorTangentOrder.eventually_lt_left_of_hasDerivAt_lt
    (k.hasDerivAt_circleGraph_at_unitPoint hxd hd)
    (k.hasDerivAt_circleGraph_at_unitPoint hxc hc)
  · rw [k.circleGraph_sweepCoord_eq_crossCoord hxd hd,
      k.circleGraph_sweepCoord_eq_crossCoord hxc hc]
  · exact
      k.circleGraph_deriv_lt_of_angle_lt
        hc hd hangle

/-- A concrete right-hand comparison point can be chosen before any given
upper sweep bound. -/
lemma exists_circleGraph_order_right
    (k : SectorIndex) {c d x : Plane}
    (hxc : dist x c = 1) (hxd : dist x d = 1)
    (hc : k.Contains (angleFrom c x))
    (hd : k.Contains (angleFrom d x))
    (hangle : angleFrom c x < angleFrom d x)
    {b : ℝ} (hb : k.sweepCoord x < b) :
    ∃ u ∈ Set.Ioo (k.sweepCoord x) b,
      k.circleGraph d u < k.circleGraph c u := by
  have hlocal :=
    k.eventually_circleGraph_order_right
      hxc hxd hc hd hangle
  obtain ⟨t, htOrder, htInterval⟩ :=
    (hlocal.and
      (Ioo_mem_nhdsGT (sub_pos.mpr hb))).exists
  refine
    ⟨k.sweepCoord x + t, ?_, htOrder⟩
  rcases htInterval with ⟨ht₀, htb⟩
  constructor <;> linarith

/-- A concrete left-hand comparison point can be chosen after any given
lower sweep bound. -/
lemma exists_circleGraph_order_left
    (k : SectorIndex) {c d x : Plane}
    (hxc : dist x c = 1) (hxd : dist x d = 1)
    (hc : k.Contains (angleFrom c x))
    (hd : k.Contains (angleFrom d x))
    (hangle : angleFrom c x < angleFrom d x)
    {a : ℝ} (ha : a < k.sweepCoord x) :
    ∃ u ∈ Set.Ioo a (k.sweepCoord x),
      k.circleGraph c u < k.circleGraph d u := by
  have hlocal :=
    k.eventually_circleGraph_order_left
      hxc hxd hc hd hangle
  obtain ⟨t, htOrder, htInterval⟩ :=
    (hlocal.and
      (Ioo_mem_nhdsLT (sub_neg.mpr ha))).exists
  refine
    ⟨k.sweepCoord x + t, ?_, htOrder⟩
  rcases htInterval with ⟨hat, ht₀⟩
  constructor <;> linarith

end Submission.SectorGeometry.SectorIndex

namespace Submission.SectorTangentOrder

open Filter Set
open scoped Topology
open Submission.CircleArcs Submission.SectorGeometry

/-- At a common left endpoint, tangent order fixes the transverse order of
two interior-disjoint arcs throughout their strict common sweep interval. -/
lemma crossCoord_second_lt_first_of_common_left
    (P : Finset Plane) (a b : Σ _c : Plane, Plane × Plane)
    (ha : a ∈ arcWitnesses P) (hb : b ∈ arcWitnesses P)
    (k : SectorIndex)
    (haLeft : k.Contains (angleFrom a.1 a.2.1))
    (haRight : k.Contains (angleFrom a.1 a.2.2))
    (hbLeft : k.Contains (angleFrom b.1 b.2.1))
    (hbRight : k.Contains (angleFrom b.1 b.2.2))
    (hcommon : a.2.1 = b.2.1)
    (hangle : angleFrom a.1 a.2.1 < angleFrom b.1 b.2.1)
    (hdisjoint : Disjoint (arcInterior a) (arcInterior b)) :
    ∀ u : Submission.SectorSweep.OpenSweepOverlap a b k,
      k.crossCoord
          (Submission.SectorSweep.secondGraphOnOpenOverlap
            P a b hb k hbLeft hbRight u) <
        k.crossCoord
          (Submission.SectorSweep.firstGraphOnOpenOverlap
            P a b ha k haLeft haRight u) := by
  have haSweep :
      k.sweepCoord a.2.1 < k.sweepCoord a.2.2 :=
    k.sweepCoord_lt_of_angleFrom_lt
      (Finset.mem_filter.1
        (arcWitness_left_mem_neighbors P ha)).2.2
      (Finset.mem_filter.1
        (arcWitness_right_mem_neighbors P ha)).2.2
      haLeft haRight (arcWitness_angle_lt P ha)
  have hbSweep :
      k.sweepCoord b.2.1 < k.sweepCoord b.2.2 :=
    k.sweepCoord_lt_of_angleFrom_lt
      (Finset.mem_filter.1
        (arcWitness_left_mem_neighbors P hb)).2.2
      (Finset.mem_filter.1
        (arcWitness_right_mem_neighbors P hb)).2.2
      hbLeft hbRight (arcWitness_angle_lt P hb)
  have hoverlap :
      max (k.sweepCoord a.2.1) (k.sweepCoord b.2.1) <
        min (k.sweepCoord a.2.2) (k.sweepCoord b.2.2) := by
    simpa [hcommon] using
      (lt_min haSweep (by simpa [hcommon] using hbSweep))
  have hbdist : dist a.2.1 b.1 = 1 := by
    rw [hcommon]
    exact
      (Finset.mem_filter.1
        (arcWitness_left_mem_neighbors P hb)).2.2
  have hbContains :
      k.Contains (angleFrom b.1 a.2.1) := by
    simpa [hcommon] using hbLeft
  obtain ⟨u, hu, huOrder⟩ :=
    k.exists_circleGraph_order_right
      (Finset.mem_filter.1
        (arcWitness_left_mem_neighbors P ha)).2.2
      hbdist haLeft hbContains
      (by simpa [hcommon] using hangle)
      (b := min (k.sweepCoord a.2.2)
        (k.sweepCoord b.2.2))
      (by simpa [hcommon] using hoverlap)
  let uOverlap :
      Submission.SectorSweep.OpenSweepOverlap a b k :=
    ⟨u, by simpa [hcommon] using hu⟩
  rcases
      Submission.SectorSweep.crossCoord_order_on_openOverlap
        P a b ha hb k haLeft haRight hbLeft hbRight
        hoverlap hdisjoint with hab | hba
  · have hbad := hab uOverlap
    simp [Submission.SectorSweep.firstGraphOnOpenOverlap,
      Submission.SectorSweep.secondGraphOnOpenOverlap,
      Submission.SectorSweep.crossCoord_sweepGraph_eq_circleGraph] at hbad
    exact False.elim ((not_lt_of_ge hbad.le) huOrder)
  · exact hba

/-- At a common right endpoint, tangent order fixes the opposite transverse
order throughout the strict common sweep interval. -/
lemma crossCoord_first_lt_second_of_common_right
    (P : Finset Plane) (a b : Σ _c : Plane, Plane × Plane)
    (ha : a ∈ arcWitnesses P) (hb : b ∈ arcWitnesses P)
    (k : SectorIndex)
    (haLeft : k.Contains (angleFrom a.1 a.2.1))
    (haRight : k.Contains (angleFrom a.1 a.2.2))
    (hbLeft : k.Contains (angleFrom b.1 b.2.1))
    (hbRight : k.Contains (angleFrom b.1 b.2.2))
    (hcommon : a.2.2 = b.2.2)
    (hangle : angleFrom a.1 a.2.2 < angleFrom b.1 b.2.2)
    (hdisjoint : Disjoint (arcInterior a) (arcInterior b)) :
    ∀ u : Submission.SectorSweep.OpenSweepOverlap a b k,
      k.crossCoord
          (Submission.SectorSweep.firstGraphOnOpenOverlap
            P a b ha k haLeft haRight u) <
        k.crossCoord
          (Submission.SectorSweep.secondGraphOnOpenOverlap
            P a b hb k hbLeft hbRight u) := by
  have haSweep :
      k.sweepCoord a.2.1 < k.sweepCoord a.2.2 :=
    k.sweepCoord_lt_of_angleFrom_lt
      (Finset.mem_filter.1
        (arcWitness_left_mem_neighbors P ha)).2.2
      (Finset.mem_filter.1
        (arcWitness_right_mem_neighbors P ha)).2.2
      haLeft haRight (arcWitness_angle_lt P ha)
  have hbSweep :
      k.sweepCoord b.2.1 < k.sweepCoord b.2.2 :=
    k.sweepCoord_lt_of_angleFrom_lt
      (Finset.mem_filter.1
        (arcWitness_left_mem_neighbors P hb)).2.2
      (Finset.mem_filter.1
        (arcWitness_right_mem_neighbors P hb)).2.2
      hbLeft hbRight (arcWitness_angle_lt P hb)
  have hoverlap :
      max (k.sweepCoord a.2.1) (k.sweepCoord b.2.1) <
        min (k.sweepCoord a.2.2) (k.sweepCoord b.2.2) := by
    simpa [hcommon] using
      (max_lt (by simpa [hcommon] using haSweep) hbSweep)
  have hbdist : dist a.2.2 b.1 = 1 := by
    rw [hcommon]
    exact
      (Finset.mem_filter.1
        (arcWitness_right_mem_neighbors P hb)).2.2
  have hbContains :
      k.Contains (angleFrom b.1 a.2.2) := by
    simpa [hcommon] using hbRight
  obtain ⟨u, hu, huOrder⟩ :=
    k.exists_circleGraph_order_left
      (Finset.mem_filter.1
        (arcWitness_right_mem_neighbors P ha)).2.2
      hbdist haRight hbContains
      (by simpa [hcommon] using hangle)
      (a := max (k.sweepCoord a.2.1)
        (k.sweepCoord b.2.1))
      (by simpa [hcommon] using hoverlap)
  let uOverlap :
      Submission.SectorSweep.OpenSweepOverlap a b k :=
    ⟨u, by simpa [hcommon] using hu⟩
  rcases
      Submission.SectorSweep.crossCoord_order_on_openOverlap
        P a b ha hb k haLeft haRight hbLeft hbRight
        hoverlap hdisjoint with hab | hba
  · exact hab
  · have hbad := hba uOverlap
    simp [Submission.SectorSweep.firstGraphOnOpenOverlap,
      Submission.SectorSweep.secondGraphOnOpenOverlap,
      Submission.SectorSweep.crossCoord_sweepGraph_eq_circleGraph] at hbad
    exact False.elim ((not_lt_of_ge hbad.le) huOrder)

section Restricted

variable {P : Finset Plane} (S : Finset ↥P)
  (F : Finset (Sym2 ↥P))
  (hsupport : ∀ e ∈ F, e.toFinset ⊆ S)
  (hsimple : F ⊆ simpleArcEdgesInP P)
  (k : SectorIndex) (hsector : F ⊆
    Submission.SectorCombinatorics.sectorEdgesInP P k)
  (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
    Disjoint (chosenArcInterior P e) (chosenArcInterior P f))

include hsector hembedded

/-- For two outgoing restricted germs at one vertex, increasing tangent
key means decreasing transverse graph height on their common overlap. -/
lemma edgeWitness_second_lt_first_of_common_left
    {e f : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport)}
    (v : ↥S)
    (he : Submission.SectorRotation.IsLeft
      S F hsupport hsimple e v)
    (hf : Submission.SectorRotation.IsLeft
      S F hsupport hsimple f v)
    (hef : e ≠ f)
    (hkey :
      Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple e v <
        Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple f v) :
    let a :=
      (Submission.SectorRotation.edgeWitness
        S F hsupport hsimple e).1
    let b :=
      (Submission.SectorRotation.edgeWitness
        S F hsupport hsimple f).1
    ∀ u : Submission.SectorSweep.OpenSweepOverlap a b k,
      k.crossCoord
          (Submission.SectorSweep.secondGraphOnOpenOverlap
            P a b
            (Submission.SectorRotation.edgeWitness
              S F hsupport hsimple f).2
            k
            (Submission.SectorRotation.edgeWitness_sector
              S F hsupport hsimple k hsector f).1
            (Submission.SectorRotation.edgeWitness_sector
              S F hsupport hsimple k hsector f).2 u) <
        k.crossCoord
          (Submission.SectorSweep.firstGraphOnOpenOverlap
            P a b
            (Submission.SectorRotation.edgeWitness
              S F hsupport hsimple e).2
            k
            (Submission.SectorRotation.edgeWitness_sector
              S F hsupport hsimple k hsector e).1
            (Submission.SectorRotation.edgeWitness_sector
              S F hsupport hsimple k hsector e).2 u) := by
  dsimp only
  exact
    crossCoord_second_lt_first_of_common_left
      P
      (Submission.SectorRotation.edgeWitness
        S F hsupport hsimple e).1
      (Submission.SectorRotation.edgeWitness
        S F hsupport hsimple f).1
      (Submission.SectorRotation.edgeWitness
        S F hsupport hsimple e).2
      (Submission.SectorRotation.edgeWitness
        S F hsupport hsimple f).2
      k
      (Submission.SectorRotation.edgeWitness_sector
        S F hsupport hsimple k hsector e).1
      (Submission.SectorRotation.edgeWitness_sector
        S F hsupport hsimple k hsector e).2
      (Submission.SectorRotation.edgeWitness_sector
        S F hsupport hsimple k hsector f).1
      (Submission.SectorRotation.edgeWitness_sector
        S F hsupport hsimple k hsector f).2
      (he.symm.trans hf)
      (Submission.SectorRotation.angleFrom_left_lt_of_edgeGermKey_lt
        S F hsupport hsimple e f v he hf hkey)
      (Submission.SectorRestrictedSweep.edgeWitness_interiors_disjoint
        S F hsupport hsimple hembedded hef)

/-- For two incoming restricted germs at one vertex, increasing tangent
key gives the corresponding transverse graph order to the left. -/
lemma edgeWitness_first_lt_second_of_common_right
    {e f : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport)}
    (v : ↥S) (hve : v ∈ e.1.toFinset)
    (hvf : v ∈ f.1.toFinset)
    (he : ¬Submission.SectorRotation.IsLeft
      S F hsupport hsimple e v)
    (hf : ¬Submission.SectorRotation.IsLeft
      S F hsupport hsimple f v)
    (hef : e ≠ f)
    (hkey :
      Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple e v <
        Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple f v) :
    let a :=
      (Submission.SectorRotation.edgeWitness
        S F hsupport hsimple e).1
    let b :=
      (Submission.SectorRotation.edgeWitness
        S F hsupport hsimple f).1
    ∀ u : Submission.SectorSweep.OpenSweepOverlap a b k,
      k.crossCoord
          (Submission.SectorSweep.firstGraphOnOpenOverlap
            P a b
            (Submission.SectorRotation.edgeWitness
              S F hsupport hsimple e).2
            k
            (Submission.SectorRotation.edgeWitness_sector
              S F hsupport hsimple k hsector e).1
            (Submission.SectorRotation.edgeWitness_sector
              S F hsupport hsimple k hsector e).2 u) <
        k.crossCoord
          (Submission.SectorSweep.secondGraphOnOpenOverlap
            P a b
            (Submission.SectorRotation.edgeWitness
              S F hsupport hsimple f).2
            k
            (Submission.SectorRotation.edgeWitness_sector
              S F hsupport hsimple k hsector f).1
            (Submission.SectorRotation.edgeWitness_sector
              S F hsupport hsimple k hsector f).2 u) := by
  dsimp only
  exact
    crossCoord_first_lt_second_of_common_right
      P
      (Submission.SectorRotation.edgeWitness
        S F hsupport hsimple e).1
      (Submission.SectorRotation.edgeWitness
        S F hsupport hsimple f).1
      (Submission.SectorRotation.edgeWitness
        S F hsupport hsimple e).2
      (Submission.SectorRotation.edgeWitness
        S F hsupport hsimple f).2
      k
      (Submission.SectorRotation.edgeWitness_sector
        S F hsupport hsimple k hsector e).1
      (Submission.SectorRotation.edgeWitness_sector
        S F hsupport hsimple k hsector e).2
      (Submission.SectorRotation.edgeWitness_sector
        S F hsupport hsimple k hsector f).1
      (Submission.SectorRotation.edgeWitness_sector
        S F hsupport hsimple k hsector f).2
      ((Submission.SectorRotation.edgeWitness_right_of_not_left
          S F hsupport hsimple e v hve he).symm.trans
        (Submission.SectorRotation.edgeWitness_right_of_not_left
          S F hsupport hsimple f v hvf hf))
      (Submission.SectorRotation.angleFrom_right_lt_of_edgeGermKey_lt
        S F hsupport hsimple e f v he hf hkey)
      (Submission.SectorRestrictedSweep.edgeWitness_interiors_disjoint
        S F hsupport hsimple hembedded hef)

/-- Real-coordinate form of the outgoing common-endpoint order theorem. -/
lemma circleGraph_second_lt_first_of_common_left
    {e f : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport)}
    (v : ↥S)
    (he : Submission.SectorRotation.IsLeft
      S F hsupport hsimple e v)
    (hf : Submission.SectorRotation.IsLeft
      S F hsupport hsimple f v)
    (hef : e ≠ f)
    (hkey :
      Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple e v <
        Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple f v)
    (u : ℝ)
    (hu :
      let a :=
        (Submission.SectorRotation.edgeWitness
          S F hsupport hsimple e).1
      let b :=
        (Submission.SectorRotation.edgeWitness
          S F hsupport hsimple f).1
      u ∈ Submission.SectorSweep.OpenSweepOverlap a b k) :
    k.circleGraph
          (Submission.SectorRotation.edgeWitness
            S F hsupport hsimple f).1.1 u <
      k.circleGraph
          (Submission.SectorRotation.edgeWitness
            S F hsupport hsimple e).1.1 u := by
  dsimp only at hu
  let a :=
    (Submission.SectorRotation.edgeWitness
      S F hsupport hsimple e).1
  let b :=
    (Submission.SectorRotation.edgeWitness
      S F hsupport hsimple f).1
  let uOverlap :
      Submission.SectorSweep.OpenSweepOverlap a b k :=
    ⟨u, by simpa [a, b] using hu⟩
  have horder :=
    edgeWitness_second_lt_first_of_common_left
      S F hsupport hsimple k hsector hembedded
        v he hf hef hkey uOverlap
  simpa [a, b, uOverlap,
    Submission.SectorSweep.firstGraphOnOpenOverlap,
    Submission.SectorSweep.secondGraphOnOpenOverlap,
    Submission.SectorSweep.crossCoord_sweepGraph_eq_circleGraph] using horder

/-- Real-coordinate form of the incoming common-endpoint order theorem. -/
lemma circleGraph_first_lt_second_of_common_right
    {e f : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport)}
    (v : ↥S) (hve : v ∈ e.1.toFinset)
    (hvf : v ∈ f.1.toFinset)
    (he : ¬Submission.SectorRotation.IsLeft
      S F hsupport hsimple e v)
    (hf : ¬Submission.SectorRotation.IsLeft
      S F hsupport hsimple f v)
    (hef : e ≠ f)
    (hkey :
      Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple e v <
        Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple f v)
    (u : ℝ)
    (hu :
      let a :=
        (Submission.SectorRotation.edgeWitness
          S F hsupport hsimple e).1
      let b :=
        (Submission.SectorRotation.edgeWitness
          S F hsupport hsimple f).1
      u ∈ Submission.SectorSweep.OpenSweepOverlap a b k) :
    k.circleGraph
          (Submission.SectorRotation.edgeWitness
            S F hsupport hsimple e).1.1 u <
      k.circleGraph
          (Submission.SectorRotation.edgeWitness
            S F hsupport hsimple f).1.1 u := by
  dsimp only at hu
  let a :=
    (Submission.SectorRotation.edgeWitness
      S F hsupport hsimple e).1
  let b :=
    (Submission.SectorRotation.edgeWitness
      S F hsupport hsimple f).1
  let uOverlap :
      Submission.SectorSweep.OpenSweepOverlap a b k :=
    ⟨u, by simpa [a, b] using hu⟩
  have horder :=
    edgeWitness_first_lt_second_of_common_right
      S F hsupport hsimple k hsector hembedded
        v hve hvf he hf hef hkey uOverlap
  simpa [a, b, uOverlap,
    Submission.SectorSweep.firstGraphOnOpenOverlap,
    Submission.SectorSweep.secondGraphOnOpenOverlap,
    Submission.SectorSweep.crossCoord_sweepGraph_eq_circleGraph] using horder

end Restricted

end Submission.SectorTangentOrder
