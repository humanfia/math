import Submission.Obl.Surgery__cutTorusClutchingPeriod.GraphChart
import Submission.Obl.Configuration__existsClutchingPropagator.LocalAngular

/- Adapted from this LOT tree, o020, x0089 at f23bbde, PolarCoordinates.lean. -/

/-!
# A smooth change of fiber coordinates on first-endpoint polar pairs

At positive separation the new polar coordinates are those of the two
transformed endpoints. The mean derivative on the segment extends the
formula through radius zero, with the spatial derivative acting on the
collision direction.
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.PolarCoordinates

open Submission.Lib Submission.Lib.TetrahedronIntegral
open Submission.Obl.Configuration__existsClutchingPropagator
open DiskCoordinates Set Function NormedSpace
open scoped ContDiff Manifold Topology

noncomputable section

private def fixedMap (a : DiskDiffeomorphism) {r : ℝ} (hr : r < 1) (ha : FixedOutside a r) :
    FixedDisk.Space 4 :=
  ⟨⟨fun x ↦ a x - x, a.contMDiff.contDiff.sub contDiff_id, fun x hx ↦
    sub_eq_zero.mpr (ha x (hr.trans (lt_of_not_ge (by simpa [FixedDisk.ball] using hx))))⟩,
    a, fun x ↦ by change a x = x + (a x - x); abel⟩

private theorem eval_fixedMap (a : DiskDiffeomorphism) {r : ℝ} (hr : r < 1) (ha : FixedOutside a r) :
    FixedDisk.eval (fixedMap a hr ha) = a := by
  funext x
  change x + (a x - x) = a x
  abel

def chord (a : DiskCoordinates Base) (z : PolarChart) : E :=
  let ρ := z.2.2.1
  let u := z.2.2.2
  chordDerivative (a.map z.1) (z.2.1 + (ρ/2) • u) (ρ/2) u

theorem smooth_chord (a : DiskCoordinates Base) : ContDiff ℝ ∞ (chord a) := by
  apply contDiff_chordDerivative (f := fun z : PolarChart ↦ (a.map z.1 : E → E))
  · exact a.smooth.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  all_goals fun_prop

theorem chord_ne_zero (a : DiskCoordinates Base) {z : PolarChart}
    {r : ℝ} (hr : r < 1) (ha : FixedOutside (a.map z.1) r) (hu : z.2.2.2 ≠ 0) : chord a z ≠ 0 := by
  have hn := secant_ne_zero (fixedMap (a.map z.1) hr ha) (z.2.1 + (z.2.2.1/2) • z.2.2.2)
    (z.2.2.1/2) z.2.2.2 hu
  simpa only [chord,secant,eval_fixedMap] using hn

theorem smul_chord (a : DiskCoordinates Base) (z : PolarChart) {r : ℝ}
    (hr : r < 1) (ha : FixedOutside (a.map z.1) r) :
    z.2.2.1 • chord a z = a.map z.1 (z.2.1 + z.2.2.1 • z.2.2.2) - a.map z.1 z.2.1 := by
  have h := smul_secant (fixedMap (a.map z.1) hr ha) (z.2.1 + (z.2.2.1/2) • z.2.2.2)
    (z.2.2.1/2) z.2.2.2
  simpa only [chord,secant,eval_fixedMap,show 2*(z.2.2.1/2) = z.2.2.1 by ring,
    show z.2.1 + (z.2.2.1/2) • z.2.2.2 + (z.2.2.1/2) • z.2.2.2 =
      z.2.1 + z.2.2.1 • z.2.2.2 by module, add_sub_cancel_right] using h

theorem chord_at_zero (a : DiskCoordinates Base) (q : Base) (x u : E) :
    chord a (q,x,0,u) = fderiv ℝ (a.map q) x u := by simp [chord,chordDerivative]

def pairMap (h : Base → Base) (a : DiskCoordinates Base) (z : PairChart) : PairChart :=
  (h z.1, a.map z.1 z.2.1,a.map z.1 z.2.2)

theorem smooth_pairMap {h : Base → Base} (hh : ContDiff ℝ ∞ h) (a : DiskCoordinates Base) :
    ContDiff ℝ ∞ (pairMap h a) :=
  (hh.comp contDiff_fst).prodMk
    ((a.smooth.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).prodMk
      (a.smooth.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))))

def polarMap (h : Base → Base) (a : DiskCoordinates Base) (z : PolarChart) : PolarChart :=
  (h z.1, a.map z.1 z.2.1, z.2.2.1 * ‖chord a z‖, normalize (chord a z))

theorem smoothAt_polarMap {h : Base → Base} (hh : ContDiff ℝ ∞ h) (a : DiskCoordinates Base)
    {z : PolarChart} {r : ℝ} (hr : r < 1) (ha : FixedOutside (a.map z.1) r) (hu : z.2.2.2 ≠ 0) :
    ContDiffAt ℝ ∞ (polarMap h a) z := by
  have hn := chord_ne_zero a hr ha hu
  have hc := (smooth_chord a).contDiffAt (x := z)
  exact (hh.comp contDiff_fst).contDiffAt.prodMk
    ((a.smooth.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).contDiffAt.prodMk
      (((contDiffAt_fst.comp z (contDiffAt_snd.comp z contDiffAt_snd)).mul (hc.norm ℝ hn)).prodMk
        ((smooth_normalize hn).comp z hc)))

theorem polarMap_collision (h : Base → Base) (a : DiskCoordinates Base) (q : Base) (x u : E) :
    polarMap h a (q,x,0,u) = (h q, a.map q x, 0, normalize (fderiv ℝ (a.map q) x u)) := by
  simp [polarMap,chord_at_zero]

theorem polarMap_pair (h : Base → Base) (a : DiskCoordinates Base) (z : PairChart)
    {r : ℝ} (hr : r < 1) (ha : FixedOutside (a.map z.1) r) :
    polarMap h a (pairPolar z) = pairPolar (pairMap h a z) := by
  let d := z.2.2 - z.2.1
  let v := chord a (pairPolar z)
  have he : ‖d‖ • v = a.map z.1 z.2.2 - a.map z.1 z.2.1 := by
    have hh := smul_chord a (pairPolar z) hr ha
    simpa [pairPolar,norm_smul_normalize,d,v] using hh
  have hn : ‖d‖ * ‖v‖ = ‖a.map z.1 z.2.2 - a.map z.1 z.2.1‖ := by
    rw [← he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  have hu : normalize v = normalize (a.map z.1 z.2.2 - a.map z.1 z.2.1) := by
    by_cases hd : d = 0
    · have hp : z.2.2 = z.2.1 := sub_eq_zero.mp hd
      simp [v, pairPolar, hp, chord_at_zero]
    · rw [← he,normalize_smul_of_pos (norm_pos_iff.mpr hd)]
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext hn hu))

theorem interior_pull {h : Base → Base} (hh : ContDiff ℝ ∞ h) (a : DiskCoordinates Base)
    {r : ℝ} (hr : r < 1) (ha : ∀ q ∈ square, FixedOutside (a.map q) r)
    (θ : ThreeForm PolarChart) {z : PairChart} (hq : z.1 ∈ square) (hz : z.2.1 ≠ z.2.2) :
    interior (pull (polarMap h a) θ) z = pull (pairMap h a) (interior θ) z := by
  let S : Set PairChart := square ×ˢ univ
  have hS : UniqueDiffWithinAt ℝ S z :=
    (((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)).prod uniqueDiffOn_univ) z ⟨hq,trivial⟩
  have hEq : EqOn (polarMap h a ∘ pairPolar) (pairPolar ∘ pairMap h a) S :=
    fun w hw ↦ polarMap_pair h a w hr (ha w.1 hw.1)
  have h1 := (smoothAt_pairPolar hz).differentiableAt (by simp)
  have h2 := (smoothAt_polarMap hh a (z := pairPolar z) hr (ha _ hq)
    ((normalize_eq_zero_iff _).not.mpr (sub_ne_zero.mpr hz.symm))).differentiableAt (by simp)
  have h3 := (smooth_pairMap hh a).differentiable (by simp) z
  have h4 := (smoothAt_pairPolar (z := pairMap h a z) ((a.map z.1).injective.ne hz)).differentiableAt (by simp)
  have hval := hEq (show z ∈ S from ⟨hq,trivial⟩)
  have hd := fderivWithin_congr (𝕜 := ℝ) hEq hval
  rw [(h2.comp z h1).fderivWithin hS, (h4.comp z h3).fderivWithin hS] at hd
  change pull pairPolar (pull (polarMap h a) θ) z = pull (pairMap h a) (pull pairPolar θ) z
  rw [pull_compose θ h1 h2,pull_compose θ h3 h4,pull,hd,hval]
  rfl

/-- A polar form on the round-disk chart has the same integral in frozen square coordinates. -/
theorem integral_pull (a : DiskCoordinates Base) {r : ℝ} (hr : r < 1)
    (ha : ∀ q ∈ square, FixedOutside (a.map q) r) (θ : ThreeForm PolarChart) :
    (∫ z in configurations, density (pull (polarMap RoundDisk.chart a) θ) z) =
      ∫ w in diskConfigurations, density θ w := by
  apply graph_integral_chart a hr ha
  intro z hq hz
  exact interior_pull RoundDisk.smooth_chart a hr ha θ ⟨Ioo_subset_Icc_self hq.1,Ioo_subset_Icc_self hq.2⟩ hz

end
end Submission.Obl.Surgery__cutTorusClutchingPeriod.PolarCoordinates
