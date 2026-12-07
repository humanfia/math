import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.PowerDegree
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.PowerCorrection
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CylinderTransgression
import Submission.Lib.AngularPairBoundary

/- Adapted from this LOT tree, o003, x0008 at d9c9e16, AngularHomotopy.lean. -/

/-!
# Angular and pair cylinders for a powered direction map

Every prescribed tangential trace factors through time and a single
unoriented direction. This uses pullbacks of the full three-form, including
the components involving the time variable.
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.AngularHomotopy

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Set Filter Topology NormedSpace
open Submission.Lib Submission.Lib.TetrahedronIntegral
open Submission.Lib.TetrahedronDegree (DirectionMap poweredDirection)
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.PoweredPrimitive (alpha powered)
open scoped ContDiff

noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {p : SmoothLoop}
abbrev primitive := PowerDegree.primitive

def universal (d : ℕ) := CylinderTransgression.form (powered d) (RayForms.canonical (primitive d).form)
def pairCylinder (G : DirectionMap p) := CylinderTransgression.form (PowerCorrection.raw G)
  (RayExtension.lift p (primitive G.degree).form)

theorem smooth_powered (d : ℕ) {x : E} (hx : x ≠ 0) : ContDiffAt ℝ ∞ (powered d) x :=
  Prism.smooth_pull (PoweredPrimitive.smooth_power d hx)
    (AngularPullback.smoothAt_normalizedAngular (PoweredPrimitive.power_ne d hx))

theorem regular_universal (d : ℕ) {z : ℝ × E} (hx : z.2 ≠ 0) : FamilyInterpolation.Regular (universal d) z := by
  have ha := smooth_powered d hx
  have hb := RayForms.regular_canonical (primitive d).smooth hx
  exact ⟨CylinderTransgression.smooth_form ha hb,CylinderTransgression.closed ha hb
    (AngularPullback.extDeriv_pull_angular (PoweredPrimitive.smooth_power d hx) (PoweredPrimitive.power_ne d hx))⟩

theorem regular_pair (G : DirectionMap p) {z : ℝ × PolarChart} (hz : CanonicalPolar.Valid z.2) :
    FamilyInterpolation.Regular (pairCylinder G) z := by
  obtain ⟨ha,hc⟩ := PowerCorrection.raw_regular G hz
  have hb := RayExtension.regular p (primitive G.degree).smooth hz.1 hz.2.2
  exact ⟨CylinderTransgression.smooth_form ha hb,CylinderTransgression.closed ha hb hc⟩

theorem same_universal (d : ℕ) {v u : X → E} {S : Set X} {w : ℝ × X}
    (hw : w.2 ∈ S) (hs : UniqueDiffOn ℝ S) (hv : ∀ x ∈ S, ContDiffAt ℝ ∞ v x)
    (hu : ∀ x ∈ S, ContDiffAt ℝ ∞ u x) (hn : v w.2 ≠ 0) (hm : u w.2 ≠ 0)
    (hp : EqOn (poweredDirection d ∘ v) (poweredDirection d ∘ u) S)
    (hb : EqOn (RayForms.ray (primitive d).form v) (RayForms.ray (primitive d).form u) S) :
    Prism.pull (Prism.cylinder v) (universal d) w = Prism.pull (Prism.cylinder u) (universal d) w := by
  apply CylinderTransgression.test_eq hw hs hv hu (RayForms.regular_canonical (primitive d).smooth hn)
    (RayForms.regular_canonical (primitive d).smooth hm) _ hb
  have hf := (hv _ hw).differentiableAt (by simp)
  have hg := (hu _ hw).differentiableAt (by simp)
  have h₁ := (PoweredPrimitive.smooth_power d hn).differentiableAt (by simp)
  have h₂ := (PoweredPrimitive.smooth_power d hm).differentiableAt (by simp)
  exact (Prism.pull_comp alpha hf h₁).trans ((RayForms.pull_eqOn alpha (h₁.comp _ hf) (h₂.comp _ hg)
    (hs _ hw) hw hp).trans (Prism.pull_comp alpha hg h₂).symm)

theorem normalize_universal (d : ℕ) {v : X → E} {S : Set X} {w : ℝ × X}
    (hw : w.2 ∈ S) (hs : UniqueDiffOn ℝ S) (hv : ∀ x ∈ S, ContDiffAt ℝ ∞ v x) (hn : ∀ x ∈ S, v x ≠ 0) :
    Prism.pull (Prism.cylinder (NormedSpace.normalize ∘ v)) (universal d) w = Prism.pull (Prism.cylinder v) (universal d) w := by
  have hu (x) (hx : x ∈ S) := (AngularPullback.smooth_normalize (hn x hx)).comp x (hv x hx)
  have hm (x) (hx : x ∈ S) := (normalize_eq_zero_iff _).not.mpr (hn x hx)
  apply same_universal d hw hs hu hv (hm _ hw) (hn _ hw)
  · exact fun y _ ↦ congrFun (PoweredPrimitive.power_normalize d) (v y)
  · intro x hx
    exact RayForms.ray_eqOn _ ((hu _ hx).differentiableAt (by simp)) ((hv _ hx).differentiableAt (by simp)) (hm _ hx) (hn _ hx)
      (hs x hx) hx (fun y _ ↦ normalize_normalize (v y))

theorem angular_eq {d : ℕ} (hd : Even d) {v : X → E} {S : Set X} {w : ℝ × X}
    (hw : w.2 ∈ S) (hs : UniqueDiffOn ℝ S) (hv : ∀ x ∈ S, ContDiffAt ℝ ∞ v x) (hn : ∀ x ∈ S, v x ≠ 0) :
    AngularPairBoundary.angular (universal d) Prod.fst (v ∘ Prod.snd) w = Prism.pull (Prism.cylinder v) (universal d) w := by
  let n (x : X) := -v x
  have hn' (x) (hx : x ∈ S) : n x ≠ 0 := neg_ne_zero.mpr (hn x hx)
  have hs' (x) (hx : x ∈ S) : ContDiffAt ℝ ∞ n x := (hv x hx).neg
  have he := same_universal d (v := n) (u := v) hw hs hs' hv (hn' _ hw) (hn _ hw)
    (fun y _ ↦ congrFun (PoweredPrimitive.power_neg hd) (v y))
    (fun y hy ↦ RayForms.ray_neg _ ((hv y hy).differentiableAt (by simp)) (hn y hy))
  change (1/2:ℝ) • (Prism.pull (Prism.cylinder (NormedSpace.normalize ∘ v)) (universal d) w +
    Prism.pull (Prism.cylinder (NormedSpace.normalize ∘ n)) (universal d) w) = _
  rw [normalize_universal d hw hs hv hn,normalize_universal d hw hs hs' hn',he,← two_smul ℝ,smul_smul]
  norm_num

theorem boundary (G : DirectionMap p) {f : X → PolarChart} {v : X → E} {S : Set X} {w : ℝ × X}
    (hw : w.2 ∈ S) (hs : UniqueDiffOn ℝ S) (hf : ∀ x ∈ S, ContDiffAt ℝ ∞ f x)
    (hz : CanonicalPolar.Valid (f w.2)) (hv : ∀ x ∈ S, ContDiffAt ℝ ∞ v x) (hn : ∀ x ∈ S, v x ≠ 0)
    (hg : EqOn (PowerCorrection.direction G ∘ f) (poweredDirection G.degree ∘ v) S)
    (hb : EqOn (Prism.pull f (RayExtension.lift p (primitive G.degree).form)) (RayForms.ray (primitive G.degree).form v) S) :
    Prism.pull (Prism.cylinder f) (pairCylinder G) w =
      AngularPairBoundary.angular (universal G.degree) Prod.fst (v ∘ Prod.snd) w := by
  rw [angular_eq G.degree_even hw hs hv hn]
  apply CylinderTransgression.test_eq hw hs hf hv (RayExtension.regular p (primitive G.degree).smooth hz.1 hz.2.2)
    (RayForms.regular_canonical (primitive G.degree).smooth (hn _ hw)) _ hb
  have h₁ := (hf _ hw).differentiableAt (by simp)
  have h₂ := (hv _ hw).differentiableAt (by simp)
  have ha := (PowerCorrection.smooth_direction G hz).differentiableAt (by simp)
  have hd := (PoweredPrimitive.smooth_power G.degree (hn _ hw)).differentiableAt (by simp)
  exact (Prism.pull_comp alpha h₁ ha).trans ((RayForms.pull_eqOn alpha (ha.comp _ h₁) (hd.comp _ h₂)
    (hs _ hw) hw hg).trans (Prism.pull_comp alpha h₂ hd).symm)

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.AngularHomotopy
