import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CanonicalPolar
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.EndTransport
import Submission.Obl.Configuration__existsClutchingPropagator

/- Adapted from this LOT tree, o003, x0014 at dbe9e41, PolarTransport.lean. -/

/-!
# Contraction of spatially supported polar forms

Translate in the first spatial point while holding the parameters, polar radius
and direction fixed. The transport is the identity at the start of the
cylinder and zero at its finish. At every time it has bounded support
and is closed, including at zero radius.
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CapTransport

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.EndTransport

open Set Filter Topology MeasureTheory NormedSpace
open Submission.Lib Submission.Lib.TetrahedronIntegral
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
open Submission.Obl.Configuration__existsClutchingPropagator
open scoped ContDiff

noncomputable section

/-- The support and collision information needed to transport a closed
three-form off a two-point chart. -/
structure SupportedForm where
  value : ThreeForm PolarChart
  bound : ℝ
  one_lt_bound : 1 < bound
  smooth : ∀ {z : PolarChart}, CanonicalPolar.Valid z → ContDiffAt ℝ ∞ value z
  closed : ∀ {z : PolarChart}, CanonicalPolar.Valid z → extDeriv value z = 0
  support : ∀ {z : PolarChart}, CanonicalPolar.Valid z → bound < ‖z.2.1‖ → value z = 0
  large_radius : ∀ {z : PolarChart}, CanonicalPolar.Valid z → 2 * bound < z.2.2.1 → value z = 0
  collision : ∀ {z : PairChart}, z.1 ∈ square → z.2.2 ≠ 0 → pull CanonicalPolar.collision value z = 0

variable {Y D : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

namespace Supported

def spatialBump (A : SupportedForm) : ContDiffBump (0 : E) :=
  ⟨A.bound + 1, A.bound + 2,
    by linarith [A.one_lt_bound], by linarith⟩

def input (A : SupportedForm) (z : Chart) := spatialBump A z.2 • pull polar (A.value) z

theorem input_eq (A : SupportedForm) {z : Chart} (hz : CanonicalPolar.Valid (polar z)) :
    input A z = pull polar (A.value) z := by
  by_cases h : ‖z.2‖ ≤ A.bound + 1
  · have h1 := (spatialBump A).one_of_mem_closedBall (x := z.2) (by simpa [spatialBump] using h)
    simp [input,h1]
  · have he := Prism.pull_eq_zero (f := polar) (x := z) (A.support hz
      (by change A.bound < ‖z.2‖; linarith))
    change spatialBump A z.2 • Prism.pull polar (A.value) z =
      Prism.pull polar (A.value) z
    rw [he, smul_zero]

theorem input_support (A : SupportedForm) (q : ℝ × Shape) (b : E) (h : A.bound + 2 < ‖b‖) :
    input A (q,b) = 0 := by
  have h0 := (spatialBump A).zero_of_le_dist (x := b) (by simpa [spatialBump] using h.le)
  simp [input,h0]

theorem smooth_input (A : SupportedForm) {z : Chart} (hz : CanonicalPolar.Valid (polar z)) :
    ContDiffAt ℝ ∞ (input A) z := ((spatialBump A).contDiff.comp contDiff_snd).contDiffAt.smul
      (AngularPullback.contDiffAt_pull smooth_polar.contDiffAt (A.smooth hz))

theorem closed_input (A : SupportedForm) {z : Chart} (hz : CanonicalPolar.Valid (polar z)) :
    extDeriv (input A) z = 0 := by
  have hr := mem_region hz
  have hreg := A.smooth hz
  refine (IntervalPrimitive.extDeriv_congr hr (unique_region z hr) (smooth_input A hz)
    (Prism.smooth_pull smooth_polar.contDiffAt hreg) (fun _ hw ↦ input_eq A (region_valid hw))).trans ?_
  rw [Prism.extDeriv_pull smooth_polar.contDiffAt hreg]
  exact Prism.pull_eq_zero (A.closed hz)

def moved (A : SupportedForm) : ThreeForm Chart := transport shift factor (input A)

theorem moved_regular (A : SupportedForm) {z : Chart} (hz : CanonicalPolar.Valid (polar z)) :
    ContDiffAt ℝ ∞ (moved A) z ∧ extDeriv (moved A) z = 0 := by
  apply transport_smooth_closed smooth_shift smooth_factor factor_nonneg shift_near_one
    (fun _ ↦ smooth_input A hz) (fun _ ↦ closed_input A hz) (input_support A)

theorem moved_start (A : SupportedForm) {z : Chart} (ht : times z = 0) (hz : CanonicalPolar.Valid (polar z)) :
    moved A z = pull polar (A.value) z := by
  refine (transport_identity (z := z) (l := shift) (k := factor) ?_ ?_ (input A)).trans (input_eq A hz)
  · filter_upwards [smooth_times.continuous.continuousAt.eventually_lt_const
      (show times z < (1/8:ℝ) by rw [ht]; norm_num)] with y hy
    exact Real.smoothTransition.zero_of_nonpos (by linarith : 8*times y - 1 ≤ 0)
  · filter_upwards [smooth_times.continuous.continuousAt.eventually_lt_const
      (show times z < (1/2:ℝ) by rw [ht]; norm_num)] with y hy
    simp [factor,Real.smoothTransition.zero_of_nonpos (by linarith : 8*times y-4 ≤ 0)]

theorem moved_finish (A : SupportedForm) {z : Chart} (ht : times z = 1) : moved A z = 0 := by
  have h : factor z = 0 := by
    rw [factor, ht, Real.smoothTransition.one_of_one_le (by norm_num : 1 ≤ 8*(1:ℝ)-4), sub_self]
  simp [moved,transport,h]

theorem moved_outside (A : SupportedForm) {z : Chart} (h : A.bound + 4 < ‖z.2‖) :
    moved A z = 0 := by
  apply transport_zero_far (l := shift) (k := factor) _ _ (input_support A z.1) (by linarith)
  · rw [shift, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  · rw [abs_of_nonneg (factor_nonneg z)]
    exact factor_le_one z

theorem moved_large_radius (A : SupportedForm) {z : Chart} (hz : CanonicalPolar.Valid (polar z))
    (hr : 2 * A.bound < z.1.2.2.1) : moved A z = 0 := by
  unfold moved transport
  split_ifs with h
  · rfl
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro a _
  let y := sample shift factor a z
  have he : input A y = 0 := by
    rw [input_eq A (z := y) hz]
    exact Prism.pull_eq_zero (A.large_radius (z := polar y) hz hr)
  change kernel a • (input A y).compContinuousLinearMap _ = 0
  rw [he]
  ext v
  exact mul_zero _

/-- A parameter face is preserved when each sample on that face factors
through a vanishing pullback of the original discrepancy. -/
theorem moved_face_zero (A : SupportedForm) {g : Y → Chart} {x : Y} (hg : ContDiffAt ℝ ∞ g x)
    (hz : CanonicalPolar.Valid (polar (g x))) {f : D → PolarChart} (hf : ContDiff ℝ ∞ f)
    (J : E → Y → D) (hJ : ∀ a, factor (g x) ≠ 0 → ContDiffAt ℝ ∞ (J a) x)
    (he : ∀ a, polar ∘ (sample shift factor a ∘ g) = f ∘ J a)
    (h0 : ∀ a, factor (g x) ≠ 0 → pull f (A.value) (J a x) = 0) :
    pull g (moved A) x = 0 := by
  apply pull_transport_zero smooth_shift smooth_factor (fun _ ↦ smooth_input A hz)
  intro a hk
  have hs := smooth_sample_comp a hg hk
  have hs' := smooth_sample_comp (g := id) a (x := g x) contDiffAt_id hk
  have heval := pull_eq_of_value (sample shift factor a ∘ g) (x := x)
    (input_eq A (z := sample shift factor a (g x)) hz)
  calc
    _ = pull (sample shift factor a ∘ g) (input A) x :=
      AngularPullback.pull_comp _ (hg.differentiableAt (by simp)) (hs'.differentiableAt (by simp))
    _ = pull (sample shift factor a ∘ g) (pull polar (A.value)) x := heval
    _ = pull (polar ∘ (sample shift factor a ∘ g)) (A.value) x :=
      AngularPullback.pull_comp _ (hs.differentiableAt (by simp)) (smooth_polar.differentiable (by simp) _)
    _ = pull (J a) (pull f (A.value)) x := by
      rw [he, AngularPullback.pull_comp _ ((hJ a hk).differentiableAt (by simp)) (hf.differentiable (by simp) _)]
    _ = 0 := Prism.pull_eq_zero (h0 a hk)

def form (A : SupportedForm) : ThreeForm PolarCylinder := pull collect (moved A)

theorem form_regular (A : SupportedForm) {z : PolarCylinder} (hz : CanonicalPolar.Valid z.2) :
    ContDiffAt ℝ ∞ (form A) z ∧ extDeriv (form A) z = 0 := by
  obtain ⟨hs,hd⟩ := moved_regular A (z := collect z) hz
  exact ⟨AngularPullback.contDiffAt_pull smooth_collect.contDiffAt hs,
    closed_pull smooth_collect.contDiffAt hs hd⟩

theorem form_start (A : SupportedForm) {z : PolarCylinder} (ht : z.1 = 0) (hz : CanonicalPolar.Valid z.2) :
    form A z = pull Prod.snd (A.value) z := by
  have h := pull_eq_of_value collect (x := z) (moved_start A (z := collect z) ht hz)
  exact h.trans (AngularPullback.pull_comp _ (smooth_collect.differentiable (by simp) z)
    (smooth_polar.differentiable (by simp) _))

theorem form_finish (A : SupportedForm) {z : PolarCylinder} (ht : z.1 = 1) : form A z = 0 :=
  Prism.pull_eq_zero (moved_finish A (z := collect z) ht)

theorem form_collision (A : SupportedForm) {w : ℝ × PairChart} (hq : w.2.1 ∈ square) (hu : w.2.2.2 ≠ 0) :
    pull cylCollision (form A) w = 0 := by
  let g := collect ∘ cylCollision
  let J (a : E) (z : ℝ × PairChart) : PairChart := (z.2.1,(sample shift factor a (g z)).2,z.2.2.2)
  have hg : ContDiff ℝ ∞ g := smooth_collect.comp smooth_cylCollision
  unfold form
  rw [AngularPullback.pull_comp _ (smooth_cylCollision.differentiable (by simp) w) (smooth_collect.differentiable (by simp) _)]
  apply moved_face_zero A (g := g) hg.contDiffAt ⟨hq,le_rfl,hu⟩ CanonicalPolar.smooth_collision J
  · intro a hk
    exact (by fun_prop : ContDiffAt ℝ ∞ (fun z : ℝ × PairChart ↦ z.2.1) w).prodMk
      ((smooth_sample_comp a hg.contDiffAt hk).snd.prodMk (by fun_prop))
  · intro a; rfl
  · intro a _
    exact A.collision (z := J a w) hq hu

def radiusBound (A : SupportedForm) : ℝ := 3*A.bound + 4

theorem form_far (A : SupportedForm) (a : ℝ) {z : PairChart} (hq : z.1 ∈ square) (hd : z.2.1 ≠ z.2.2)
    (hfar : radiusBound A < ExteriorModel.extent z) : form A (a,LocalPropagator.polarCoords z) = 0 := by
  let Z := collect (a,LocalPropagator.polarCoords z)
  change Prism.pull collect (moved A) (a,LocalPropagator.polarCoords z) = 0
  apply Prism.pull_eq_zero
  change moved A Z = 0
  by_cases h : 2*A.bound < ‖z.2.2-z.2.1‖
  · exact moved_large_radius A ⟨hq,norm_nonneg _,(normalize_eq_zero_iff _).not.mpr (sub_ne_zero.mpr hd.symm)⟩ h
  · apply moved_outside
    change A.bound + 4 < ‖z.2.1‖
    have hxy : ‖z.2.2‖ ≤ ‖z.2.2-z.2.1‖ + ‖z.2.1‖ := by
      simpa only [sub_add_cancel] using norm_add_le (z.2.2-z.2.1) z.2.1
    change 3*A.bound + 4 < max ‖z.2.1‖ ‖z.2.2‖ at hfar
    rcases lt_max_iff.mp hfar with hh | hh <;> linarith [A.one_lt_bound]

end Supported

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CapTransport
