-- Adapted from o003/x0014, dc8c919, Submission/Obl/Disk__nontrivialFundamentalGroup/EndTransport.lean.
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.CanonicalPolar
import Submission.Obl.Configuration__existsClutchingPropagator

/-!
# Contraction of an end-propagator discrepancy

Translate in the first spatial point while holding the base, polar radius
and direction fixed. The transport is the identity at the start of the
cylinder and zero at its finish. At every time it has bounded support
and is closed, including at zero radius.
-/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.EndTransport

open Set Filter Topology MeasureTheory NormedSpace
open Submission.Lib Submission.Lib.TetrahedronIntegral
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Submission.Obl.Configuration__existsClutchingPropagator
open scoped ContDiff

noncomputable section

abbrev Shape := Base × ℝ × E
abbrev Chart := (ℝ × Shape) × E
abbrev PolarCylinder := ℝ × PolarChart

def polar (z : Chart) : PolarChart := (z.1.2.1,z.2,z.1.2.2)
def collect (z : PolarCylinder) : Chart := ((z.1,z.2.1,z.2.2.2),z.2.2.1)
def times (z : Chart) : ℝ := z.1.1

theorem smooth_polar : ContDiff ℝ ∞ polar := by unfold polar; fun_prop
theorem smooth_collect : ContDiff ℝ ∞ collect := by unfold collect; fun_prop
theorem smooth_times : ContDiff ℝ ∞ times := by unfold times; fun_prop

def region : Set Chart := (univ ×ˢ (square ×ˢ (Ici 0 ×ˢ ({0} : Set E)ᶜ))) ×ˢ univ

theorem unique_region : UniqueDiffOn ℝ region := by
  have hu : UniqueDiffOn ℝ (({0} : Set E)ᶜ) := isOpen_compl_singleton.uniqueDiffOn
  have hq : UniqueDiffOn ℝ square := uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_Icc_zero_one
  exact (uniqueDiffOn_univ.prod (hq.prod ((uniqueDiffOn_Ici 0).prod hu))).prod uniqueDiffOn_univ

theorem region_valid {z : Chart} (hz : z ∈ region) : CanonicalPolar.Valid (polar z) :=
  ⟨hz.1.2.1,hz.1.2.2.1,hz.1.2.2.2⟩

theorem mem_region {z : Chart} (hz : CanonicalPolar.Valid (polar z)) : z ∈ region :=
  ⟨⟨trivial,hz.1,hz.2.1,hz.2.2⟩,trivial⟩

variable {p : SmoothLoop}

def spatialBump (u v : Propagator p) : ContDiffBump (0 : E) :=
  ⟨CanonicalPolar.bound u v + 1, CanonicalPolar.bound u v + 2,
    by linarith [CanonicalPolar.one_lt_bound u v], by linarith⟩

def input (u v : Propagator p) (z : Chart) := spatialBump u v z.2 • pull polar (CanonicalPolar.difference u v) z

theorem input_eq (u v : Propagator p) {z : Chart} (hz : CanonicalPolar.Valid (polar z)) :
    input u v z = pull polar (CanonicalPolar.difference u v) z := by
  by_cases h : ‖z.2‖ ≤ CanonicalPolar.bound u v + 1
  · have h1 := (spatialBump u v).one_of_mem_closedBall (x := z.2) (by simpa [spatialBump] using h)
    simp [input,h1]
  · have he := Prism.pull_eq_zero (f := polar) (x := z) (CanonicalPolar.difference_support u v hz
      (by change CanonicalPolar.bound u v < ‖z.2‖; linarith))
    change spatialBump u v z.2 • Prism.pull polar (CanonicalPolar.difference u v) z =
      Prism.pull polar (CanonicalPolar.difference u v) z
    rw [he, smul_zero]

theorem input_support (u v : Propagator p) (q : ℝ × Shape) (b : E) (h : CanonicalPolar.bound u v + 2 < ‖b‖) :
    input u v (q,b) = 0 := by
  have h0 := (spatialBump u v).zero_of_le_dist (x := b) (by simpa [spatialBump] using h.le)
  simp [input,h0]

theorem smooth_input (u v : Propagator p) {z : Chart} (hz : CanonicalPolar.Valid (polar z)) :
    ContDiffAt ℝ ∞ (input u v) z := ((spatialBump u v).contDiff.comp contDiff_snd).contDiffAt.smul
      (AngularPullback.contDiffAt_pull smooth_polar.contDiffAt (CanonicalPolar.smooth_difference u v hz))

theorem closed_input (u v : Propagator p) {z : Chart} (hz : CanonicalPolar.Valid (polar z)) :
    extDeriv (input u v) z = 0 := by
  have hr := mem_region hz
  have hreg := CanonicalPolar.smooth_difference u v hz
  refine (IntervalPrimitive.extDeriv_congr hr (unique_region z hr) (smooth_input u v hz)
    (Prism.smooth_pull smooth_polar.contDiffAt hreg) (fun _ hw ↦ input_eq u v (region_valid hw))).trans ?_
  rw [Prism.extDeriv_pull smooth_polar.contDiffAt hreg]
  exact Prism.pull_eq_zero (CanonicalPolar.closed_difference u v hz)

def shift (z : Chart) : ℝ := Real.smoothTransition (8 * times z - 1)
def factor (z : Chart) : ℝ := 1 - Real.smoothTransition (8 * times z - 4)

theorem smooth_shift : ContDiff ℝ ∞ shift :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul smooth_times).sub contDiff_const)
theorem smooth_factor : ContDiff ℝ ∞ factor :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_const.mul smooth_times).sub contDiff_const))

theorem factor_nonneg (z : Chart) : 0 ≤ factor z := sub_nonneg.mpr (Real.smoothTransition.le_one _)
theorem factor_le_one (z : Chart) : factor z ≤ 1 := sub_le_self _ (Real.smoothTransition.nonneg _)

theorem shift_near_one {z : Chart} (h : factor z = 0) : shift =ᶠ[𝓝 z] fun _ ↦ 1 := by
  have ht : (1/4:ℝ) < times z := by
    by_contra! ht
    have he : Real.smoothTransition (8*times z-4) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [factor,he] at h
  filter_upwards [smooth_times.continuous.continuousAt.eventually_const_lt ht] with w hw
  exact Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 8*times w - 1)

def moved (u v : Propagator p) : ThreeForm Chart := transport shift factor (input u v)

theorem moved_regular (u v : Propagator p) {z : Chart} (hz : CanonicalPolar.Valid (polar z)) :
    ContDiffAt ℝ ∞ (moved u v) z ∧ extDeriv (moved u v) z = 0 := by
  apply transport_smooth_closed smooth_shift smooth_factor factor_nonneg shift_near_one
    (fun _ ↦ smooth_input u v hz) (fun _ ↦ closed_input u v hz) (input_support u v)

theorem moved_start (u v : Propagator p) {z : Chart} (ht : times z = 0) (hz : CanonicalPolar.Valid (polar z)) :
    moved u v z = pull polar (CanonicalPolar.difference u v) z := by
  refine (transport_identity (z := z) (l := shift) (k := factor) ?_ ?_ (input u v)).trans (input_eq u v hz)
  · filter_upwards [smooth_times.continuous.continuousAt.eventually_lt_const
      (show times z < (1/8:ℝ) by rw [ht]; norm_num)] with y hy
    exact Real.smoothTransition.zero_of_nonpos (by linarith : 8*times y - 1 ≤ 0)
  · filter_upwards [smooth_times.continuous.continuousAt.eventually_lt_const
      (show times z < (1/2:ℝ) by rw [ht]; norm_num)] with y hy
    simp [factor,Real.smoothTransition.zero_of_nonpos (by linarith : 8*times y-4 ≤ 0)]

theorem moved_finish (u v : Propagator p) {z : Chart} (ht : times z = 1) : moved u v z = 0 := by
  have h : factor z = 0 := by
    rw [factor, ht, Real.smoothTransition.one_of_one_le (by norm_num : 1 ≤ 8*(1:ℝ)-4), sub_self]
  simp [moved,transport,h]

theorem moved_outside (u v : Propagator p) {z : Chart} (h : CanonicalPolar.bound u v + 4 < ‖z.2‖) :
    moved u v z = 0 := by
  apply transport_zero_far (l := shift) (k := factor) _ _ (input_support u v z.1) (by linarith)
  · rw [shift, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  · rw [abs_of_nonneg (factor_nonneg z)]
    exact factor_le_one z

theorem moved_large_radius (u v : Propagator p) {z : Chart} (hz : CanonicalPolar.Valid (polar z))
    (hr : 2 * CanonicalPolar.bound u v < z.1.2.2.1) : moved u v z = 0 := by
  unfold moved transport
  split_ifs with h
  · rfl
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro a _
  let y := sample shift factor a z
  have he : input u v y = 0 := by
    rw [input_eq u v (z := y) hz]
    exact Prism.pull_eq_zero (CanonicalPolar.difference_large_radius u v (z := polar y) hz hr)
  change kernel a • (input u v y).compContinuousLinearMap _ = 0
  rw [he]
  ext v
  exact mul_zero _

variable {Y D : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

theorem smooth_sample_comp {g : Y → Chart} {x : Y} (a : E) (hg : ContDiffAt ℝ ∞ g x)
    (hk : factor (g x) ≠ 0) : ContDiffAt ℝ ∞ (sample shift factor a ∘ g) x :=
  (smoothAt_sample smooth_shift.contDiffAt smooth_factor.contDiffAt hk a).comp x (f := fun y ↦ (g y,a)) (hg.prodMk contDiffAt_const)

/-- A parameter face is preserved when each sample on that face factors
through a vanishing pullback of the original discrepancy. -/
theorem moved_face_zero (u v : Propagator p) {g : Y → Chart} {x : Y} (hg : ContDiffAt ℝ ∞ g x)
    (hz : CanonicalPolar.Valid (polar (g x))) {f : D → PolarChart} (hf : ContDiff ℝ ∞ f)
    (J : E → Y → D) (hJ : ∀ a, factor (g x) ≠ 0 → ContDiffAt ℝ ∞ (J a) x)
    (he : ∀ a, polar ∘ (sample shift factor a ∘ g) = f ∘ J a)
    (h0 : ∀ a, factor (g x) ≠ 0 → pull f (CanonicalPolar.difference u v) (J a x) = 0) :
    pull g (moved u v) x = 0 := by
  apply pull_transport_zero smooth_shift smooth_factor (fun _ ↦ smooth_input u v hz)
  intro a hk
  have hs := smooth_sample_comp a hg hk
  have hs' := smooth_sample_comp (g := id) a (x := g x) contDiffAt_id hk
  have heval := pull_eq_of_value (sample shift factor a ∘ g) (x := x)
    (input_eq u v (z := sample shift factor a (g x)) hz)
  calc
    _ = pull (sample shift factor a ∘ g) (input u v) x :=
      AngularPullback.pull_comp _ (hg.differentiableAt (by simp)) (hs'.differentiableAt (by simp))
    _ = pull (sample shift factor a ∘ g) (pull polar (CanonicalPolar.difference u v)) x := heval
    _ = pull (polar ∘ (sample shift factor a ∘ g)) (CanonicalPolar.difference u v) x :=
      AngularPullback.pull_comp _ (hs.differentiableAt (by simp)) (smooth_polar.differentiable (by simp) _)
    _ = pull (J a) (pull f (CanonicalPolar.difference u v)) x := by
      rw [he, AngularPullback.pull_comp _ ((hJ a hk).differentiableAt (by simp)) (hf.differentiable (by simp) _)]
    _ = 0 := Prism.pull_eq_zero (h0 a hk)

def form (u v : Propagator p) : ThreeForm PolarCylinder := pull collect (moved u v)

theorem form_regular (u v : Propagator p) {z : PolarCylinder} (hz : CanonicalPolar.Valid z.2) :
    ContDiffAt ℝ ∞ (form u v) z ∧ extDeriv (form u v) z = 0 := by
  obtain ⟨hs,hd⟩ := moved_regular u v (z := collect z) hz
  exact ⟨AngularPullback.contDiffAt_pull smooth_collect.contDiffAt hs,
    closed_pull smooth_collect.contDiffAt hs hd⟩

theorem form_start (u v : Propagator p) {z : PolarCylinder} (ht : z.1 = 0) (hz : CanonicalPolar.Valid z.2) :
    form u v z = pull Prod.snd (CanonicalPolar.difference u v) z := by
  have h := pull_eq_of_value collect (x := z) (moved_start u v (z := collect z) ht hz)
  exact h.trans (AngularPullback.pull_comp _ (smooth_collect.differentiable (by simp) z)
    (smooth_polar.differentiable (by simp) _))

theorem form_finish (u v : Propagator p) {z : PolarCylinder} (ht : z.1 = 1) : form u v z = 0 :=
  Prism.pull_eq_zero (moved_finish u v (z := collect z) ht)

def cylCollision (w : ℝ × PairChart) : PolarCylinder := (w.1,CanonicalPolar.collision w.2)
def cylSide (i : Fin 4) (w : ℝ × CanonicalPolar.SidePolar) : PolarCylinder := (w.1,CanonicalPolar.polarSide i w.2)

theorem smooth_cylCollision : ContDiff ℝ ∞ cylCollision :=
  contDiff_fst.prodMk (CanonicalPolar.smooth_collision.comp contDiff_snd)

theorem smooth_cylSide (i : Fin 4) : ContDiff ℝ ∞ (cylSide i) :=
  contDiff_fst.prodMk ((CanonicalPolar.smooth_polarSide i).comp contDiff_snd)

theorem form_collision (u v : Propagator p) {w : ℝ × PairChart} (hq : w.2.1 ∈ square) (hu : w.2.2.2 ≠ 0) :
    pull cylCollision (form u v) w = 0 := by
  let g := collect ∘ cylCollision
  let J (a : E) (z : ℝ × PairChart) : PairChart := (z.2.1,(sample shift factor a (g z)).2,z.2.2.2)
  have hg : ContDiff ℝ ∞ g := smooth_collect.comp smooth_cylCollision
  unfold form
  rw [AngularPullback.pull_comp _ (smooth_cylCollision.differentiable (by simp) w) (smooth_collect.differentiable (by simp) _)]
  apply moved_face_zero u v (g := g) hg.contDiffAt ⟨hq,le_rfl,hu⟩ CanonicalPolar.smooth_collision J
  · intro a hk
    exact (by fun_prop : ContDiffAt ℝ ∞ (fun z : ℝ × PairChart ↦ z.2.1) w).prodMk
      ((smooth_sample_comp a hg.contDiffAt hk).snd.prodMk (by fun_prop))
  · intro a; rfl
  · intro a _
    exact CanonicalPolar.difference_collision u v (z := J a w) hq hu

theorem form_side (u v : Propagator p) (i : Fin 4) {w : ℝ × CanonicalPolar.SidePolar}
    (ht : w.2.1 ∈ Icc 0 1) (hr : 0 ≤ w.2.2.2.1) (hu : w.2.2.2.2 ≠ 0) :
    pull (cylSide i) (form u v) w = 0 := by
  let g := collect ∘ cylSide i
  let J (a : E) (z : ℝ × CanonicalPolar.SidePolar) : CanonicalPolar.SidePolar :=
    (z.2.1,(sample shift factor a (g z)).2,z.2.2.2)
  have hg : ContDiff ℝ ∞ g := smooth_collect.comp (smooth_cylSide i)
  unfold form
  rw [AngularPullback.pull_comp _ ((smooth_cylSide i).differentiable (by simp) w) (smooth_collect.differentiable (by simp) _)]
  apply moved_face_zero u v (g := g) hg.contDiffAt ⟨CanonicalPolar.side_mem i ht,hr,hu⟩
    (CanonicalPolar.smooth_polarSide i) J
  · intro a hk
    exact (by fun_prop : ContDiffAt ℝ ∞ (fun z : ℝ × CanonicalPolar.SidePolar ↦ z.2.1) w).prodMk
      ((smooth_sample_comp a hg.contDiffAt hk).snd.prodMk (by fun_prop))
  · intro a; rfl
  · intro a _
    exact CanonicalPolar.difference_side u v i (z := J a w) ht hr hu

def radiusBound (u v : Propagator p) : ℝ := 3*CanonicalPolar.bound u v + 4

theorem form_far (u v : Propagator p) (a : ℝ) {z : PairChart} (hq : z.1 ∈ square) (hd : z.2.1 ≠ z.2.2)
    (hfar : radiusBound u v < ExteriorModel.extent z) : form u v (a,LocalPropagator.polarCoords z) = 0 := by
  let Z := collect (a,LocalPropagator.polarCoords z)
  change Prism.pull collect (moved u v) (a,LocalPropagator.polarCoords z) = 0
  apply Prism.pull_eq_zero
  change moved u v Z = 0
  by_cases h : 2*CanonicalPolar.bound u v < ‖z.2.2-z.2.1‖
  · exact moved_large_radius u v ⟨hq,norm_nonneg _,(normalize_eq_zero_iff _).not.mpr (sub_ne_zero.mpr hd.symm)⟩ h
  · apply moved_outside
    change CanonicalPolar.bound u v + 4 < ‖z.2.1‖
    have hxy : ‖z.2.2‖ ≤ ‖z.2.2-z.2.1‖ + ‖z.2.1‖ := by
      simpa only [sub_add_cancel] using norm_add_le (z.2.2-z.2.1) z.2.1
    change 3*CanonicalPolar.bound u v + 4 < max ‖z.2.1‖ ‖z.2.2‖ at hfar
    rcases lt_max_iff.mp hfar with hh | hh <;> linarith [CanonicalPolar.one_lt_bound u v]

end

end Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.EndTransport
