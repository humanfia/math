-- Adapted from o003/x0014, 6ad8ae1, Submission/Obl/Disk__nontrivialFundamentalGroup/CanonicalPolar.lean.
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.ExteriorModel
import Submission.Lib.ClutchingCylinder

/-!
# Normalized polar representatives of arbitrary propagators

An ambient polar form includes components normal to the direction sphere.
Pullback under direction normalization recovers the entire form determined
by its interior and collision traces. Closedness on positive radii then
extends to radius zero by continuity.
-/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.CanonicalPolar

open Set Filter Topology NormedSpace
open Submission.Lib Submission.Lib.TetrahedronIntegral
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open scoped ContDiff

noncomputable section

def normalizePolar (z : PolarChart) : PolarChart := (z.1,z.2.1,z.2.2.1,normalize z.2.2.2)
def realizedPair (z : PolarChart) : PairChart := (z.1,z.2.1,z.2.1+z.2.2.1 • normalize z.2.2.2)
def radiusAt (z : PolarChart) (r : ℝ) : PolarChart := (z.1,z.2.1,r,z.2.2.2)
def Valid (z : PolarChart) : Prop := z.1 ∈ square ∧ 0 ≤ z.2.2.1 ∧ z.2.2.2 ≠ 0

def canonical (a : ThreeForm PolarChart) : ThreeForm PolarChart := pull normalizePolar a

theorem smooth_normalizePolar {z : PolarChart} (hu : z.2.2.2 ≠ 0) : ContDiffAt ℝ ∞ normalizePolar z := by
  have hn := (AngularPullback.smooth_normalize hu).comp z (f := fun w : PolarChart ↦ w.2.2.2) (by fun_prop)
  exact contDiffAt_fst.prodMk ((by fun_prop : ContDiffAt ℝ ∞ (fun w : PolarChart ↦ w.2.1) z).prodMk
    ((by fun_prop : ContDiffAt ℝ ∞ (fun w : PolarChart ↦ w.2.2.1) z).prodMk hn))

theorem smooth_realizedPair {z : PolarChart} (hu : z.2.2.2 ≠ 0) : ContDiffAt ℝ ∞ realizedPair z := by
  have hn := (AngularPullback.smooth_normalize hu).comp z (f := fun w : PolarChart ↦ w.2.2.2) (by fun_prop)
  change ContDiffAt ℝ ∞ (fun w : PolarChart ↦ (w.1,w.2.1,w.2.1+w.2.2.1 • normalize w.2.2.2)) z
  fun_prop

theorem realizedPair_distinct {z : PolarChart} (hr : 0 < z.2.2.1) (hu : z.2.2.2 ≠ 0) :
    (realizedPair z).2.1 ≠ (realizedPair z).2.2 := by
  change z.2.1 ≠ z.2.1 + z.2.2.1 • normalize z.2.2.2
  exact fun h ↦ (smul_ne_zero hr.ne' ((normalize_eq_zero_iff _).not.mpr hu))
    (by simpa using h.symm)

theorem polarCoords_realizedPair {z : PolarChart} (hr : 0 < z.2.2.1) (hu : z.2.2.2 ≠ 0) :
    LocalPropagator.polarCoords (realizedPair z) = normalizePolar z := by
  simp [LocalPropagator.polarCoords,realizedPair,normalizePolar,norm_smul, Real.norm_of_nonneg hr.le,
    norm_normalize hu, normalize_smul_of_pos hr]

theorem pull_congr_eventually {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f g : X → Y} {x : X}
    (h : f =ᶠ[𝓝 x] g) (a : ThreeForm Y) : pull f a x = pull g a x := by
  unfold pull
  rw [h.self_of_nhds, h.fderiv_eq]

theorem canonical_eq_interior_pull (a : ThreeForm PolarChart) {z : PolarChart}
    (hr : 0 < z.2.2.1) (hu : z.2.2.2 ≠ 0) : canonical a z = pull realizedPair (interior a) z := by
  have hd := realizedPair_distinct hr hu
  change pull normalizePolar a z = pull realizedPair (pull LocalPropagator.polarCoords a) z
  rw [AngularPullback.pull_comp _ ((smooth_realizedPair hu).differentiableAt (by simp))
    ((LocalPropagator.smooth_polarCoords hd).differentiableAt (by simp))]
  apply pull_congr_eventually
  have hpos : IsOpen {w : PolarChart | 0 < w.2.2.1} := isOpen_lt continuous_const (by fun_prop)
  have hne : IsOpen {w : PolarChart | w.2.2.2 ≠ 0} := isOpen_ne_fun (by fun_prop) continuous_const
  filter_upwards [hpos.mem_nhds hr,hne.mem_nhds hu] with w hw hw'
  exact (polarCoords_realizedPair hw hw').symm

theorem interior_canonical (a : ThreeForm PolarChart) {z : PairChart} (hd : z.2.1 ≠ z.2.2) :
    interior (canonical a) z = interior a z := by
  have hn : (LocalPropagator.polarCoords z).2.2.2 ≠ 0 := (normalize_eq_zero_iff _).not.mpr (sub_ne_zero.mpr hd.symm)
  change pull LocalPropagator.polarCoords (pull normalizePolar a) z = pull LocalPropagator.polarCoords a z
  rw [AngularPullback.pull_comp _ ((LocalPropagator.smooth_polarCoords hd).differentiableAt (by simp))
    ((smooth_normalizePolar hn).differentiableAt (by simp))]
  have h : normalizePolar ∘ LocalPropagator.polarCoords = LocalPropagator.polarCoords := by
    funext w; simp [normalizePolar,LocalPropagator.polarCoords]
  rw [h]

theorem smooth_canonical {p : SmoothLoop} (w : Propagator p) {z : PolarChart} (hz : Valid z) :
    ContDiffAt ℝ ∞ (canonical w.form) z :=
  AngularPullback.contDiffAt_pull (smooth_normalizePolar hz.2.2)
    (w.smooth (normalizePolar z) hz.1 hz.2.1 (norm_normalize hz.2.2))

theorem smooth_interior {p : SmoothLoop} (w : Propagator p) {z : PairChart} (hq : z.1 ∈ square)
    (hd : z.2.1 ≠ z.2.2) : ContDiffAt ℝ ∞ (interior w.form) z :=
  AngularPullback.contDiffAt_pull (LocalPropagator.smooth_polarCoords hd)
    (w.smooth (LocalPropagator.polarCoords z) hq (norm_nonneg _) (norm_normalize (sub_ne_zero.mpr hd.symm)))

theorem closed_canonical_pos {p : SmoothLoop} (w : Propagator p) {z : PolarChart} (hq : z.1 ∈ square)
    (hr : 0 < z.2.2.1) (hu : z.2.2.2 ≠ 0) : extDeriv (canonical w.form) z = 0 := by
  have hd := realizedPair_distinct hr hu
  have he : canonical w.form =ᶠ[𝓝 z] pull realizedPair (interior w.form) := by
    have hpos : IsOpen {v : PolarChart | 0 < v.2.2.1} := isOpen_lt continuous_const (by fun_prop)
    have hne : IsOpen {v : PolarChart | v.2.2.2 ≠ 0} := isOpen_ne_fun (by fun_prop) continuous_const
    filter_upwards [hpos.mem_nhds hr,hne.mem_nhds hu] with v hv hv'
    exact canonical_eq_interior_pull w.form hv hv'
  refine he.extDeriv_eq.trans ?_
  change extDeriv (Prism.pull realizedPair (interior w.form)) z = 0
  rw [Prism.extDeriv_pull (smooth_realizedPair hu) (smooth_interior w hq hd)]
  exact Prism.pull_eq_zero (w.closed _ hq hd)

theorem eq_at_zero_of_pos {Y : Type*} [TopologicalSpace Y] [T1Space Y] {f : ℝ → Y} {v : Y}
    (hf : ContinuousAt f 0) (h : ∀ r > 0, f r = v) : f 0 = v := by
  apply (isClosed_singleton (x := v)).mem_of_tendsto (hf.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact h r hr

theorem closed_canonical {p : SmoothLoop} (w : Propagator p) {z : PolarChart} (hz : Valid z) :
    extDeriv (canonical w.form) z = 0 := by
  rcases hz.2.1.eq_or_lt with h | h
  · have he : radiusAt z 0 = z := (congrArg (radiusAt z) h).trans rfl
    have hs : ContinuousAt (extDeriv (canonical w.form)) (radiusAt z 0) := by
      rw [he]
      exact (IntervalPrimitive.smooth_d (smooth_canonical w hz)).continuousAt
    have hlim := eq_at_zero_of_pos (f := fun r ↦ extDeriv (canonical w.form) (radiusAt z r)) (v := 0)
      (hs.comp (f := radiusAt z) (by unfold radiusAt; fun_prop))
      (fun r hr ↦ closed_canonical_pos w (z := radiusAt z r) hz.1 hr hz.2.2)
    simpa only [he] using hlim
  · exact closed_canonical_pos w hz.1 h hz.2.2

variable {p : SmoothLoop}

def difference (u v : Propagator p) : ThreeForm PolarChart := canonical u.form - canonical v.form

theorem smooth_difference (u v : Propagator p) {z : PolarChart} (hz : Valid z) :
    ContDiffAt ℝ ∞ (difference u v) z := (smooth_canonical u hz).sub (smooth_canonical v hz)

theorem closed_difference (u v : Propagator p) {z : PolarChart} (hz : Valid z) :
    extDeriv (difference u v) z = 0 := by
  rw [difference,IntervalPrimitive.extDeriv_sub ((smooth_canonical u hz).differentiableAt (by simp))
    ((smooth_canonical v hz).differentiableAt (by simp)),closed_canonical u hz,closed_canonical v hz,sub_zero]

def bound (u v : Propagator p) : ℝ := max u.exterior.choose v.exterior.choose

theorem one_lt_bound (u v : Propagator p) : 1 < bound u v :=
  lt_of_lt_of_le u.exterior.choose_spec.1 (le_max_left ..)

theorem difference_exterior (u v : Propagator p) {z : PolarChart} (hz : Valid z) (hr : 0 < z.2.2.1)
    (hfar : bound u v < ExteriorModel.extent (realizedPair z)) : difference u v z = 0 := by
  change canonical u.form z - canonical v.form z = 0
  apply sub_eq_zero.mpr
  rw [canonical_eq_interior_pull _ hr hz.2.2, canonical_eq_interior_pull _ hr hz.2.2]
  have hd := realizedPair_distinct hr hz.2.2
  have hu := u.exterior.choose_spec.2 _ hz.1 hd (lt_of_le_of_lt (le_max_left ..) hfar)
  have hv := v.exterior.choose_spec.2 _ hz.1 hd (lt_of_le_of_lt (le_max_right ..) hfar)
  exact congrArg (fun w : PairChart [⋀^Fin 3]→L[ℝ] ℝ ↦ w.compContinuousLinearMap (fderiv ℝ realizedPair z))
    (hu.trans hv.symm)

theorem difference_support (u v : Propagator p) {z : PolarChart} (hz : Valid z) (hx : bound u v < ‖z.2.1‖) :
    difference u v z = 0 := by
  have he (r : ℝ) (hr : 0 < r) : difference u v (radiusAt z r) = 0 :=
    difference_exterior u v ⟨hz.1,hr.le,hz.2.2⟩ hr (lt_of_lt_of_le hx (le_max_left ..))
  rcases hz.2.1.eq_or_lt with h | h
  · have h0 : radiusAt z 0 = z := (congrArg (radiusAt z) h).trans rfl
    have hs : ContinuousAt (difference u v) (radiusAt z 0) := by rw [h0]; exact (smooth_difference u v hz).continuousAt
    have hlim := eq_at_zero_of_pos (f := fun r ↦ difference u v (radiusAt z r))
      (hs.comp (f := radiusAt z) (by unfold radiusAt; fun_prop)) he
    simpa only [h0] using hlim
  · exact he _ h

theorem difference_large_radius (u v : Propagator p) {z : PolarChart} (hz : Valid z)
    (hr : 2*bound u v < z.2.2.1) : difference u v z = 0 := by
  have hb := one_lt_bound u v
  have hp : 0 < z.2.2.1 := by linarith
  apply difference_exterior u v hz hp
  change bound u v < max ‖z.2.1‖ ‖z.2.1+z.2.2.1 • normalize z.2.2.2‖
  have h := norm_sub_le (z.2.1+z.2.2.1 • normalize z.2.2.2) z.2.1
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hp,norm_normalize hz.2.2,mul_one] at h
  by_contra! h'
  rw [max_le_iff] at h'
  linarith [h'.1,h'.2]

def collision (z : PairChart) : PolarChart := (z.1,z.2.1,0,z.2.2)
theorem smooth_collision : ContDiff ℝ ∞ collision := by unfold collision; fun_prop

theorem difference_collision (u v : Propagator p) {z : PairChart} (hq : z.1 ∈ square) (hu : z.2.2 ≠ 0) :
    Prism.pull collision (difference u v) z = 0 := by
  rw [difference,IntervalPrimitive.pull_sub]
  change pull collision (canonical u.form) z - pull collision (canonical v.form) z = 0
  apply sub_eq_zero.mpr
  have h (w : Propagator p) : pull collision (canonical w.form) z =
      pull (fun y : PairChart ↦ p.frame (y.1,y.2.1) y.2.2) DiskAngular.normalizedAngular z := by
    unfold canonical
    rw [AngularPullback.pull_comp _ (smooth_collision.differentiable (by simp) z)
      ((smooth_normalizePolar (z := collision z) hu).differentiableAt (by simp))]
    exact w.collision z hq hu
  exact (h u).trans (h v).symm

abbrev SidePolar := ℝ × E × ℝ × E
def polarSide (i : Fin 4) (z : SidePolar) : PolarChart := (ExteriorModel.sideCurve i z.1,z.2)
def realizedSide (z : SidePolar) : ℝ × E × E := (z.1,z.2.1,z.2.1+z.2.2.1 • normalize z.2.2.2)

theorem smooth_polarSide (i : Fin 4) : ContDiff ℝ ∞ (polarSide i) := by
  fin_cases i <;> unfold polarSide ExteriorModel.sideCurve <;> dsimp <;> fun_prop

theorem side_mem (i : Fin 4) {t : ℝ} (ht : t ∈ Icc 0 1) : ExteriorModel.sideCurve i t ∈ square := by
  fin_cases i
  · exact ⟨show (0:ℝ) ∈ Icc 0 1 by simp,ht⟩
  · exact ⟨show (1:ℝ) ∈ Icc 0 1 by simp,ht⟩
  · exact ⟨ht,show (0:ℝ) ∈ Icc 0 1 by simp⟩
  · exact ⟨ht,show (1:ℝ) ∈ Icc 0 1 by simp⟩

theorem smooth_realizedSide {z : SidePolar} (hu : z.2.2.2 ≠ 0) : ContDiffAt ℝ ∞ realizedSide z := by
  have hn := (AngularPullback.smooth_normalize hu).comp z (f := fun w : SidePolar ↦ w.2.2.2) (by fun_prop)
  change ContDiffAt ℝ ∞ (fun w : SidePolar ↦ (w.1,w.2.1,w.2.1+w.2.2.1 • normalize w.2.2.2)) z
  fun_prop

theorem given_side (w : Propagator p) (i : Fin 4) :
    SideTrace w.form (ExteriorModel.sideCurve i) (ExteriorModel.sideMotion p i) := by
  fin_cases i
  · exact w.bottom
  · exact w.top
  · exact w.left
  · exact w.right

theorem difference_side_pos (u v : Propagator p) (i : Fin 4) {z : SidePolar} (ht : z.1 ∈ Icc 0 1)
    (hr : 0 < z.2.2.1) (hu : z.2.2.2 ≠ 0) : Prism.pull (polarSide i) (difference u v) z = 0 := by
  rw [difference,IntervalPrimitive.pull_sub]
  change pull (polarSide i) (canonical u.form) z - pull (polarSide i) (canonical v.form) z = 0
  apply sub_eq_zero.mpr
  have h (w : Propagator p) : pull (polarSide i) (canonical w.form) z =
      pull realizedSide (pull (PairFormRegion.side i) (interior w.form)) z := by
    have h' := congrArg (fun A : PolarChart [⋀^Fin 3]→L[ℝ] ℝ ↦ A.compContinuousLinearMap
      (fderiv ℝ (polarSide i) z)) (canonical_eq_interior_pull w.form (z := polarSide i z) hr hu)
    refine h'.trans ?_
    change pull (polarSide i) (pull realizedPair (interior w.form)) z = _
    rw [AngularPullback.pull_comp _ ((smooth_polarSide i).differentiable (by simp) z)
      ((smooth_realizedPair (z := polarSide i z) hu).differentiableAt (by simp)),
      AngularPullback.pull_comp _ ((smooth_realizedSide hu).differentiableAt (by simp)) ((PairPrimitives.smooth_side i).differentiable (by simp) _)]
    rfl
  rw [h u,h v]
  have hd := realizedPair_distinct (z := polarSide i z) hr hu
  have he := (given_side u i (realizedSide z) ht hd).trans (given_side v i (realizedSide z) ht hd).symm
  exact congrArg (fun A : (ℝ × E × E) [⋀^Fin 3]→L[ℝ] ℝ ↦ A.compContinuousLinearMap (fderiv ℝ realizedSide z)) he

theorem difference_side (u v : Propagator p) (i : Fin 4) {z : SidePolar} (ht : z.1 ∈ Icc 0 1)
    (hr : 0 ≤ z.2.2.1) (hu : z.2.2.2 ≠ 0) : Prism.pull (polarSide i) (difference u v) z = 0 := by
  rcases hr.eq_or_lt with h | h
  · let line (r : ℝ) : SidePolar := (z.1,z.2.1,r,z.2.2.2)
    have he : line 0 = z := (congrArg line h).trans rfl
    have hs : ContDiffAt ℝ ∞ (Prism.pull (polarSide i) (difference u v)) (line 0) := by
      rw [he]
      exact Prism.smooth_pull (smooth_polarSide i).contDiffAt (smooth_difference u v ⟨side_mem i ht,hr,hu⟩)
    have hl := eq_at_zero_of_pos (f := fun r ↦ Prism.pull (polarSide i) (difference u v) (line r))
      (hs.continuousAt.comp (f := line) (by dsimp [line]; fun_prop))
      (fun r hpos ↦ difference_side_pos u v i (z := line r) ht hpos hu)
    simpa only [he] using hl
  · exact difference_side_pos u v i ht h hu

end

end Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.CanonicalPolar
