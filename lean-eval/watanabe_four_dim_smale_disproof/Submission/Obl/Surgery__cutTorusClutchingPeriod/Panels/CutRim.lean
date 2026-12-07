import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CutCap
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.PolarTransport

/- Adapted from this LOT tree, o003, x0014 at dbe9e41, CutRim.lean. -/

/-! # The supported difference of the two forms on the rim of the cap -/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CutRim

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Set Filter Topology NormedSpace
open Submission.Lib Submission.Lib.TetrahedronIntegral Submission.Lib.TetrahedronTorus
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
open Submission.Obl.Configuration__existsClutchingPropagator (pull_eq_of_value)
open scoped ContDiff Manifold

noncomputable section

def polarAt (s : ℝ) (z : PolarChart) : PolarChart := ((s,z.1.2),z.2)
def pairAt (s : ℝ) (z : PairChart) : PairChart := ((s,z.1.2),z.2)

theorem smooth_polarAt (s : ℝ) : ContDiff ℝ ∞ (polarAt s) := by unfold polarAt; fun_prop
theorem smooth_pairAt (s : ℝ) : ContDiff ℝ ∞ (pairAt s) := by unfold pairAt; fun_prop

theorem valid_at {s : ℝ} (hs : s ∈ Icc 0 1) {z : PolarChart} (hz : CanonicalPolar.Valid z) :
    CanonicalPolar.Valid (polarAt s z) := ⟨⟨hs,hz.1.2⟩,hz.2⟩

def trace (s : ℝ) (a : ThreeForm PolarChart) := pull (polarAt s) (CanonicalPolar.canonical a)

theorem regular_trace {a : ThreeForm PolarChart} (ha : CutPolar.SmoothClosed a) {s : ℝ}
    (hs : s ∈ Icc 0 1) {z : PolarChart} (hz : CanonicalPolar.Valid z) :
    ContDiffAt ℝ ∞ (trace s a) z ∧ extDeriv (trace s a) z = 0 := by
  have h := valid_at hs hz
  have hreg := CutPolar.smooth_canonical_of ha h
  exact ⟨Prism.smooth_pull (smooth_polarAt s).contDiffAt hreg, by
    change extDeriv (Prism.pull (polarAt s) (CanonicalPolar.canonical a)) z = 0
    rw [Prism.extDeriv_pull (smooth_polarAt s).contDiffAt hreg]
    exact Prism.pull_eq_zero (CutPolar.closed_canonical_of ha h)⟩

variable {T : CutTorus}

def difference (H : CutCap.Filling T) : ThreeForm PolarChart := trace 0 T.form - trace 1 (CutCap.form H)

theorem regular (H : CutCap.Filling T) {z : PolarChart} (hz : CanonicalPolar.Valid z) :
    ContDiffAt ℝ ∞ (difference H) z ∧ extDeriv (difference H) z = 0 := by
  have hu : CutPolar.SmoothClosed T.form := ⟨T.smooth,T.closed⟩
  have hv : CutPolar.SmoothClosed (CutCap.form H) :=
    ⟨fun _ hq _ hn ↦ CutCap.smooth_form H hq.2 (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)),
      fun _ hq hd ↦ CutCap.closed_interior H hq.2 hd⟩
  obtain ⟨hs,hd⟩ := regular_trace hu (s := 0) (by simp) hz
  obtain ⟨hs',hd'⟩ := regular_trace hv (s := 1) (by simp) hz
  refine ⟨hs.sub hs',?_⟩
  rw [difference,IntervalPrimitive.extDeriv_sub (hs.differentiableAt (by simp)) (hs'.differentiableAt (by simp)),
    hd,hd',sub_zero]

theorem trace_positive (s : ℝ) (a : ThreeForm PolarChart) {z : PolarChart} (hr : 0 < z.2.2.1)
    (hu : z.2.2.2 ≠ 0) : trace s a z =
      pull CanonicalPolar.realizedPair (pull (pairAt s) (interior a)) z := by
  change pull (polarAt s) (CanonicalPolar.canonical a) z = _
  refine (pull_eq_of_value (polarAt s) (x := z)
    (CanonicalPolar.canonical_eq_interior_pull a (z := polarAt s z) hr hu)).trans ?_
  rw [AngularPullback.pull_comp _ ((smooth_polarAt s).differentiable (by simp) _)
    ((CanonicalPolar.smooth_realizedPair (z := polarAt s z) hu).differentiableAt (by simp)),
    AngularPullback.pull_comp _ ((CanonicalPolar.smooth_realizedPair hu).differentiableAt (by simp))
    ((smooth_pairAt s).differentiable (by simp) _)]
  rfl

theorem trace_pair (s : ℝ) (a : ThreeForm PolarChart) {z : PairChart} (hd : z.2.1 ≠ z.2.2) :
    interior (trace s a) z = pull (pairAt s) (interior a) z := by
  have hc := (LocalPropagator.smooth_polarCoords hd).differentiableAt (by simp)
  change pull LocalPropagator.polarCoords (pull (polarAt s) (CanonicalPolar.canonical a)) z = _
  rw [AngularPullback.pull_comp _ hc ((smooth_polarAt s).differentiable (by simp) _)]
  have h := pull_eq_of_value (pairAt s) (x := z)
    (CanonicalPolar.interior_canonical a (z := pairAt s z) hd)
  refine Eq.trans ?_ h
  exact (AngularPullback.pull_comp _ ((smooth_pairAt s).differentiable (by simp) z)
    ((LocalPropagator.smooth_polarCoords (z := pairAt s z) hd).differentiableAt (by simp))).symm

def bound (T : CutTorus) : ℝ := max T.exterior.choose 14

theorem one_lt_bound (T : CutTorus) : 1 < bound T :=
  T.exterior.choose_spec.1.trans_le (le_max_left ..)

theorem smooth_exteriorChord (T : CutTorus) : ContDiff ℝ ∞ (exteriorChord T.clutch) := by
  have hx := T.smooth_clutch.comp (f := fun z : PairChart ↦ (z.1.2,z.2.1)) (by fun_prop)
  have hy := T.smooth_clutch.comp (f := fun z : PairChart ↦ (z.1.2,z.2.2)) (by fun_prop)
  unfold exteriorChord
  change ContDiff ℝ ∞ (fun z : PairChart ↦
    (z.2.2 + z.1.1 • (((fun q : ℝ × E ↦ T.clutch q.1 q.2) ∘ fun v : PairChart ↦ (v.1.2,v.2.2)) z - z.2.2)) -
    (z.2.1 + z.1.1 • (((fun q : ℝ × E ↦ T.clutch q.1 q.2) ∘ fun v : PairChart ↦ (v.1.2,v.2.1)) z - z.2.1)))
  fun_prop

theorem pair_far (H : CutCap.Filling T) {z : PairChart} (ht : z.1.2 ∈ Icc 0 1) (hd : z.2.1 ≠ z.2.2)
    (he : bound T < ExteriorModel.extent z) : pull (pairAt 0) (interior T.form) z =
    pull (pairAt 1) (interior (CutCap.form H)) z := by
  have hu := T.exterior.choose_spec.2 (pairAt 0 z) ⟨by simp [pairAt],ht⟩ hd
    (lt_of_le_of_lt (le_max_left ..) he)
  have hv := CutCap.exterior H (z := pairAt 1 z) ht hd (lt_of_le_of_lt (le_max_right ..) he)
  rw [pull_eq_of_value (pairAt 0) (x := z) hu, pull_eq_of_value (pairAt 1) (x := z) hv,
    AngularPullback.pull_comp _ ((smooth_pairAt 0).differentiable (by simp) _) ((smooth_exteriorChord T).differentiable (by simp) _),
    AngularPullback.pull_comp _ ((smooth_pairAt 1).differentiable (by simp) _) (by fun_prop)]
  have hj : exteriorChord T.clutch ∘ pairAt 0 = (fun w : PairChart ↦ w.2.2-w.2.1) ∘ pairAt 1 := by
    funext w; simp [exteriorChord,pairAt]
  rw [hj]

theorem exterior (H : CutCap.Filling T) {z : PolarChart} (hz : CanonicalPolar.Valid z) (hr : 0 < z.2.2.1)
    (he : bound T < ExteriorModel.extent (CanonicalPolar.realizedPair z)) : difference H z = 0 := by
  change trace 0 T.form z - trace 1 (CutCap.form H) z = 0
  rw [trace_positive _ _ hr hz.2.2,trace_positive _ _ hr hz.2.2]
  exact sub_eq_zero.mpr (pull_eq_of_value CanonicalPolar.realizedPair (x := z)
    (pair_far H (z := CanonicalPolar.realizedPair z) hz.1.2 (CanonicalPolar.realizedPair_distinct hr hz.2.2) he))

theorem support (H : CutCap.Filling T) {z : PolarChart} (hz : CanonicalPolar.Valid z) (he : bound T < ‖z.2.1‖) :
    difference H z = 0 := by
  have he' (r : ℝ) (hr : 0 < r) : difference H (CanonicalPolar.radiusAt z r) = 0 :=
    exterior H ⟨hz.1,hr.le,hz.2.2⟩ hr (he.trans_le (le_max_left ..))
  rcases hz.2.1.eq_or_lt with h | h
  · have h0 : CanonicalPolar.radiusAt z 0 = z := (congrArg (CanonicalPolar.radiusAt z) h).trans rfl
    have hc : ContinuousAt (difference H) (CanonicalPolar.radiusAt z 0) := by
      rw [h0]
      exact (regular H hz).1.continuousAt
    have hlim := CanonicalPolar.eq_at_zero_of_pos (f := fun r ↦ difference H (CanonicalPolar.radiusAt z r))
      (hc.comp (f := CanonicalPolar.radiusAt z) (by unfold CanonicalPolar.radiusAt; fun_prop)) he'
    simpa only [h0] using hlim
  · exact he' _ h

theorem large_radius (H : CutCap.Filling T) {z : PolarChart} (hz : CanonicalPolar.Valid z)
    (hr : 2*bound T < z.2.2.1) : difference H z = 0 := by
  have hb := one_lt_bound T
  have hp : 0 < z.2.2.1 := by linarith
  apply exterior H hz hp
  change bound T < max ‖z.2.1‖ ‖z.2.1+z.2.2.1 • normalize z.2.2.2‖
  have h := norm_sub_le (z.2.1+z.2.2.1 • normalize z.2.2.2) z.2.1
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hp,norm_normalize hz.2.2,mul_one] at h
  by_contra! h'
  rw [max_le_iff] at h'
  linarith [h'.1,h'.2]


theorem trace_collision (s : ℝ) (a : ThreeForm PolarChart) {z : PairChart} (hu : z.2.2 ≠ 0) :
    pull CanonicalPolar.collision (trace s a) z =
    pull (pairAt s) (pull FamilyCollision.normalizedCollision a) z := by
  unfold trace CanonicalPolar.canonical
  rw [AngularPullback.pull_comp _ (CanonicalPolar.smooth_collision.differentiable (by simp) _)
    ((smooth_polarAt s).differentiable (by simp) _),
    AngularPullback.pull_comp _ (((smooth_polarAt s).comp CanonicalPolar.smooth_collision).differentiable (by simp) _)
    ((CanonicalPolar.smooth_normalizePolar (z := polarAt s (CanonicalPolar.collision z)) hu).differentiableAt (by simp)),
    AngularPullback.pull_comp _ ((smooth_pairAt s).differentiable (by simp) z)
    ((FamilyCollision.smooth_normalizedCollision (z := pairAt s z) hu).differentiableAt (by simp))]
  rfl

theorem collision (H : CutCap.Filling T) {z : PairChart} (hq : z.1 ∈ square) (hu : z.2.2 ≠ 0) :
    pull CanonicalPolar.collision (difference H) z = 0 := by
  change Prism.pull CanonicalPolar.collision (trace 0 T.form - trace 1 (CutCap.form H)) z = 0
  rw [IntervalPrimitive.pull_sub]
  apply sub_eq_zero.mpr
  change pull CanonicalPolar.collision (trace 0 T.form) z = pull CanonicalPolar.collision (trace 1 (CutCap.form H)) z
  rw [trace_collision _ _ hu,trace_collision _ _ hu]
  let f (w : PairChart) := T.frame (w.1,w.2.1) w.2.2
  let g (w : PairChart) := CutCap.capFrame H (w.1,w.2.1) w.2.2
  have hf : ContDiff ℝ ∞ f :=
    (T.smooth_frame.comp (f := fun w : PairChart ↦ (w.1,w.2.1)) (by fun_prop)).clm_apply (by fun_prop)
  have hg : ContDiff ℝ ∞ g :=
    ((CutCap.smooth_capFrame H).comp (f := fun w : PairChart ↦ (w.1,w.2.1)) (by fun_prop)).clm_apply (by fun_prop)
  have h₀ : pull FamilyCollision.normalizedCollision T.form (pairAt 0 z) =
      pull f DiskAngular.normalizedAngular (pairAt 0 z) := T.collision _ ⟨by simp [pairAt],hq.2⟩ hu
  have h₁ : pull FamilyCollision.normalizedCollision (CutCap.form H) (pairAt 1 z) =
      pull g DiskAngular.normalizedAngular (pairAt 1 z) := CutCap.collision H (z := pairAt 1 z) hq.2 hu
  rw [pull_eq_of_value (pairAt 0) h₀,pull_eq_of_value (pairAt 1) h₁,
    AngularPullback.pull_comp _ ((smooth_pairAt 0).differentiable (by simp) _) (hf.differentiable (by simp) _),
    AngularPullback.pull_comp _ ((smooth_pairAt 1).differentiable (by simp) _) (hg.differentiable (by simp) _)]
  have he : f ∘ pairAt 0 = g ∘ pairAt 1 := by
    funext w
    simp [f,g,pairAt,CutCap.capFrame,CutCap.delay_rim (s := 1) (by norm_num),H.rim]
  rw [he]

def supported (H : CutCap.Filling T) : CapTransport.SupportedForm where
  value := difference H
  bound := bound T
  one_lt_bound := one_lt_bound T
  smooth := fun hz ↦ (regular H hz).1
  closed := fun hz ↦ (regular H hz).2
  support := support H
  large_radius := large_radius H
  collision := collision H

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem pull_periodic (f : X → Y) (v : X) (w : Y) (hf : ∀ x, f (x+v) = f x+w)
    {k : ℕ} (a : Prism.Form Y k) (ha : ∀ y, a (y+w) = a y) (x : X) :
    Prism.pull f a (x+v) = Prism.pull f a x := by
  have he : (fun x ↦ f (x+v)) = fun x ↦ f x + w := funext hf
  have hD : fderiv ℝ f (x+v) = fderiv ℝ f x := by
    rw [← fderiv_comp_add_right (f := f) (x := x) v,he,fderiv_add_const]
  simp only [Prism.pull,hf,ha,hD]

theorem trace_periodic (s : ℝ) (a : ThreeForm PolarChart)
    (ha : ∀ z, a (z+CutCap.periodVector) = a z) (z : PolarChart) :
    trace s a (z+CutCap.periodVector) = trace s a z := by
  apply pull_periodic (polarAt s) _ CutCap.periodVector (fun w ↦ ?_)
  · apply pull_periodic CanonicalPolar.normalizePolar _ CutCap.periodVector (fun w ↦ ?_) a ha
    simp [CanonicalPolar.normalizePolar,CutCap.periodVector]
  · simp [polarAt,CutCap.periodVector]

theorem periodic (H : CutCap.Filling T) (z : PolarChart) :
    difference H (z+CutCap.periodVector) = difference H z := by
  have hp (w : PolarChart) : T.form (w+CutCap.periodVector) = T.form w := by
    change T.form ((w.1.1+0,w.1.2+1),w.2.1+0,w.2.2.1+0,w.2.2.2+0) = _
    simp only [add_zero]
    exact T.periodic_form w.1.1 w.2.1 w.2.2.1 w.2.2.2 w.1.2
  change trace 0 T.form _ - trace 1 (CutCap.form H) _ = _ - _
  rw [trace_periodic _ _ hp,trace_periodic _ _ (CutCap.form_periodic H)]

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CutRim
