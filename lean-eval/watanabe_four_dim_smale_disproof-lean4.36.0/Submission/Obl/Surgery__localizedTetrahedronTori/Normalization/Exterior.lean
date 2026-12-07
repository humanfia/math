-- Adapted from LOT o069/x0162, 9ead201, Submission/Obl/Surgery__normalizeFramedTorusPeriod/Exterior.lean.
import Submission.Obl.Surgery__localizedTetrahedronTori.Normalization.Family

namespace Submission.Obl.Surgery__localizedTetrahedronTori.Normalization.Exterior

open Submission.Lib TetrahedronIntegral ClutchingCylinder FramedTorusCharts
open Surgery__cutTorusClutchingPeriod.Panels Configuration__tetrahedronIntegralProduct.Comparison
open Configuration__existsClutchingPropagator (pull_eq_of_value)
open Set Function Filter Topology
open scoped ContDiff

noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def old (C : Chart) : Pairs → E := chord C.far ∘ Prod.snd
def target (C : Chart) : Pairs → E := chord (frozen C) ∘ Prod.snd

theorem smooth_chord {f : Base × E → E} (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (chord f) :=
  (h.comp (f := fun z : PairChart ↦ (z.1,z.2.2)) (by fun_prop)).sub
    (h.comp (f := fun z : PairChart ↦ (z.1,z.2.1)) (by fun_prop))
theorem smooth_old (C : Chart) : ContDiff ℝ ∞ (old C) := (smooth_chord C.smooth_far).comp contDiff_snd
theorem smooth_target (C : Chart) : ContDiff ℝ ∞ (target C) := (smooth_chord (smooth_frozen C)).comp contDiff_snd

theorem exists_bound (C : Chart) : ∃ B > (1:ℝ), ∀ q ∈ square, ∀ x : E,
    ‖C.far (q,x)-frozen C (q,x)‖ ≤ B ∧ (‖x‖ ≤ 1 → ‖frozen C (q,x)‖ ≤ B) := by
  have hc : IsCompact (square ×ˢ Metric.closedBall (0:E) 1) :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _)
  obtain ⟨r,hr⟩ := hc.exists_bound_of_continuousOn (C.smooth_far.sub (smooth_frozen C)).continuous.continuousOn
  obtain ⟨s,hs⟩ := hc.exists_bound_of_continuousOn (smooth_frozen C).continuous.continuousOn
  refine ⟨max 2 (max r s),lt_of_lt_of_le (by norm_num) (le_max_left ..),?_⟩
  intro q hq x
  by_cases hx : ‖x‖ ≤ 1
  · have h : (q,x) ∈ square ×ˢ Metric.closedBall (0:E) 1 := ⟨hq,by simpa using hx⟩
    exact ⟨(hr _ h).trans ((le_max_left ..).trans (le_max_right ..)),fun _ ↦ (hs _ h).trans ((le_max_right ..).trans (le_max_right ..))⟩
  · obtain ⟨hf,ho⟩ := frozen_fixed C hq (lt_of_not_ge hx)
    exact ⟨by rw [hf,ho,sub_self,norm_zero]; linarith [le_max_left (2:ℝ) (max r s)],fun hy ↦ (hx hy).elim⟩

def bound (C : Chart) := (exists_bound C).choose
def radius (C : Chart) := 2 * bound C + 1
def weight (C : Chart) (z : Pairs) := Real.smoothTransition (‖target C z‖^2 - radius C ^ 2)
def blend (C : Chart) (u : ℝ) (z : Pairs) := old C z + u • (target C z-old C z)
def moved (C : Chart) (z : Pairs) := blend C (z.1 * weight C z) z
def full (C : Chart) (z : Pairs) := blend C z.1 z

theorem smooth_weight (C : Chart) : ContDiff ℝ ∞ (weight C) :=
  Real.smoothTransition.contDiff.comp (((contDiff_norm_sq ℝ).comp (smooth_target C)).sub contDiff_const)
theorem smooth_blend (C : Chart) {k : Pairs → ℝ} (hk : ContDiff ℝ ∞ k) :
    ContDiff ℝ ∞ (fun z ↦ blend C (k z) z) :=
  (smooth_old C).add (hk.smul ((smooth_target C).sub (smooth_old C)))
theorem smooth_moved (C : Chart) : ContDiff ℝ ∞ (moved C) := smooth_blend C (contDiff_fst.mul (smooth_weight C))
theorem smooth_full (C : Chart) : ContDiff ℝ ∞ (full C) := smooth_blend C contDiff_fst

theorem radius_pos (C : Chart) : 0 < radius C := by
  unfold radius bound; linarith [(exists_bound C).choose_spec.1]

theorem blend_ne (C : Chart) {z : Pairs} (hq : z.2.1 ∈ square) (hr : radius C ≤ ‖target C z‖)
    {u : ℝ} (hu : u ∈ Icc 0 1) : blend C u z ≠ 0 := by
  have hd : ‖target C z-old C z‖ ≤ 2*bound C := by
    have he : target C z-old C z = (C.far (z.2.1,z.2.2.1)-frozen C (z.2.1,z.2.2.1)) -
        (C.far (z.2.1,z.2.2.2)-frozen C (z.2.1,z.2.2.2)) := by unfold target old chord; dsimp; abel
    rw [he]
    unfold bound
    exact (norm_sub_le _ _).trans (by linarith [((exists_bound C).choose_spec.2 _ hq z.2.2.1).1,
      ((exists_bound C).choose_spec.2 _ hq z.2.2.2).1])
  intro hz
  have eqv : target C z = (1-u) • (target C z-old C z) := by
    rw [sub_smul,one_smul]
    unfold blend at hz
    rw [show u • (target C z-old C z) = -old C z from eq_neg_of_add_eq_zero_right hz]
    abel
  have hn := congrArg norm eqv
  rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hu.2)] at hn
  have hb := mul_le_of_le_one_left (norm_nonneg (target C z-old C z)) (sub_le_self 1 hu.1)
  change 2*bound C+1 ≤ _ at hr
  linarith

def pair (C : Chart) : ThreeForm Pairs := ang (moved C) - ang (old C)
def form (C : Chart) : ThreeForm Polars := pull realize (pair C)

theorem regular_pair (C : Chart) {z : Pairs} (ha : z.1 ∈ Icc 0 1) (hq : z.2.1 ∈ square) :
    FamilyInterpolation.Regular (pair C) z := by
  by_cases h : ‖target C z‖ < radius C
  · apply FamilyInterpolation.regular_of_zero
    have he : moved C =ᶠ[𝓝 z] old C := by
      filter_upwards [(smooth_target C).continuous.norm.continuousAt.eventually_lt_const h] with w hw
      have hw' : weight C w = 0 := Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg (target C w)])
      simp [moved,blend,hw']
    filter_upwards [FamilyInterpolation.angular_congr he] with w hw using sub_eq_zero.mpr hw
  have hu : z.1 * weight C z ∈ Icc 0 1 := ⟨mul_nonneg ha.1 (Real.smoothTransition.nonneg _),
    (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) ha.2).trans (Real.smoothTransition.le_one _)⟩
  have hn := blend_ne C hq (le_of_not_gt h) hu
  have hn₀ : old C z ≠ 0 := by simpa [blend] using blend_ne C hq (le_of_not_gt h) (by simp : (0:ℝ) ∈ Icc 0 1)
  exact (FamilyInterpolation.regular_angular (smooth_moved C).contDiffAt hn).diff
    (FamilyInterpolation.regular_angular (smooth_old C).contDiffAt hn₀)

theorem on_pair (C : Chart) {z : Pairs} (hd : Good z) : pairForm (form C) z = pair C z := by
  change pull CylinderExchange.coordinates (pull realize _) z = _
  rw [pull_comp_at _ ((CylinderExchange.smooth_coords hd).differentiableAt (by simp)) (smooth_realize.differentiable (by simp) _),
    realize_coords,Configuration__existsClutchingPropagator.pull_id]

theorem test (C : Chart) {f : X → Pairs} {x : X} (hf : DifferentiableAt ℝ f x) (hd : Good (f x)) :
    pull f (pairForm (form C)) x = ang (moved C ∘ f) x - ang (old C ∘ f) x := by
  rw [pull_eq_of_value f (on_pair C hd),pair,pull_diff,Pi.sub_apply,test_ang _ hf (smooth_moved C),test_ang _ hf (smooth_old C)]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem moved_natural (C : Chart) {f g : X → Pairs}
    (ht : ∀ x, (f x).1 = (g x).1) (ho : old C ∘ f = old C ∘ g) (he : target C ∘ f = target C ∘ g) :
    moved C ∘ f = moved C ∘ g := by
  funext x
  simp only [comp_apply,moved,blend,weight,ht,show old C (f x) = old C (g x) from congrFun ho x,
    show target C (f x) = target C (g x) from congrFun he x]

theorem laws (C : Chart) : Laws C (form C) := by
  apply Laws.ofPolar
  · intro z
    have hp (w : Polars) : old C (realize (tShift w)) = old C (realize w) := by
      unfold old chord realize Surgery__cutTorusClutchingPeriod.ExteriorChord.toPair tShift; dsimp
      exact congrArg₂ (· - ·) (C.periodic_far _ _ _) (C.periodic_far _ _ _)
    have hq (w : Polars) : target C (realize (tShift w)) = target C (realize w) := by
      unfold target chord frozen realize Surgery__cutTorusClutchingPeriod.ExteriorChord.toPair tShift; dsimp
      rw [C.periodic_clutch]
    have hm := moved_natural C (f := realize ∘ tShift) (g := realize) (fun _ ↦ rfl) (funext hp) (funext hq)
    have eqf : form C = ang (moved C ∘ realize) - ang (old C ∘ realize) := by
      unfold form pair
      rw [pull_diff]
      exact congrArg₂ (· - ·) (funext fun _ ↦ test_ang _ (smooth_realize.differentiable (by simp) _) (smooth_moved C))
        (funext fun _ ↦ test_ang _ (smooth_realize.differentiable (by simp) _) (smooth_old C))
    rw [eqf,Pi.sub_apply,Pi.sub_apply]
    exact congrArg₂ (· - ·) (periodic_pull (moved C ∘ realize) (fun w ↦ congrFun hm w) DiskAngular.normalizedAngular z)
      (periodic_pull (old C ∘ realize) hp DiskAngular.normalizedAngular z)
  · intro z hd
    have ho : old C ∘ sFace 1 = old C ∘ seamRight C := by
      funext w
      change C.far ((1,_),_) - C.far ((1,_),_) = _
      rw [C.far_seam,C.far_seam]
      rfl
    have he : target C ∘ sFace 1 = target C ∘ seamRight C := by
      funext w
      simp [target,chord,frozen,sFace,seamRight,seamMap,pairMap,liftBase,Face.base]
    rw [test C ((smooth_sFace 1).differentiable (by simp) _) hd,
      test C ((smooth_seamRight C).differentiable (by simp) _) ((C.clutch _).injective.ne hd),
      moved_natural C (f := sFace 1) (g := seamRight C) (fun _ ↦ rfl) ho he,ho]
  · intro z ha hq _ _
    exact (regular_pair C (z := realize z) ha hq).pullback smooth_realize.contDiffAt
  · intro z _ _ hd
    have hm : moved C ∘ flip = fun w ↦ -(moved C w) := by
      funext w
      have ho : old C (flip w) = -old C w := neg_sub _ _ |>.symm
      have he : target C (flip w) = -target C w := neg_sub _ _ |>.symm
      simp only [comp_apply,moved,blend,weight,ho,he,norm_neg]
      change -_ + (w.1 * _) • _ = _
      module
    have ho : old C ∘ flip = fun w ↦ -(old C w) := funext fun _ ↦ (neg_sub _ _).symm
    change pull flip _ z = _
    rw [test C (CylinderExchange.smooth_exchangePair.differentiable (by simp) _) hd.symm,on_pair C hd,hm,ho,ang_neg,ang_neg]
    rfl

theorem collision (C : Chart) {z : Pairs} (hu : z.2.2.2 ≠ 0) :
    pull CylinderExchange.collisionMap (form C) z = 0 := by
  rw [form,pull_comp_at _ ((FamilyDirections.smooth_collisionMap hu).differentiableAt (by simp))
    (smooth_realize.differentiable (by simp) _),realize_collision,pair,pull_diff,Pi.sub_apply,
    test_ang _ (show DifferentiableAt ℝ diag z by unfold diag; fun_prop) (smooth_moved C),
    test_ang _ (show DifferentiableAt ℝ diag z by unfold diag; fun_prop) (smooth_old C)]
  have eqv : moved C ∘ diag = old C ∘ diag := by funext w; simp [moved,blend,target,old,diag,chord]
  rw [eqv,sub_self]

theorem start (C : Chart) {z : PairChart} (hd : z.2.1 ≠ z.2.2) :
    pull (endMap 0) (pairForm (form C)) z = 0 := by
  rw [test C (f := endMap 0) ((differentiableAt_const _).prodMk differentiableAt_id) hd]
  have eqv : moved C ∘ endMap 0 = old C ∘ endMap 0 := by funext w; simp [moved,blend,endMap]
  rw [eqv,sub_self]

end
end Submission.Obl.Surgery__localizedTetrahedronTori.Normalization.Exterior
