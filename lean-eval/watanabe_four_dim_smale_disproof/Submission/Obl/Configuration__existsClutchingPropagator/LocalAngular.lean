import Submission.Lib.TetrahedronIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
-- Adapted from o005, x0016, 0161bf8, Submission/Lib/ClutchingAngular.lean.
# The local angular propagator for a framed clutching loop

In midpoint coordinates, apply the frame times the inverse derivative to the
mean derivative along the scaled chord. The pullback of the normalized angular
form is smooth on the finite collision chart, is closed on the pair interior,
and satisfies the symmetry, collision and four side prescriptions of
`TetrahedronIntegral.Propagator`.

Adapted from: here:o005
-/

namespace Submission.Obl.Configuration__existsClutchingPropagator

open Submission.Lib FixedDisk TetrahedronIntegral NormedSpace MeasureTheory Set Filter
open scoped ContDiff Manifold Topology unitInterval

noncomputable section

section Secant

variable {n : ℕ}

theorem eval_contDiff (g : Space n) : ContDiff ℝ ∞ (eval g) :=
  contDiff_id.add g.val.contDiff

theorem eval_injective (g : Space n) : Function.Injective (eval g) := by
  obtain ⟨e, he⟩ := g.property
  exact (funext he : (e : V n → V n) = eval g) ▸ e.injective

theorem derivative_invertible (g : Space n) (c : V n) :
    (fderiv ℝ (eval g) c).IsInvertible := by
  obtain ⟨e, he⟩ := g.property
  rw [← (funext he : (e : V n → V n) = eval g),
    ← show mfderiv 𝓘(ℝ, V n) 𝓘(ℝ, V n) e c = fderiv ℝ e c from mfderiv_eq_fderiv]
  exact e.isInvertible_mfderiv (by simp)

/-- The average derivative along a chord, evaluated on the oriented unit
direction. The formula uses no division by the radius. -/
def chordDerivative (f : V n → V n) (c : V n) (r : ℝ) (u : V n) : V n :=
  ∫ t in (0 : ℝ)..1, fderiv ℝ f (c + ((2 * t - 1) * r) • u) u

abbrev secant (g : Space n) := chordDerivative (eval g)

theorem secant_zero (g : Space n) (c u : V n) :
    secant g c 0 u = fderiv ℝ (eval g) c u := by simp [secant, chordDerivative]

theorem smul_secant (g : Space n) (c : V n) (r : ℝ) (u : V n) :
    (2 * r) • secant g c r u = eval g (c + r • u) - eval g (c - r • u) := by
  let line (t : ℝ) := c + ((2 * t - 1) * r) • u
  have dline (t : ℝ) : HasDerivAt line ((2 * r) • u) t := by
    have ht := ((((hasDerivAt_id t).const_mul 2).sub_const 1).mul_const r).smul_const u
    simpa [line] using ht.const_add c
  have hc : Continuous fun t : ℝ ↦ fderiv ℝ (eval g) (line t) ((2 * r) • u) := by
    apply Continuous.clm_apply _ continuous_const
    apply (eval_contDiff g).continuous_fderiv (by simp) |>.comp
    dsimp [line]
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := (eval g) ∘ line) (fun t _ ↦
      ((eval_contDiff g).differentiable (by simp) (line t)).hasFDerivAt.comp_hasDerivAt t (dline t))
    (hc.intervalIntegrable _ _)
  norm_num [line, secant, chordDerivative, ← intervalIntegral.integral_smul, sub_eq_add_neg] at h ⊢
  exact h

theorem secant_ne_zero (g : Space n) (c : V n) (r : ℝ) (u : V n) (hu : u ≠ 0) :
    secant g c r u ≠ 0 := by
  by_cases hr : r = 0
  · rw [hr, secant_zero]
    exact fun h ↦ hu ((derivative_invertible g c).injective (h.trans (map_zero _).symm))
  intro h
  have he := smul_secant g c r u
  rw [h, smul_zero, eq_comm, sub_eq_zero] at he
  have hchord := eval_injective g he
  have hzero : (2 * r) • u = 0 := by
    rw [mul_smul, two_smul]
    have := congrArg (· - (c - r • u)) hchord
    convert this using 1 <;> abel
  exact (smul_ne_zero (mul_ne_zero (by norm_num) hr) hu) hzero

theorem secant_reverse (g : Space n) (c : V n) (r : ℝ) (u : V n) :
    secant g c r (-u) = -secant g c r u := by
  by_cases hr : r = 0
  · simp [hr, secant_zero]
  apply smul_right_injective (V n) (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hr)
  dsimp only
  simp only [smul_neg, smul_secant, ← sub_eq_add_neg, sub_neg_eq_add, neg_sub]

section SmoothFamily

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {g : P → Space n} {c u : P → V n} {r : P → ℝ}

/-- For a smooth evaluation family the secant is jointly smooth in
parameters, midpoint, signed radius and direction, including at radius zero. -/
theorem contDiff_chordDerivative {f : P → V n → V n} (hg : ContDiff ℝ ∞ f.uncurry)
    (hc : ContDiff ℝ ∞ c) (hr : ContDiff ℝ ∞ r) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (fun p ↦ chordDerivative (f p) (c p) (r p) (u p)) := by
  let x (q : P × ℝ) := c q.1 + ((2 * q.2 - 1) * r q.1) • u q.1
  have hx : ContDiff ℝ ∞ x := by dsimp [x]; fun_prop
  have h : ContDiff ℝ ∞ (Function.uncurry fun (q : P × ℝ) (y : V n) ↦ f q.1 y) :=
    hg.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  exact (h.fderiv_apply hx (hu.comp contDiff_fst) (by simp)).parametric_intervalIntegral

end SmoothFamily

end Secant

def motionAt (p : SmoothLoop) (t : ℝ) (x : E) := p.motion (t, x)

def motionDerivative (p : SmoothLoop) (t : ℝ) (x : E) := fderiv ℝ (motionAt p t) x

theorem motionAt_eq (p : SmoothLoop) (t : I) :
    motionAt p t = FixedDisk.eval (p.path t).val.1.val := funext (p.motion_eq t)

theorem smooth_motionDerivative (p : SmoothLoop) :
    ContDiff ℝ ∞ (fun z : ℝ × E ↦ motionDerivative p z.1 z.2) := by
  have h : ContDiff ℝ ∞ (Function.uncurry fun (q : ℝ × E) (y : E) ↦ motionAt p q.1 y) :=
    p.smooth_motion.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  exact h.fderiv contDiff_snd (by simp)

theorem frame_outside (p : SmoothLoop) {q : Base} (hq : q ∈ square)
    {x : E} (hx : x ∉ FixedDisk.ball 4) :
    p.frame (q, x) = ContinuousLinearMap.id ℝ E := by
  obtain ⟨r, hr, ho⟩ := p.collar
  change x ∉ Metric.closedBall 0 1 at hx
  have h : 1 < ‖x‖ := by simpa [Metric.mem_closedBall] using hx
  exact (ho q hq x (hr.trans h)).2

theorem frame_injective (p : SmoothLoop) {q : Base} (hq : q ∈ square) (x : E) :
    Function.Injective (p.frame (q, x)) := by
  by_cases hx : x ∈ FixedDisk.ball 4
  · rw [show q = ((⟨q.1, hq.1⟩ : I).val, (⟨q.2, hq.2⟩ : I).val) from rfl,
      ← show ((⟨x, hx⟩ : FixedDisk.ball 4).val) = x from rfl, p.frame_eq]
    exact ((p.path _).val.2 (_, _)).property.1
  · rw [frame_outside p hq hx]
    exact Function.injective_id

theorem frame_bottom (p : SmoothLoop) (t : I) (x : E) :
    p.frame ((0, t), x) = ContinuousLinearMap.id ℝ E := by
  by_cases hx : x ∈ FixedDisk.ball 4
  · exact (p.frame_eq 0 t ⟨x, hx⟩).trans (congrArg Subtype.val ((p.path t).property.1 _))
  · exact frame_outside p ⟨⟨le_rfl, zero_le_one⟩, t.property⟩ hx

theorem motion_closedDisk_exterior (p : SmoothLoop) (t : I) {x : E} (hx : x ∉ FixedDisk.ball 4) :
    motionAt p t =ᶠ[𝓝 x] id := by
  filter_upwards [(FixedDisk.ball 4).isCompact.isClosed.isOpen_compl.mem_nhds hx] with y hy
  rw [motionAt_eq]
  exact add_eq_left.mpr ((p.path t).val.1.val.val.zero_on_compl hy)

theorem frame_top (p : SmoothLoop) (t : I) (x : E) :
    p.frame ((1, t), x) = motionDerivative p t x := by
  by_cases hx : x ∈ FixedDisk.ball 4
  · rw [motionDerivative, motionAt_eq]
    exact (p.frame_eq 1 t ⟨x, hx⟩).trans ((p.path t).property.2.1 _)
  · rw [frame_outside p ⟨⟨zero_le_one, le_rfl⟩, t.property⟩ hx, motionDerivative,
      (motion_closedDisk_exterior p t hx).fderiv_eq, fderiv_id]

theorem frame_at_based_time (p : SmoothLoop) {t : I} (ht : p.path t = FramedDisk.basepoint 4)
    (s : I) (x : E) : p.frame ((s, t), x) = ContinuousLinearMap.id ℝ E := by
  by_cases hx : x ∈ FixedDisk.ball 4
  · have h := p.frame_eq s t ⟨x, hx⟩
    rw [ht] at h
    exact h
  · exact frame_outside p ⟨s.property, t.property⟩ hx

theorem motion_at_based_time (p : SmoothLoop) {t : I} (ht : p.path t = FramedDisk.basepoint 4) :
    motionAt p t = id := by
  rw [motionAt_eq, ht]
  exact funext fun x ↦ add_zero x


/-- The angular argument before radial normalization, in midpoint coordinates. -/
def framedSecant (p : SmoothLoop) (q : Base) (c : E) (h : ℝ) (u : E) : E :=
  p.frame (q, c) ((motionDerivative p q.2 c).inverse
    (chordDerivative (motionAt p q.2) c (q.1 * h) u))

theorem motionDerivative_invertible (p : SmoothLoop) (t : I) (c : E) :
    (motionDerivative p t c).IsInvertible := by
  rw [motionDerivative, motionAt_eq]
  exact derivative_invertible _ _

theorem framedSecant_ne_zero (p : SmoothLoop) {q : Base} (hq : q ∈ square)
    (c : E) (h : ℝ) {u : E} (hu : u ≠ 0) : framedSecant p q c h u ≠ 0 := by
  let t : I := ⟨q.2, hq.2⟩
  have hD := motionDerivative_invertible p t c
  intro he
  have he' := (frame_injective p hq c) (he.trans (p.frame (q, c)).map_zero.symm)
  have hz := hD.inverse_apply_eq.mp he'
  change chordDerivative (motionAt p t) c (q.1 * h) u = _ at hz
  rw [motionAt_eq, map_zero] at hz
  exact secant_ne_zero _ _ _ _ hu hz

theorem framedSecant_collision (p : SmoothLoop) {q : Base} (hq : q ∈ square) (c u : E) :
    framedSecant p q c 0 u = p.frame (q, c) u := by
  let t : I := ⟨q.2, hq.2⟩
  have hD := motionDerivative_invertible p t c
  simp only [framedSecant, mul_zero, chordDerivative, zero_smul, add_zero,
    intervalIntegral.integral_const, sub_zero, one_smul]
  exact congrArg (p.frame (q, c)) (hD.inverse_apply_self u)

theorem framedSecant_bottom (p : SmoothLoop) (t : I) (c : E) (h : ℝ) (u : E) :
    framedSecant p (0, t) c h u = u := by
  simp only [framedSecant, frame_bottom, zero_mul, chordDerivative, mul_zero, zero_smul, add_zero,
    intervalIntegral.integral_const, sub_zero, one_smul, ContinuousLinearMap.id_apply]
  exact (motionDerivative_invertible p t c).inverse_apply_self u

theorem framedSecant_top (p : SmoothLoop) (t : I) (c : E) (h : ℝ) (u : E) :
    framedSecant p (1, t) c h u = chordDerivative (motionAt p t) c h u := by
  simp only [framedSecant, frame_top, one_mul]
  exact (motionDerivative_invertible p t c).self_apply_inverse _

theorem framedSecant_based_time (p : SmoothLoop) {t : I}
    (ht : p.path t = FramedDisk.basepoint 4) (s : I) (c : E) (h : ℝ) (u : E) :
    framedSecant p (s, t) c h u = u := by
  simp [framedSecant, frame_at_based_time p ht, motionDerivative, chordDerivative,
    motion_at_based_time p ht]

theorem framedSecant_reverse (p : SmoothLoop) {q : Base} (hq : q ∈ square) (c : E) (h : ℝ) (u : E) :
    framedSecant p q c h (-u) = -framedSecant p q c h u := by
  let t : I := ⟨q.2, hq.2⟩
  have hm : motionAt p q.2 = _ := motionAt_eq p t
  simp only [framedSecant, hm, secant_reverse, map_neg]

theorem smoothAt_framedSecant {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (p : SmoothLoop) {q : P → Base} {c u : P → E} {h : P → ℝ} {a : P} (ha : q a ∈ square)
    (hq : ContDiff ℝ ∞ q) (hc : ContDiff ℝ ∞ c) (hh : ContDiff ℝ ∞ h) (hu : ContDiff ℝ ∞ u) :
    ContDiffAt ℝ ∞ (fun y ↦ framedSecant p (q y) (c y) (h y) (u y)) a := by
  let t : I := ⟨(q a).2, ha.2⟩
  have hD : ContDiff ℝ ∞ (fun y ↦ motionDerivative p (q y).2 (c y)) :=
    (smooth_motionDerivative p).comp (hq.snd.prodMk hc)
  have hinv : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (motionDerivative p (q a).2 (c a)) :=
    (motionDerivative_invertible p t (c a)).contDiffAt_map_inverse
  have hf : ContDiff ℝ ∞ (Function.uncurry fun (y : P) (x : E) ↦ motionAt p (q y).2 x) :=
    p.smooth_motion.comp ((hq.snd.comp contDiff_fst).prodMk contDiff_snd)
  have hi : ContDiffAt ℝ ∞ (fun y ↦ (motionDerivative p (q y).2 (c y)).inverse) a :=
    hinv.comp (f := fun y ↦ motionDerivative p (q y).2 (c y)) a hD.contDiffAt
  have hs : ContDiff ℝ ∞
      (fun y ↦ chordDerivative (motionAt p (q y).2) (c y) ((q y).1 * h y) (u y)) :=
    contDiff_chordDerivative (f := fun y ↦ motionAt p (q y).2) hf hc (hq.fst.mul hh) hu
  exact (p.smooth_frame.comp (hq.prodMk hc)).contDiffAt.clm_apply (hi.clm_apply hs.contDiffAt)

/-- The polar chart in the definition of the integral uses the first point and full distance. -/
def polarVector (p : SmoothLoop) (z : PolarChart) : E :=
  let h := z.2.2.1 / 2
  framedSecant p z.1 (z.2.1 + h • z.2.2.2) h z.2.2.2

theorem smoothAt_polarVector (p : SmoothLoop) {z : PolarChart} (hq : z.1 ∈ square) :
    ContDiffAt ℝ ∞ (polarVector p) z := by
  apply smoothAt_framedSecant p hq <;> fun_prop

theorem polarVector_ne_zero (p : SmoothLoop) {z : PolarChart}
    (hq : z.1 ∈ square) (hu : z.2.2.2 ≠ 0) : polarVector p z ≠ 0 :=
  framedSecant_ne_zero p hq _ _ hu

/-- The local two-point propagator in polar coordinates. -/
def localAngular (p : SmoothLoop) : ThreeForm PolarChart :=
  pull (polarVector p) DiskAngular.normalizedAngular

section Pullback

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem pull_compose (η : ThreeForm Z) {f : X → Y} {g : Y → Z} {a : X}
    (hf : DifferentiableAt ℝ f a) (hg : DifferentiableAt ℝ g (f a)) :
    pull f (pull g η) a = pull (g ∘ f) η a := by
  change _ = (η (g (f a))).compContinuousLinearMap (fderiv ℝ (g ∘ f) a)
  rw [fderiv_comp a hg hf]
  rfl

theorem smoothAt_pull {η : ThreeForm Y} {f : X → Y} {a : X}
    (hη : ContDiffAt ℝ ∞ η (f a)) (hf : ContDiffAt ℝ ∞ f a) : ContDiffAt ℝ ∞ (pull f η) a := by
  have hs : ContDiff ℝ ∞
      (ContinuousAlternatingMap.compContinuousLinearMapCLM (ι := Fin 3) (F := ℝ) :
        (X →L[ℝ] Y) → (Y [⋀^Fin 3]→L[ℝ] ℝ) →L[ℝ] (X [⋀^Fin 3]→L[ℝ] ℝ)) :=
    contDiffOn_univ.mp (ContinuousAlternatingMap.cpolynomialOn_compContinuousLinearMapCLM _).contDiffOn
  exact (hs.comp_contDiffAt a (hf.fderiv_right (by simp))).clm_apply (hη.comp a hf)

theorem smooth_normalizedAngular {v : E} (hv : v ≠ 0) :
    ContDiffAt ℝ ∞ DiskAngular.normalizedAngular v :=
  (contDiffAt_const (c := (2 * Real.pi ^ 2)⁻¹)).smul (DiskAngular.smoothAt_angular hv)

theorem smooth_localAngular (p : SmoothLoop) {z : PolarChart}
    (hq : z.1 ∈ square) (hu : z.2.2.2 ≠ 0) : ContDiffAt ℝ ∞ (localAngular p) z :=
  smoothAt_pull (smooth_normalizedAngular (polarVector_ne_zero p hq hu)) (smoothAt_polarVector p hq)

theorem closed_localAngular (p : SmoothLoop) {z : PolarChart}
    (hq : z.1 ∈ square) (hu : z.2.2.2 ≠ 0) : extDeriv (localAngular p) z = 0 := by
  have hn := polarVector_ne_zero p hq hu
  exact (extDeriv_pullback ((smooth_normalizedAngular hn).differentiableAt (by simp))
      (smoothAt_polarVector p hq) (by simp)).trans
    (by rw [DiskAngular.extDeriv_normalizedAngular hn]; ext; rfl)

theorem smooth_normalize {v : E} (hv : v ≠ 0) : ContDiffAt ℝ ∞ NormedSpace.normalize v :=
  ((contDiffAt_norm ℝ hv).inv (norm_ne_zero_iff.mpr hv)).smul contDiffAt_id

theorem pull_angular_direction {f : X → E} {x : X}
    (hf : DifferentiableAt ℝ f x) (hn : f x ≠ 0) :
    pull f DiskAngular.normalizedAngular x =
      (DiskGraphForms.directionVolume (normalize (f x))).compContinuousLinearMap
        (fderiv ℝ (NormedSpace.normalize ∘ f) x) := by
  rw [fderiv_comp x ((smooth_normalize hn).differentiableAt (by simp)) hf]
  rfl

/-- Equality of direction maps on a full-dimensional closed set suffices
for equality of the pullbacks there, including at the ends of an interval. -/
theorem pull_angular_of_direction {f g : X → E} {S : Set X} {x : X}
    (hx : x ∈ S) (hU : UniqueDiffWithinAt ℝ S x) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (hn : f x ≠ 0) (hm : g x ≠ 0)
    (he : EqOn (NormedSpace.normalize ∘ f) (NormedSpace.normalize ∘ g) S) :
    pull f DiskAngular.normalizedAngular x = pull g DiskAngular.normalizedAngular x := by
  have hdf := ((smooth_normalize hn).differentiableAt (by simp)).comp x hf
  have hdg := ((smooth_normalize hm).differentiableAt (by simp)).comp x hg
  have hd := fderivWithin_congr (𝕜 := ℝ) he (he hx)
  rw [hdf.fderivWithin hU, hdg.fderivWithin hU] at hd
  rw [pull_angular_direction hf hn, pull_angular_direction hg hm, hd,
    show normalize (f x) = normalize (g x) from he hx]

theorem pull_angular_neg {f : X → E} {x : X} (hf : DifferentiableAt ℝ f x) (hn : f x ≠ 0) :
    pull (fun y ↦ -f y) DiskAngular.normalizedAngular x = pull f DiskAngular.normalizedAngular x := by
  ext vs
  change (2 * Real.pi ^ 2)⁻¹ • DiskAngular.angular (-(f x))
    (fun i ↦ fderiv ℝ (fun y ↦ -f y) x (vs i)) = _
  rw [show fderiv ℝ (fun y ↦ -f y) x = -fderiv ℝ f x from hf.hasFDerivAt.neg.fderiv]
  exact congrArg ((2 * Real.pi ^ 2)⁻¹ • ·) (DiskAngular.angular_antipodal hn _)

end Pullback

/-- Polar coordinates for the finite, distinct-pair chart. -/
def pairPolar (z : PairChart) : PolarChart :=
  let d := z.2.2 - z.2.1
  (z.1, z.2.1, ‖d‖, normalize d)

theorem smoothAt_pairPolar {z : PairChart} (hz : z.2.1 ≠ z.2.2) :
    ContDiffAt ℝ ∞ pairPolar z := by
  have hd : ContDiff ℝ ∞ (fun w : PairChart ↦ w.2.2 - w.2.1) := by fun_prop
  have hn : z.2.2 - z.2.1 ≠ 0 := sub_ne_zero.mpr hz.symm
  exact contDiffAt_fst.prodMk ((contDiffAt_fst.comp _ contDiffAt_snd).prodMk
    ((hd.contDiffAt.norm ℝ hn).prodMk ((smooth_normalize hn).comp (f := fun w : PairChart ↦ w.2.2 - w.2.1) z hd.contDiffAt)))

theorem closed_interior_localAngular (p : SmoothLoop) (z : PairChart) (hq : z.1 ∈ square)
    (hz : z.2.1 ≠ z.2.2) : extDeriv (interior (localAngular p)) z = 0 := by
  have hn : (pairPolar z).2.2.2 ≠ 0 := by
    change normalize (z.2.2 - z.2.1) ≠ 0
    simpa using sub_ne_zero.mpr hz.symm
  have hs := smooth_localAngular p (z := pairPolar z) hq hn
  exact (extDeriv_pullback (hs.differentiableAt (by simp)) (smoothAt_pairPolar hz) (by simp)).trans
    (by rw [closed_localAngular p hq hn]; ext; rfl)

def pairVector (p : SmoothLoop) : PairChart → E := polarVector p ∘ pairPolar

theorem smoothAt_pairVector (p : SmoothLoop) {z : PairChart} (hq : z.1 ∈ square)
    (hs : z.2.1 ≠ z.2.2) : ContDiffAt ℝ ∞ (pairVector p) z :=
  (smoothAt_polarVector p (z := pairPolar z) hq).comp z (smoothAt_pairPolar hs)

theorem pairVector_ne_zero (p : SmoothLoop) {z : PairChart} (hq : z.1 ∈ square)
    (hs : z.2.1 ≠ z.2.2) : pairVector p z ≠ 0 :=
  polarVector_ne_zero p (z := pairPolar z) hq <|
    (normalize_eq_zero_iff _).not.mpr (sub_ne_zero.mpr hs.symm)

theorem pull_interior_vector {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : SmoothLoop) {f : X → PairChart} {z : X} (hf : DifferentiableAt ℝ f z)
    (hq : (f z).1 ∈ square) (hs : (f z).2.1 ≠ (f z).2.2) :
    pull f (interior (localAngular p)) z =
      pull (pairVector p ∘ f) DiskAngular.normalizedAngular z := by
  have ha := (smoothAt_pairPolar hs).differentiableAt (by simp)
  have hb := (smoothAt_polarVector p (z := pairPolar (f z)) hq).differentiableAt (by simp)
  exact (pull_compose (localAngular p) hf ha).trans
    (pull_compose DiskAngular.normalizedAngular (ha.comp z hf) hb)

theorem half_smul_normalize (d : E) :
    (‖d‖ / 2) • normalize d = (1 / 2 : ℝ) • d := by
  rw [show ‖d‖ / 2 = (1 / 2) * ‖d‖ by ring, mul_smul, norm_smul_normalize]

def center (x y : E) := x + (1 / 2 : ℝ) • (y - x)

theorem center_swap (x y : E) : center y x = center x y := by
  dsimp [center]
  module

theorem pairVector_eq (p : SmoothLoop) (q : Base) (x y : E) :
    pairVector p (q, x, y) =
      framedSecant p q (center x y) (‖y - x‖ / 2) (normalize (y - x)) := by
  dsimp [pairVector, polarVector, pairPolar, center]
  rw [half_smul_normalize]

theorem pairVector_swap (p : SmoothLoop) {q : Base} (hq : q ∈ square) (x y : E) :
    pairVector p (q, y, x) = -pairVector p (q, x, y) := by
  rw [pairVector_eq, pairVector_eq, center_swap y x, ← neg_sub y x, norm_neg,
    normalize_neg, framedSecant_reverse p hq]

theorem symmetric_interior_localAngular (p : SmoothLoop) (z : PairChart) (hq : z.1 ∈ square)
    (hs : z.2.1 ≠ z.2.2) :
    pull (fun w : PairChart ↦ (w.1, w.2.swap)) (interior (localAngular p)) z =
      interior (localAngular p) z := by
  let flip (w : PairChart) := (w.1, w.2.swap)
  have hf : DifferentiableAt ℝ flip z := by change DifferentiableAt ℝ (fun w : PairChart ↦ (w.1, (w.2.2, w.2.1))) z; fun_prop
  have hd := (smoothAt_pairVector p hq hs).differentiableAt (by simp)
  have hD := (smoothAt_pairVector p (z := flip z) hq hs.symm).differentiableAt (by simp)
  have hn := pairVector_ne_zero p hq hs
  have hU := ((uniqueDiffOn_Icc (a := (0 : ℝ)) zero_lt_one).prod
    (uniqueDiffOn_Icc zero_lt_one)).prod (uniqueDiffOn_univ (E := E × E))
  calc
    _ = pull (pairVector p ∘ flip) DiskAngular.normalizedAngular z :=
      pull_interior_vector p hf hq hs.symm
    _ = pull (fun w ↦ -pairVector p w) DiskAngular.normalizedAngular z := by
      apply pull_angular_of_direction (S := square ×ˢ univ) ⟨hq, trivial⟩ (hU z ⟨hq, trivial⟩)
        (hD.comp z hf) hd.fun_neg (pairVector_ne_zero p (z := flip z) hq hs.symm) (neg_ne_zero.mpr hn)
      exact fun w hw ↦ congrArg NormedSpace.normalize (pairVector_swap p hw.1 _ _)
    _ = pull (pairVector p) DiskAngular.normalizedAngular z := pull_angular_neg hd hn
    _ = _ := (pull_compose DiskAngular.normalizedAngular
      ((smoothAt_pairPolar hs).differentiableAt (by simp))
      ((smoothAt_polarVector p (z := pairPolar z) hq).differentiableAt (by simp))).symm

theorem pairVector_self (p : SmoothLoop) (q : Base) (x : E) : pairVector p (q, x, x) = 0 := by
  simp [pairVector_eq, framedSecant, chordDerivative]

theorem sideTrace_of_chord (p : SmoothLoop) {side : ℝ → Base} {g : ℝ × E → E}
    (hs : ContDiff ℝ ∞ side) (hg : ContDiff ℝ ∞ g) (hsq : ∀ t : I, side t ∈ square)
    (hchord : ∀ (t : I) (x y : E), ‖y-x‖ • pairVector p (side t, x, y) = g (t,y) - g (t,x)) :
    SideTrace (localAngular p) side g := by
  let f (w : ℝ × (E × E)) : PairChart := (side w.1, w.2)
  let d (w : ℝ × (E × E)) : E := g (w.1, w.2.2) - g (w.1, w.2.1)
  have hF : ContDiff ℝ ∞ f := (hs.comp contDiff_fst).prodMk contDiff_snd
  have hD : ContDiff ℝ ∞ d := (hg.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))).sub
    (hg.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)))
  intro z hz hs'
  let t : I := ⟨z.1, hz⟩
  have hnon := pairVector_ne_zero p (z := f z) (hsq t) hs'
  have hdnon : d z ≠ 0 := by
    rw [show d z = _ from (hchord t z.2.1 z.2.2).symm]
    exact smul_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hs'.symm)) hnon
  rw [pull_interior_vector p (f := f) ((hF.differentiable (by simp)) _) (hsq t) hs']
  apply pull_angular_of_direction (S := Icc 0 1 ×ˢ univ) ⟨hz, trivial⟩
    (((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ) z ⟨hz, trivial⟩)
    (((smoothAt_pairVector p (z := f z) (hsq t) hs').comp z hF.contDiffAt).differentiableAt (by simp))
    (hD.differentiable (by simp) z) hnon hdnon
  rintro ⟨τ, x, y⟩ ⟨hτ, _⟩
  change normalize (pairVector p (side τ, x, y)) = normalize (g (τ, y) - g (τ, x))
  rcases eq_or_ne x y with rfl | hxy
  · simp [pairVector_self]
  · rw [← hchord ⟨τ, hτ⟩, normalize_smul_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm))]

theorem bottom_localAngular (p : SmoothLoop) : SideTrace (localAngular p) (fun t ↦ (0, t)) Prod.snd := by
  apply sideTrace_of_chord p (by fun_prop) contDiff_snd (fun t ↦ ⟨⟨le_rfl, zero_le_one⟩, t.property⟩)
  intro t x y
  rw [pairVector_eq, framedSecant_bottom, norm_smul_normalize]

theorem basedSide_localAngular (p : SmoothLoop) {t : I} (ht : p.path t = FramedDisk.basepoint 4) :
    SideTrace (localAngular p) (fun s ↦ (s, t)) Prod.snd := by
  apply sideTrace_of_chord p (by fun_prop) contDiff_snd (fun s ↦ ⟨s.property, t.property⟩)
  intro s x y
  rw [pairVector_eq, framedSecant_based_time p ht, norm_smul_normalize]

theorem top_localAngular (p : SmoothLoop) : SideTrace (localAngular p) (fun t ↦ (1, t)) p.motion := by
  apply sideTrace_of_chord p (by fun_prop) p.smooth_motion (fun t ↦ ⟨⟨zero_le_one, le_rfl⟩, t.property⟩)
  intro t x y
  rw [pairVector_eq, framedSecant_top, motionAt_eq]
  have h := smul_secant (p.path t).val.1.val (center x y) (‖y - x‖ / 2) (normalize (y - x))
  rw [show (2 : ℝ) * (‖y - x‖ / 2) = ‖y - x‖ by ring, half_smul_normalize] at h
  rw [show center x y + (1 / 2 : ℝ) • (y - x) = y by dsimp [center]; module,
    show center x y - (1 / 2 : ℝ) • (y - x) = x by simp [center]] at h
  exact h.trans (congrArg₂ (· - ·) (p.motion_eq t y).symm (p.motion_eq t x).symm)

theorem collision_localAngular (p : SmoothLoop) (z : PairChart) (hq : z.1 ∈ square) (hu : z.2.2 ≠ 0) :
    pull (fun w : PairChart ↦ (w.1, w.2.1, 0, normalize w.2.2)) (localAngular p) z =
      pull (fun w : PairChart ↦ p.frame (w.1, w.2.1) w.2.2) DiskAngular.normalizedAngular z := by
  let f (w : PairChart) : PolarChart := (w.1, w.2.1, 0, normalize w.2.2)
  have hf : ContDiffAt ℝ ∞ f z := contDiffAt_fst.prodMk ((contDiffAt_fst.comp _ contDiffAt_snd).prodMk
    (contDiffAt_const.prodMk ((smooth_normalize hu).comp (f := fun w : PairChart ↦ w.2.2) z
      (contDiffAt_snd.comp z contDiffAt_snd))))
  have hf' := hf.differentiableAt (by simp)
  change pull f (pull (polarVector p) DiskAngular.normalizedAngular) z = _
  rw [pull_compose DiskAngular.normalizedAngular (f := f) hf'
    ((smoothAt_polarVector p (z := f z) hq).differentiableAt (by simp))]
  let g (w : PairChart) := p.frame (w.1, w.2.1) w.2.2
  have hg : ContDiff ℝ ∞ g := (p.smooth_frame.comp
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).clm_apply (contDiff_snd.comp contDiff_snd)
  apply pull_angular_of_direction (S := square ×ˢ univ) ⟨hq, trivial⟩
    ((((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)).prod uniqueDiffOn_univ)
      z ⟨hq, trivial⟩)
    (((smoothAt_polarVector p (z := f z) hq).comp z hf).differentiableAt (by simp))
    (hg.differentiable (by simp) z)
    (polarVector_ne_zero p (z := f z) hq ((normalize_eq_zero_iff _).not.mpr hu))
    (fun h ↦ hu (frame_injective p hq _ (h.trans (map_zero _).symm)))
  intro w hw
  change normalize (framedSecant p w.1 (w.2.1 + ((0 : ℝ) / 2) • _) (0 / 2) (normalize w.2.2)) = _
  rw [zero_div, zero_smul, add_zero, framedSecant_collision p hw.1]
  change normalize (p.frame (w.1, w.2.1) (‖w.2.2‖⁻¹ • w.2.2)) = _
  rw [map_smul]
  rcases eq_or_ne w.2.2 0 with hu' | hu'
  · change _ = normalize (p.frame (w.1, w.2.1) w.2.2)
    simp [hu']
  · exact normalize_smul_of_pos (inv_pos.mpr (norm_pos_iff.mpr hu')) _

-- Exterior support estimates from x0016 on o005, 7e0639e, LocalAngular.lean.
private theorem outside_of_norm {x : E} (hx : 1 < ‖x‖) : x ∉ FixedDisk.ball 4 := by
  change x ∉ Metric.closedBall _ _
  simpa [Metric.mem_closedBall] using hx

private theorem motion_standard (p : SmoothLoop) (t : I) {x : E} (hx : 1 < ‖x‖) :
    motionAt p t x = x := (motion_closedDisk_exterior p t (outside_of_norm hx)).eq_of_nhds

private theorem chord_outside (c u : E) {h k : ℝ} (hfar : 1 + |h| < ‖c‖)
    (hk : |k| ≤ |h|) (hu : ‖u‖ ≤ 1) : 1 < ‖c + k • u‖ := by
  have hnorm := norm_add_le (c + k • u) (-(k • u))
  rw [add_neg_cancel_right, norm_neg, norm_smul, Real.norm_eq_abs] at hnorm
  have hb := mul_le_of_le_one_right (abs_nonneg k) hu
  linarith

/-- A chord shorter than the distance of its midpoint from the support
sees only the identity diffeomorphism at every intermediate scale. -/
theorem framedSecant_far (p : SmoothLoop) {q : Base} (hq : q ∈ square)
    (c : E) (h : ℝ) {u : E} (hu : ‖u‖ ≤ 1) (hfar : 1 + |h| < ‖c‖) :
    framedSecant p q c h u = u := by
  let t : I := ⟨q.2, hq.2⟩
  have hx : 1 < ‖c‖ := lt_of_le_of_lt (by linarith only [abs_nonneg h]) hfar
  have hD : motionDerivative p t c = ContinuousLinearMap.id ℝ E :=
    (motion_closedDisk_exterior p t (outside_of_norm hx)).fderiv_eq.trans (fderiv_id ..)
  obtain ⟨b, hb, hc⟩ := p.collar
  have hA := (hc q hq c (hb.trans hx)).2
  have hev : ∀ a : ℝ, a ∈ Icc 0 1 →
      fderiv ℝ (motionAt p t) (c + ((2 * a - 1) * (q.1 * h)) • u) u = u := by
    intro a ha
    have hab : |2 * a - 1| ≤ 1 := abs_le.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩
    have hq' : |q.1| ≤ 1 := by simpa [abs_of_nonneg hq.1.1] using hq.1.2
    have hh : |(2 * a - 1) * (q.1 * h)| ≤ |h| := by
      simp only [abs_mul]
      calc
        _ ≤ 1 * (1 * |h|) := by gcongr
        _ = _ := by ring
    rw [(motion_closedDisk_exterior p t (outside_of_norm (chord_outside c u hfar hh hu))).fderiv_eq,
      fderiv_id, ContinuousLinearMap.id_apply]
  have hav : chordDerivative (motionAt p t) c (q.1 * h) u = u := by
    change (∫ a in (0 : ℝ)..1, _) = _
    rw [intervalIntegral.integral_congr (g := fun _ ↦ u)
      (fun a ha ↦ hev a (by simpa using ha)), intervalIntegral.integral_const]
    simp
  change p.frame (q, c) ((motionDerivative p t c).inverse (chordDerivative (motionAt p t) ..)) = _
  rw [hA, hav, hD]
  simp

private def farPairs : Set (E × E) := {w | 1 + ‖w.2 - w.1‖ / 2 < ‖center w.1 w.2‖}

private theorem open_farPairs : IsOpen farPairs := by
  apply isOpen_lt (by fun_prop) (by dsimp [center]; fun_prop)

private theorem endpoints_far {x y : E} (hf : (x, y) ∈ farPairs) : 1 < ‖x‖ ∧ 1 < ‖y‖ := by
  have h₀ : ‖(1/2 : ℝ) • (y-x)‖ = ‖y - x‖ / 2 := by rw [norm_smul]; norm_num; ring
  have hx := norm_add_le x ((1/2 : ℝ) • (y-x))
  rw [h₀] at hx
  have hy := norm_add_le y ((1/2 : ℝ) • (x-y))
  rw [show ‖(1/2 : ℝ) • (x-y)‖ = ‖y-x‖ / 2 by rw [← neg_sub y x, smul_neg, norm_neg, h₀]] at hy
  change 1 + ‖y-x‖ / 2 < ‖center x y‖ at hf
  change ‖center x y‖ ≤ _ at hx
  change ‖center y x‖ ≤ _ at hy
  rw [center_swap x y] at hy
  constructor <;> linarith

private theorem pairVector_far (p : SmoothLoop) {q : Base} (hq : q ∈ square)
    {x y : E} (hf : (x, y) ∈ farPairs) :
    pairVector p (q, x, y) = normalize (y - x) := by
  rw [pairVector_eq, framedSecant_far p hq]
  · rcases eq_or_ne y x with rfl | h
    · simp
    · rw [norm_normalize (sub_ne_zero.mpr h)]
  · rw [abs_of_nonneg (by positivity)]
    exact hf

private theorem exteriorDifference_far (p : SmoothLoop) {q : Base} (hq : q ∈ square)
    {x y : E} (hf : (x, y) ∈ farPairs) :
    exteriorDifference p (q, x, y) = y - x := by
  obtain ⟨hx, hy⟩ := endpoints_far hf
  let t : I := ⟨q.2, hq.2⟩
  change (y + q.1 • (motionAt p t y - y)) - (x + q.1 • (motionAt p t x - x)) = _
  simp only [motion_standard p t hx, motion_standard p t hy, sub_self, smul_zero, add_zero]

/-- On a bounded annulus of chord lengths the discrepancy between
the local and exterior propagators has uniformly bounded support in the
four midpoint coordinates. -/
theorem exterior_agreement_far_midpoint (p : SmoothLoop) {z : PairChart} (hq : z.1 ∈ square)
    (hs : z.2.1 ≠ z.2.2) (hf : 1 + ‖z.2.2 - z.2.1‖ / 2 < ‖z.2.1 + (1/2 : ℝ) • (z.2.2 - z.2.1)‖) :
    interior (localAngular p) z = pull (exteriorDifference p) DiskAngular.normalizedAngular z := by
  have hv := (smoothAt_polarVector p (z := pairPolar z) hq).differentiableAt (by simp)
  have hI := pull_compose DiskAngular.normalizedAngular ((smoothAt_pairPolar hs).differentiableAt (by simp)) hv
  have he : ContDiff ℝ ∞ (exteriorDifference p) := by
    delta exteriorDifference
    dsimp only
    have := p.smooth_motion
    fun_prop
  refine hI.trans (pull_angular_of_direction (f := pairVector p) (g := exteriorDifference p)
    (S := square ×ˢ farPairs) ⟨hq, hf⟩ ?_ ((smoothAt_pairVector p hq hs).differentiableAt (by simp))
    (he.differentiable (by simp) z) (pairVector_ne_zero p hq hs) ?_ ?_)
  · exact (((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)).prod
      open_farPairs.uniqueDiffOn) z ⟨hq, hf⟩
  · rw [exteriorDifference_far p hq hf]
    exact sub_ne_zero.mpr hs.symm
  · rintro ⟨q,x,y⟩ ⟨hq', hf'⟩
    simp only [Function.comp_apply, pairVector_far p hq' hf', exteriorDifference_far p hq' hf',
      normalize_normalize]

end

end Submission.Obl.Configuration__existsClutchingPropagator
