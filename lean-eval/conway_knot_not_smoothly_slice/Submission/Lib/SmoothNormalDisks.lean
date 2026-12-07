-- Adapted from: here:o107
import Mathlib

/-! Relative smoothing of a family of positively homogeneous maps of the complex normal
line. The radius may vary along the base. The circle-period input is supplied by
the accepted theorem for increasing lifts of circle maps. -/

namespace Submission.Lib.SmoothNormalDisks

open Complex Function Filter Set
open scoped ContDiff Topology

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]

noncomputable def circleRotation (t : ℝ) : ℂ := Complex.exp ((t : ℂ)*I)

theorem circleRotation_zero : circleRotation 0 = 1 := by simp [circleRotation]

theorem circleRotation_norm (t : ℝ) : ‖circleRotation t‖ = 1 := norm_exp_ofReal_mul_I t

theorem circleRotation_deriv (t : ℝ) :
    HasDerivAt circleRotation (circleRotation t * I) t := by
  change HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ)*I)) (Complex.exp ((t : ℂ)*I) * I) t
  exact (((hasDerivAt_id' t).ofReal_comp.mul_const I).cexp).congr_deriv (by simp)

theorem circleRotation_smooth : ContDiff ℝ ∞ circleRotation :=
  (ofRealCLM.contDiff.mul contDiff_const).cexp

/-- Rotation of the complex normal line, with the angle depending on the base
point as well as the point in the normal line. -/
noncomputable def rotateFibers (β : S × ℂ → ℝ) (p : S × ℂ) : S × ℂ :=
  (p.1, circleRotation (β p) * p.2)

noncomputable def orbitTangent (p : S × ℂ) : S × ℂ := (0, I*p.2)

theorem rotateFibers_smooth {β : S × ℂ → ℝ} {p : S × ℂ} (hb : ContDiffAt ℝ ∞ β p) :
    ContDiffAt ℝ ∞ (rotateFibers β) p :=
  contDiffAt_fst.prodMk ((circleRotation_smooth.contDiffAt.comp p hb).mul contDiffAt_snd)

theorem rotateFibers_derivative {β : S × ℂ → ℝ} {p : S × ℂ} (hb : DifferentiableAt ℝ β p)
    (v : S × ℂ) : fderiv ℝ (rotateFibers β) p v =
      (v.1, circleRotation (β p) * (v.2 + fderiv ℝ β p v • (I*p.2))) := by
  have de := (circleRotation_deriv (β p)).hasFDerivAt.comp p hb.hasFDerivAt
  have df := hasFDerivAt_fst (𝕜 := ℝ) (p := p) |>.prodMk (de.fun_mul hasFDerivAt_snd)
  rw [show fderiv ℝ (rotateFibers β) p = _ from df.fderiv]
  apply Prod.ext
  · rfl
  change circleRotation (β p) * v.2 + p.2 * (fderiv ℝ β p v • (circleRotation (β p) * I)) = _
  simp only [Complex.real_smul]
  ring

/-- The only possible kernel of a varying rotation lies in the angular
direction. This criterion also applies to a family with any base dimension. -/
theorem rotateFibers_regular_iff {β : S × ℂ → ℝ} {p : S × ℂ} (hb : DifferentiableAt ℝ β p) :
    Injective (fderiv ℝ (rotateFibers β) p) ↔ 1 + fderiv ℝ β p (orbitTangent p) ≠ 0 := by
  let B := fderiv ℝ β p
  let T := orbitTangent p
  have kernel (v : S × ℂ) : fderiv ℝ (rotateFibers β) p v = 0 ↔ v + (B v) • T = 0 := by
    rw [rotateFibers_derivative hb]
    change (v.1, circleRotation (β p) * (v.2 + B v • (I*p.2))) = (0,0) ↔
      (v.1 + B v • 0, v.2 + B v • (I*p.2)) = (0,0)
    simp [circleRotation, Prod.mk.injEq, exp_ne_zero]
  rw [injective_iff_map_eq_zero]
  constructor
  · intro inj h
    have hd : B T = -1 := by change 1 + B T = 0 at h; linarith
    have h0 := inj T ((kernel T).mpr (by simp [hd]))
    simp [h0] at hd
  · intro nr v hv
    have eq := (kernel v).mp hv
    have eqB := congrArg B eq
    simp only [map_add, map_smul, map_zero, smul_eq_mul] at eqB
    have h : (1+B T)*B v = 0 := by linarith
    have hz := (mul_eq_zero.mp h).resolve_left nr
    simpa [hz] using eq

/-- A scalar depending only on the base and the normal radius is constant
along the angular tangent at each point of differentiability. -/
theorem radius_derivative_orbit {b : S × ℂ → ℝ} {p : S × ℂ} (hb : DifferentiableAt ℝ b p)
    (radial : ∀ t, b (p.1, circleRotation t * p.2) = b p) :
    fderiv ℝ b p (orbitTangent p) = 0 := by
  have d : HasDerivAt (fun t => (p.1, circleRotation t * p.2)) (orbitTangent p) 0 := by
    apply ((hasDerivAt_const (0:ℝ) p.1).prodMk ((circleRotation_deriv 0).mul_const p.2)).congr_deriv
    simp only [circleRotation_zero, one_mul, orbitTangent]
  have db := hb.hasFDerivAt.comp_hasDerivAt_of_eq 0 d (by simp [circleRotation_zero])
  exact (db.congr_of_eventuallyEq (Eventually.of_forall (fun t => (radial t).symm))).unique
    (hasDerivAt_const 0 (b p))

end Submission.Lib.SmoothNormalDisks

namespace Submission.Lib.SmoothNormalDisks

open Complex Function Filter Set
open scoped ContDiff Topology

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- The inner half of each transverse disk uses the identity rotation.
Its outer boundary uses the full angular displacement. -/
noncomputable def diskCutoff (w : S → ℝ) (p : S × ℂ) : ℝ :=
  Real.smoothTransition (2*‖p.2‖ / w p.1 - 1)

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem diskCutoff_zero {w : S → ℝ} {p : S × ℂ} (hp : 0 < w p.1) (hin : 2*‖p.2‖ ≤ w p.1) :
    diskCutoff w p = 0 := Real.smoothTransition.zero_of_nonpos
  (sub_nonpos.mpr ((div_le_one₀ hp).mpr hin))

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem diskCutoff_one {w : S → ℝ} {p : S × ℂ} (hp : 0 < w p.1) (hout : w p.1 ≤ ‖p.2‖) :
    diskCutoff w p = 1 := Real.smoothTransition.one_of_one_le (by
  have hd : 2 ≤ 2*‖p.2‖ / w p.1 := (le_div_iff₀ hp).mpr (by linarith)
  linarith)

noncomputable def capDiskRotation (δ : S × ℂ → ℝ) (w : S → ℝ) : S × ℂ → S × ℂ :=
  rotateFibers (fun p => diskCutoff w p * δ p)

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem capDiskRotation_inner {w : S → ℝ} (δ : S × ℂ → ℝ) {p : S × ℂ}
    (hp : 0 < w p.1) (hin : 2*‖p.2‖ ≤ w p.1) : capDiskRotation δ w p = p := by
  simp [capDiskRotation, rotateFibers, diskCutoff_zero hp hin, circleRotation_zero]

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem capDiskRotation_outer {w : S → ℝ} (δ : S × ℂ → ℝ) {p : S × ℂ}
    (hp : 0 < w p.1) (hout : w p.1 ≤ ‖p.2‖) : capDiskRotation δ w p = rotateFibers δ p := by
  simp [capDiskRotation, rotateFibers, diskCutoff_one hp hout]

/-- With a positive angular derivative on a punctured disk, a radial cutoff
can interpolate to a regular map at its center. The base parameter and the
radius of its normal disk can vary smoothly. -/
theorem capDiskRotation_regular {w : S → ℝ} {δ : S × ℂ → ℝ} (p : S × ℂ)
    (hp : 0 < w p.1) (hw : ContDiffAt ℝ ∞ w p.1)
    (hδ : p.2 ≠ 0 → ContDiffAt ℝ ∞ δ p ∧ 0 < 1 + fderiv ℝ δ p (orbitTangent p)) :
    ContDiffAt ℝ ∞ (capDiskRotation δ w) p ∧ Injective (fderiv ℝ (capDiskRotation δ w) p) := by
  have cw := hw.continuousAt.comp (continuousAt_fst (p := p))
  by_cases hz : p.2 = 0
  · have inDisk : ∀ᶠ q : S × ℂ in 𝓝 p, 2*‖q.2‖ < w q.1 :=
      (continuousAt_const.mul continuous_snd.continuousAt.norm).eventually_lt cw (by simpa [hz] using hp)
    have eq : capDiskRotation δ w =ᶠ[𝓝 p] id := by
      filter_upwards [inDisk, continuousAt_const.eventually_lt cw hp] with q hi hpos
      exact capDiskRotation_inner δ hpos hi.le
    exact ⟨contDiffAt_id.congr_of_eventuallyEq eq, by rw [eq.fderiv_eq, fderiv_id]; exact injective_id⟩
  · obtain ⟨ds, angular⟩ := hδ hz
    have qSmooth : ContDiffAt ℝ ∞ (diskCutoff w) p :=
      Real.smoothTransition.contDiffAt.comp p
        (((contDiffAt_const.mul (contDiffAt_snd.norm ℝ hz)).div (hw.comp p contDiffAt_fst) hp.ne').sub contDiffAt_const)
    have du := qSmooth.differentiableAt (by simp)
    have dv := ds.differentiableAt (by simp)
    have qrad := radius_derivative_orbit du (fun t => by simp [diskCutoff, circleRotation_norm])
    have rangeQ : diskCutoff w p ∈ Icc 0 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    refine ⟨rotateFibers_smooth (qSmooth.mul ds), (rotateFibers_regular_iff (du.mul dv)).mpr ?_⟩
    have f := (du.hasFDerivAt.fun_mul dv.hasFDerivAt).fderiv
    rw [show fderiv ℝ (diskCutoff w * δ) p = _ from f]
    simp only [add_apply, smul_apply, smul_eq_mul, qrad, mul_zero, add_zero]
    have h : 0 < (1-diskCutoff w p) + diskCutoff w p * (1+fderiv ℝ δ p (orbitTangent p)) := by
      rcases rangeQ.1.eq_or_lt with h | h
      · simp [← h]
      · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr rangeQ.2) (mul_pos h angular)
    linarith

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
/-- Scaling the normal coordinate and the disk radius by the same factor
preserves the cutoff, including when the base is translated along an edge. -/
theorem diskCutoff_rescale {w : S → ℝ} (s s' : S) {t : ℝ} (ht : 0 < t)
    (hw : w s' = t*w s) (z : ℂ) : diskCutoff w (s',t • z) = diskCutoff w (s,z) := by
  change Real.smoothTransition (2*‖t • z‖/w s'-1) = _
  rw [hw, norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_left_comm, mul_div_mul_left _ _ ht.ne']
  rfl

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem capDiskRotation_rescale {w : S → ℝ} {δ : S × ℂ → ℝ} (s s' : S)
    {t : ℝ} (ht : 0 < t) (hw : w s' = t*w s) (z : ℂ) (hδ : δ (s',t • z) = δ (s,z)) :
    capDiskRotation δ w (s',t • z) = (s',t • (capDiskRotation δ w (s,z)).2) := by
  apply Prod.ext
  · rfl
  · change circleRotation (diskCutoff w (s',t • z) * δ (s',t • z)) * (t • z) = t • _
    rw [diskCutoff_rescale s s' ht hw z, hδ, mul_smul_comm]
    rfl

/-- A homogeneous radius and angular displacement give a homogeneous cap. -/
theorem capDiskRotation_scale {w : S → ℝ} {δ : S × ℂ → ℝ} (p : S × ℂ)
    {t : ℝ} (ht : 0 < t) (hw : w (t • p.1) = t*w p.1) (hδ : δ (t • p) = δ p) :
    capDiskRotation δ w (t • p) = t • capDiskRotation δ w p :=
  capDiskRotation_rescale p.1 (t • p.1) ht hw p.2 hδ

end Submission.Lib.SmoothNormalDisks

namespace Submission.Lib.SmoothNormalDisks

open Complex Function Filter Set
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous logarithm of a smooth map is smooth. Near a point it differs
from the principal logarithm of the normalized map by a constant. -/
theorem smooth_logarithm_germ {g k : E → ℂ} {x : E} (hg : ContDiffAt ℝ ∞ g x)
    (hk : ContinuousAt k x) (he : ∀ᶠ y in 𝓝 x, exp (k y) = g y) :
    ContDiffAt ℝ ∞ k x := by
  have h0 := he.self_of_nhds
  have nz : g x ≠ 0 := h0 ▸ exp_ne_zero _
  have lim : ContinuousAt (fun y => (k y - k x).im) x :=
    imCLM.continuous.continuousAt.comp (hk.sub continuousAt_const)
  have lo : ∀ᶠ y in 𝓝 x, -Real.pi < (k y-k x).im :=
    continuousAt_const.eventually_lt lim (by simpa using neg_lt_zero.mpr Real.pi_pos)
  have hi : ∀ᶠ y in 𝓝 x, (k y-k x).im < Real.pi :=
    lim.eventually_lt continuousAt_const (by simpa using Real.pi_pos)
  have eq : k =ᶠ[𝓝 x] (fun y => k x + log (g y / g x)) := by
    filter_upwards [he,lo,hi] with y hy hl hr
    rw [← hy, ← h0, ← exp_sub, log_exp hl hr.le]
    abel
  have slit : g x / g x ∈ slitPlane := by simp [nz]
  have logS : ContDiffAt ℝ ∞ log (g x / g x) :=
    (contDiffAt_log (n := ∞) slit).restrict_scalars ℝ
  have quotient : ContDiffAt ℝ ∞ (fun y => g y / g x) x := hg.div_const (g x)
  have normalized : ContDiffAt ℝ ∞ (fun y => log (g y / g x)) x := by
    simpa only [Function.comp_def] using (logS.comp (g := Complex.log) (f := fun y => g y / g x) x quotient)
  have smooth : ContDiffAt ℝ ∞ (fun y => k x + log (g y / g x)) x := contDiffAt_const.add normalized
  exact smooth.congr_of_eventuallyEq eq

/-- On a simply connected open parameter region a smooth unit complex
rotation admits a smooth real angle. This applies on the product of an edge
interval with the universal covering line of its normal circle. -/
theorem exists_smooth_angle {U : Set E} (ho : IsOpen U) (hU : IsSimplyConnected U)
    {g : E → ℂ} (hg : ContDiffOn ℝ ∞ g U) (unit : ∀ x ∈ U, ‖g x‖ = 1) :
    ∃ a : E → ℝ, ContDiffOn ℝ ∞ a U ∧ ∀ x ∈ U, circleRotation (a x) = g x := by
  obtain ⟨k, ck, hk⟩ := Complex.exists_continuousOn_eqOn_exp_comp hU ho hg.continuousOn (by
    rintro ⟨x,hx,he⟩
    have h := unit x hx
    simp [he] at h)
  refine ⟨fun x => (k x).im, ?_, ?_⟩
  · intro x hx
    have sk := smooth_logarithm_germ (hg.contDiffAt (ho.mem_nhds hx))
      ((ck x hx).continuousAt (ho.mem_nhds hx))
      (Filter.Eventually.mono (ho.mem_nhds hx) (fun y hy => hk hy))
    exact (imCLM.contDiff.contDiffAt.comp x sk).contDiffWithinAt
  · intro x hx
    have he : exp (k x) = g x := hk hx
    have hr : (k x).re = 0 := (Real.exp_eq_one_iff _).mp (by rw [← Complex.norm_exp, he, unit x hx])
    have hi := re_add_im (k x)
    rw [hr, ofReal_zero, zero_add] at hi
    change exp (↑(k x).im * I) = g x
    rw [hi, he]

end Submission.Lib.SmoothNormalDisks

namespace Submission.Lib.SmoothNormalDisks

open Complex Function Set Filter
open scoped Topology ContDiff

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- Express a periodic angular displacement on the punctured normal plane. -/
noncomputable def polarPhase (d : S × ℝ → ℝ) (p : S × ℂ) : ℝ := d (p.1, arg p.2)

private theorem periodic_angle_eq {f : ℝ → ℝ} (hf : Periodic f (2*Real.pi)) {s t : ℝ}
    (e : (s : Real.Angle) = (t : Real.Angle)) : f s = f t :=
  (hf.lift_coe s).symm.trans ((congrArg hf.lift e).trans (hf.lift_coe t))

theorem polarPhase_smooth {d : S × ℝ → ℝ} {p : S × ℂ} (hp : p.2 ≠ 0)
    (ds : ContDiffAt ℝ ∞ d (p.1,arg p.2))
    (period : ∀ᶠ s in 𝓝 p.1, Periodic (fun t => d (s,t)) (2*Real.pi)) :
    ContDiffAt ℝ ∞ (polarPhase d) p := by
  let a (q : S × ℂ) := arg p.2 + (log (q.2 / p.2)).im
  have ha : a p = arg p.2 := by simp [a,hp]
  have hz : p.2 / p.2 ∈ slitPlane := by simp [hp]
  have ls : ContDiffAt ℝ ∞ log (p.2 / p.2) := (contDiffAt_log (n := ∞) hz).restrict_scalars ℝ
  have quot : ContDiffAt ℝ ∞ (fun q : S × ℂ => q.2 / p.2) p := contDiffAt_snd.div_const _
  have lq : ContDiffAt ℝ ∞ (fun q : S × ℂ => log (q.2 / p.2)) p := by
    simpa only [comp_def] using ls.comp (g := log) (f := fun q : S × ℂ => q.2 / p.2) p quot
  have sa : ContDiffAt ℝ ∞ a p := contDiffAt_const.add (imCLM.contDiff.contDiffAt.comp p lq)
  have sdp : ContDiffAt ℝ ∞ d (p.1,a p) := ha ▸ ds
  have eq : polarPhase d =ᶠ[𝓝 p] fun q => d (q.1,a q) := by
    filter_upwards [continuous_fst.continuousAt.tendsto.eventually period,
      continuous_snd.continuousAt.eventually_ne hp] with q per hq
    apply periodic_angle_eq per
    rw [show a q = arg p.2 + arg (q.2/p.2) by simp [a, log_im], Real.Angle.coe_add, arg_div_coe_angle hq hp]
    abel
  have sd : ContDiffAt ℝ ∞ (fun q : S × ℂ => d (q.1,a q)) p := by
    simpa only [comp_def] using sdp.comp (g := d) (f := fun q : S × ℂ => (q.1,a q)) p (contDiffAt_fst.prodMk sa)
  exact sd.congr_of_eventuallyEq eq

/-- The angular derivative after descending a periodic function is its
ordinary angle derivative on the covering line. -/
theorem polarPhase_tangent {d : S × ℝ → ℝ} {p : S × ℂ} (hp : p.2 ≠ 0)
    (ds : ContDiffAt ℝ ∞ d (p.1,arg p.2))
    (period : ∀ᶠ s in 𝓝 p.1, Periodic (fun t => d (s,t)) (2*Real.pi)) :
    fderiv ℝ (polarPhase d) p (orbitTangent p) = fderiv ℝ d (p.1,arg p.2) (0,1) := by
  let q (t : ℝ) := (p.1, circleRotation t * p.2)
  have dq : HasDerivAt q (orbitTangent p) 0 := by
    apply ((hasDerivAt_const (0:ℝ) p.1).prodMk ((circleRotation_deriv 0).mul_const p.2)).congr_deriv
    simp only [circleRotation_zero, one_mul, orbitTangent]
  have e (t : ℝ) : polarPhase d (q t) = d (p.1, t + arg p.2) := by
    apply periodic_angle_eq period.self_of_nhds
    have spin : (arg (circleRotation t) : Real.Angle) = (t : Real.Angle) :=
      Real.Angle.arg_toCircle (t : Real.Angle)
    change (arg (circleRotation t * p.2) : Real.Angle) = _
    have hn : circleRotation t ≠ 0 := exp_ne_zero _
    rw [arg_mul_coe_angle hn hp, spin, Real.Angle.coe_add]
  have dp := ((polarPhase_smooth hp ds period).differentiableAt (by simp)).hasFDerivAt
  have hl := dp.comp_hasDerivAt_of_eq 0 dq (by simp [q,circleRotation_zero])
  have dline : HasDerivAt (fun t : ℝ => (p.1, t + arg p.2)) (0,1) 0 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_id _).add_const _)
  have hr := (ds.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 dline (by simp)
  exact (hl.congr_of_eventuallyEq (Eventually.of_forall (fun t => (e t).symm))).unique hr

/-- Interpolate a lift of an orientation-preserving angular map across disks
of varying radius, as soon as its angle displacement is periodic. -/
theorem cap_periodic_angle {d : S × ℝ → ℝ} {w : S → ℝ} (p : S × ℂ)
    (hw : 0 < w p.1) (sw : ContDiffAt ℝ ∞ w p.1)
    (ds : ∀ t, ContDiffAt ℝ ∞ d (p.1,t)) (pos : ∀ t, 0 < 1 + fderiv ℝ d (p.1,t) (0,1))
    (per : ∀ᶠ s in 𝓝 p.1, Periodic (fun t => d (s,t)) (2*Real.pi)) :
    ContDiffAt ℝ ∞ (capDiskRotation (polarPhase d) w) p ∧
      Injective (fderiv ℝ (capDiskRotation (polarPhase d) w) p) := by
  apply capDiskRotation_regular p hw sw
  intro hp
  exact ⟨polarPhase_smooth hp (ds _) per, polarPhase_tangent hp (ds _) per ▸ pos _⟩

end Submission.Lib.SmoothNormalDisks

namespace Submission.Lib.SmoothNormalDisks

open Complex Function Set Filter
open scoped Topology ContDiff

/-- The one-period property of increasing lifts of injective circle maps.
The theorem lift_add_period for period 2π has this type. -/
def CircleLiftPeriod : Prop :=
  ∀ {g : ℝ → ℝ} {e : Real.Angle → Real.Angle}, Continuous g → StrictMono g → Injective e →
    (∀ t, (g t : Real.Angle) = e t) → ∀ t, g (t + 2*Real.pi) = g t + 2*Real.pi

private theorem circle_angle_inverse (z : Circle) : ((arg (z:ℂ) : Real.Angle).toCircle) = z := by
  apply Subtype.ext
  change exp ((arg (z:ℂ) : ℂ)*I) = z
  simpa only [Circle.norm_coe, ofReal_one, one_mul] using norm_mul_exp_arg_mul_I (z:ℂ)

/-- A strictly increasing lift of an injective unit-circle map has winding
number one. Subtracting the input angle therefore gives a periodic displacement. -/
theorem periodic_displacement_of_circle_injection (oneTurn : CircleLiftPeriod) {a : ℝ → ℝ} {g : ℂ → ℂ}
    (hc : Continuous a) (hm : StrictMono a) (hi : InjOn g {z | ‖z‖ = 1})
    (unit : ∀ z, ‖z‖ = 1 → ‖g z‖ = 1) (lift : ∀ t, circleRotation (a t) = g (circleRotation t)) :
    Periodic (fun t => a t - t) (2*Real.pi) := by
  let u (z : Circle) : Circle := ⟨g z, mem_sphere_zero_iff_norm.mpr (unit z z.norm_coe)⟩
  let e (q : Real.Angle) : Real.Angle := arg (u q.toCircle : ℂ)
  have iu : Injective u := by
    intro z w he
    exact Subtype.ext (hi (show ‖(z:ℂ)‖ = 1 from z.norm_coe)
      (show ‖(w:ℂ)‖ = 1 from w.norm_coe) (congrArg Subtype.val he))
  have iq : Injective Real.Angle.toCircle :=
    (show LeftInverse (fun z : Circle => (arg (z:ℂ) : Real.Angle)) Real.Angle.toCircle from Real.Angle.arg_toCircle).injective
  have ia : Injective (fun z : Circle => (arg (z:ℂ) : Real.Angle)) :=
    (show LeftInverse Real.Angle.toCircle _ from circle_angle_inverse).injective
  have ie : Injective e := ia.comp (iu.comp iq)
  have angle (t : ℝ) : (a t : Real.Angle) = e t := by
    calc
      (a t : Real.Angle) = (arg (circleRotation (a t)) : Real.Angle) :=
        (Real.Angle.arg_toCircle (a t : Real.Angle)).symm
      _ = e t := congrArg (fun z : ℂ => (arg z : Real.Angle)) (lift t)
  intro t
  have h := oneTurn hc hm ie angle t
  dsimp only
  linarith

end Submission.Lib.SmoothNormalDisks

namespace Submission.Lib.SmoothNormalDisks

open Function Set Filter Complex
open scoped Topology ContDiff

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- The signed angular velocity is the angle derivative of any smooth real
lift. Division by the output angular tangent removes its initial phase. -/
noncomputable def fiberAngularSpeed (G : S × ℂ → ℂ) (s : S) (t : ℝ) : ℝ :=
  let z := circleRotation t
  (fderiv ℝ G (s,z) (0,z*I) / (G (s,z)*I)).re

theorem angle_lift_speed {G : S × ℂ → ℂ} {A : S × ℝ → ℝ} {s : S} (t : ℝ)
    (hA : DifferentiableAt ℝ A (s,t)) (hG : DifferentiableAt ℝ G (s,circleRotation t))
    (he : ∀ u, circleRotation (A (s,u)) = G (s,circleRotation u)) :
    fderiv ℝ A (s,t) (0,1) = fiberAngularSpeed G s t := by
  let b := fderiv ℝ A (s,t) (0,1)
  have line : HasDerivAt (fun u : ℝ => (s,u)) (0,1) t :=
    (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
  have angular : HasDerivAt (fun u => A (s,u)) b t := hA.hasFDerivAt.comp_hasDerivAt t line
  have lhs := (circleRotation_deriv (A (s,t))).scomp t angular
  have rhs := hG.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (circleRotation_deriv t))
  have e := (lhs.congr_of_eventuallyEq (Eventually.of_forall (fun u => (he u).symm))).unique rhs
  have nz : circleRotation (A (s,t))*I ≠ 0 := mul_ne_zero (exp_ne_zero _) I_ne_zero
  change b = (fderiv ℝ G (s,circleRotation t) (0,circleRotation t*I) / (G (s,circleRotation t)*I)).re
  rw [← e, ← he, Complex.real_smul, mul_div_cancel_right₀ _ nz, ofReal_re]

/-- Obtain a jointly smooth periodic displacement from a smoothly varying
injective circle map with positive angular speed. -/
theorem smooth_circle_displacement (oneTurn : CircleLiftPeriod) {U : Set S} (ho : IsOpen U)
    (hsc : IsSimplyConnected (U ×ˢ (univ : Set ℝ))) {G : S × ℂ → ℂ}
    (smooth : ∀ s ∈ U, ∀ z, ‖z‖ = 1 → ContDiffAt ℝ ∞ G (s,z))
    (unit : ∀ s ∈ U, ∀ z, ‖z‖ = 1 → ‖G (s,z)‖ = 1)
    (inj : ∀ s ∈ U, InjOn (fun z => G (s,z)) {z | ‖z‖ = 1})
    (pos : ∀ s ∈ U, ∀ t, 0 < fiberAngularSpeed G s t) :
    ∃ d : S × ℝ → ℝ, (∀ s ∈ U, ∀ t, ContDiffAt ℝ ∞ d (s,t)) ∧
      (∀ s ∈ U, Periodic (fun t => d (s,t)) (2*Real.pi)) ∧
      (∀ s ∈ U, ∀ t, 0 < 1 + fderiv ℝ d (s,t) (0,1)) ∧
      ∀ s ∈ U, ∀ t, circleRotation (d (s,t)) * circleRotation t = G (s, circleRotation t) := by
  let Z (p : S × ℝ) := (p.1, circleRotation p.2)
  have hO : IsOpen (U ×ˢ (univ : Set ℝ)) := ho.prod isOpen_univ
  have smZ : ContDiff ℝ ∞ Z := contDiff_fst.prodMk (circleRotation_smooth.comp contDiff_snd)
  have sm : ContDiffOn ℝ ∞ (G ∘ Z) (U ×ˢ (univ : Set ℝ)) := fun p hp =>
    ((smooth p.1 hp.1 _ (circleRotation_norm p.2)).comp p smZ.contDiffAt).contDiffWithinAt
  obtain ⟨A, As, angle⟩ := exists_smooth_angle hO hsc sm (fun p hp => unit p.1 hp.1 _ (circleRotation_norm p.2))
  have cA (s) (hs : s ∈ U) (t : ℝ) : ContDiffAt ℝ ∞ A (s,t) := As.contDiffAt (hO.mem_nhds ⟨hs,mem_univ t⟩)
  have ea (s) (hs : s ∈ U) (t : ℝ) : circleRotation (A (s,t)) = G (s,circleRotation t) := angle _ ⟨hs,mem_univ t⟩
  have aPos (s) (hs : s ∈ U) (t : ℝ) : 0 < fderiv ℝ A (s,t) (0,1) := by
    rw [angle_lift_speed t ((cA s hs t).differentiableAt (by simp))
      ((smooth s hs _ (circleRotation_norm t)).differentiableAt (by simp)) (ea s hs)]
    exact pos s hs t
  let d (p : S × ℝ) := A p - p.2
  refine ⟨d, fun s hs t => (cA s hs t).sub contDiffAt_snd, ?_, ?_, ?_⟩
  · intro s hs
    have da (t : ℝ) : HasDerivAt (fun u => A (s,u)) (fderiv ℝ A (s,t) (0,1)) t :=
      ((cA s hs t).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
    exact periodic_displacement_of_circle_injection oneTurn (continuous_iff_continuousAt.mpr (fun t => (da t).continuousAt))
      (strictMono_of_deriv_pos (fun t => (da t).deriv ▸ aPos s hs t)) (inj s hs) (unit s hs) (ea s hs)
  · intro s hs t
    have de : fderiv ℝ d (s,t) = _ :=
      (((cA s hs t).differentiableAt (by simp)).hasFDerivAt.fun_sub hasFDerivAt_snd).fderiv
    rw [de]
    change 0 < 1 + (fderiv ℝ A (s,t) (0,1) - 1)
    linarith [aPos s hs t]
  · intro s hs t
    rw [← ea s hs t]
    change exp (↑(A (s,t)-t)*I) * exp ((t:ℂ)*I) = exp (↑(A (s,t))*I)
    rw [← exp_add, ofReal_sub, sub_mul, sub_add_cancel]

/-- On a connected portion of an edge with constant normal data, rescaling
the normal radius resizes the entire constructed disk map by the same factor. -/
def RespectsDiskRescaling (U : Set S) (G : S × ℂ → ℂ) (w : S → ℝ) (F : S × ℂ → S × ℂ) : Prop :=
  ∀ V : Set S, IsPreconnected V → V ⊆ U →
    (∀ s ∈ V, ∀ s' ∈ V, ∀ z, G (s,z) = G (s',z)) →
    ∀ s ∈ V, ∀ s' ∈ V, ∀ r : ℝ, 0 < r → w s' = r*w s →
      ∀ z : ℂ, F (s',r • z) = (s',r • (F (s,z)).2)

/-- Fill a family of orientation-preserving, norm-preserving homogeneous
normal maps, fixing its outer region and using the identity on the inner half
of disks of a prescribed smooth radius. -/
theorem fill_angular_disks (oneTurn : CircleLiftPeriod) {U : Set S} (ho : IsOpen U)
    (hsc : IsSimplyConnected (U ×ˢ (univ : Set ℝ))) {G : S × ℂ → ℂ}
    (smooth : ∀ s ∈ U, ∀ z, ‖z‖ = 1 → ContDiffAt ℝ ∞ G (s,z))
    (unit : ∀ s ∈ U, ∀ z, ‖z‖ = 1 → ‖G (s,z)‖ = 1)
    (inj : ∀ s ∈ U, InjOn (fun z => G (s,z)) {z | ‖z‖ = 1})
    (pos : ∀ s ∈ U, ∀ t, 0 < fiberAngularSpeed G s t)
    (hom : ∀ s ∈ U, ∀ r : ℝ, 0 < r → ∀ z, G (s,r • z) = r • G (s,z))
    (w : S → ℝ) (hw : ∀ s ∈ U, 0 < w s ∧ ContDiffAt ℝ ∞ w s) :
    ∃ F : S × ℂ → S × ℂ, (∀ p, p.1 ∈ U → ContDiffAt ℝ ∞ F p ∧ Injective (fderiv ℝ F p)) ∧
      (∀ p, p.1 ∈ U → 2*‖p.2‖ ≤ w p.1 → F p = p) ∧
      (∀ p, p.1 ∈ U → w p.1 ≤ ‖p.2‖ → F p = (p.1,G p)) ∧
      (∀ p, (F p).1 = p.1 ∧ ‖(F p).2‖ = ‖p.2‖) ∧ RespectsDiskRescaling U G w F := by
  obtain ⟨d,ds,per,positive,endpt⟩ := smooth_circle_displacement oneTurn ho hsc smooth unit inj pos
  refine ⟨capDiskRotation (polarPhase d) w, fun p hs => cap_periodic_angle p (hw _ hs).1 (hw _ hs).2
    (ds _ hs) (positive _ hs) (Filter.Eventually.mono (ho.mem_nhds hs) per), ?_, ?_, ?_, ?_⟩
  · exact fun p hs => capDiskRotation_inner _ (hw _ hs).1
  · intro p hs hout
    have hn : 0 < ‖p.2‖ := (hw _ hs).1.trans_le hout
    rw [capDiskRotation_outer _ (hw _ hs).1 hout]
    apply Prod.ext
    · rfl
    change circleRotation (d (p.1,arg p.2)) * p.2 = G p
    have polar : ‖p.2‖ • circleRotation (arg p.2) = p.2 := norm_mul_exp_arg_mul_I _
    calc
      _ = ‖p.2‖ • (circleRotation (d (p.1,arg p.2)) * circleRotation (arg p.2)) := by rw [← mul_smul_comm, polar]
      _ = ‖p.2‖ • G (p.1,circleRotation (arg p.2)) := congrArg _ (endpt p.1 hs _)
      _ = G p := by rw [← hom _ hs _ hn, polar]
  · intro p
    exact ⟨rfl, by change ‖circleRotation _ * p.2‖ = _; rw [Complex.norm_mul, circleRotation_norm, one_mul]⟩
  · intro V hc hVU fixed s hs s' hs' r hr hw' z
    apply capDiskRotation_rescale s s' hr hw' z
    have hd : ContinuousOn (fun b => d (b,arg z)) V := fun b hb =>
      ((ds b (hVU hb) (arg z)).continuousAt.comp (f := fun x : S => (x,arg z))
        (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
    have constant (b : S) (hb : b ∈ V) (b' : S) (hb' : b' ∈ V) :
        Circle.exp (d (b,arg z)) = Circle.exp (d (b',arg z)) := by
      apply Subtype.ext
      change circleRotation (d (b,arg z)) = circleRotation (d (b',arg z))
      apply mul_right_cancel₀ (show circleRotation (arg z) ≠ 0 from exp_ne_zero _)
      exact (endpt b (hVU hb) _).trans ((fixed b hb b' hb' _).trans (endpt b' (hVU hb') _).symm)
    change d (s',arg (r • z)) = d (s,arg z)
    rw [Complex.real_smul, arg_real_mul z hr]
    exact Circle.isCoveringMap_exp.constOn_of_comp hc hd constant hs' hs

end Submission.Lib.SmoothNormalDisks

namespace Submission.Lib.SmoothNormalDisks

open Function Complex Set Filter
open scoped Topology ContDiff

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]

noncomputable def dilateFibers (k : S × ℂ → ℝ) (p : S × ℂ) : S × ℂ := (p.1,k p • p.2)

/-- A positive dilation of a normal complex line is regular when its
radial derivative is nonnegative, even in a smoothly varying family. -/
theorem dilateFibers_regular {k : S × ℂ → ℝ} {p : S × ℂ} (sk : ContDiffAt ℝ ∞ k p)
    (hp : 0 < k p) (hd : 0 ≤ fderiv ℝ k p (0,p.2)) :
    ContDiffAt ℝ ∞ (dilateFibers k) p ∧ Injective (fderiv ℝ (dilateFibers k) p) := by
  refine ⟨contDiffAt_fst.prodMk (sk.smul contDiffAt_snd), ?_⟩
  have dk := (sk.differentiableAt (by simp)).hasFDerivAt
  have df := hasFDerivAt_fst (𝕜 := ℝ) (p := p) |>.prodMk (dk.fun_smul hasFDerivAt_snd)
  rw [show fderiv ℝ (dilateFibers k) p = _ from df.fderiv, injective_iff_map_eq_zero]
  intro v hv
  let B := fderiv ℝ k p
  let T : S × ℂ := (0,p.2)
  have h₁ : v.1 = 0 := congrArg Prod.fst hv
  have h₂ : k p • v.2 + B v • p.2 = 0 := congrArg Prod.snd hv
  have he : k p • v + B v • T = 0 := Prod.ext (by change k p • v.1 + B v • (0:S) = 0; simp [h₁]) h₂
  have eq := congrArg B he
  simp only [map_add,map_smul,map_zero,smul_eq_mul] at eq
  have h : (k p+B T)*B v = 0 := by linarith
  have hz := (mul_eq_zero.mp h).resolve_left (add_pos_of_pos_of_nonneg hp hd).ne'
  rw [hz, zero_smul, add_zero] at he
  exact (smul_eq_zero.mp he).resolve_left hp.ne'

noncomputable def capDiskGain (m : ℝ) (w : S → ℝ) (a : S × ℂ → ℝ) (p : S × ℂ) : ℝ :=
  m + diskCutoff w p * (a p-m)

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem capDiskGain_inner {w : S → ℝ} (m : ℝ) (a : S × ℂ → ℝ) {p : S × ℂ}
    (hp : 0 < w p.1) (hin : 2*‖p.2‖ ≤ w p.1) : capDiskGain m w a p = m := by
  simp [capDiskGain, diskCutoff_zero hp hin]

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem capDiskGain_outer {w : S → ℝ} (m : ℝ) (a : S × ℂ → ℝ) {p : S × ℂ}
    (hp : 0 < w p.1) (hout : w p.1 ≤ ‖p.2‖) : capDiskGain m w a p = a p := by
  simp [capDiskGain, diskCutoff_one hp hout]

/-- Smooth a direction-dependent radial gain in disks of prescribed radius,
starting at a positive lower bound so the radial maps remain increasing. -/
theorem capDiskGain_regular {w : S → ℝ} {a : S × ℂ → ℝ} {m : ℝ} (hm : 0 < m)
    (p : S × ℂ) (hp : 0 < w p.1) (hw : ContDiffAt ℝ ∞ w p.1)
    (sa : p.2 ≠ 0 → ContDiffAt ℝ ∞ a p ∧ m ≤ a p)
    (hom : ∀ t : ℝ, 0 < t → a (p.1,t • p.2) = a p) :
    ContDiffAt ℝ ∞ (dilateFibers (capDiskGain m w a)) p ∧
      Injective (fderiv ℝ (dilateFibers (capDiskGain m w a)) p) := by
  let k := capDiskGain m w a
  have cw := hw.continuousAt.comp (continuousAt_fst (p := p))
  by_cases hz : p.2 = 0
  · have inDisk : ∀ᶠ q : S × ℂ in 𝓝 p, 2*‖q.2‖ < w q.1 :=
      (continuousAt_const.mul continuous_snd.continuousAt.norm).eventually_lt cw (by simpa [hz] using hp)
    have eq : k =ᶠ[𝓝 p] fun _ => m := by
      filter_upwards [inDisk, continuousAt_const.eventually_lt cw hp] with q hi hpos
      exact capDiskGain_inner m a hpos hi.le
    apply dilateFibers_regular (contDiffAt_const.congr_of_eventuallyEq eq)
    · exact eq.self_of_nhds ▸ hm
    · rw [hz]
      exact le_of_eq (map_zero _).symm
  · obtain ⟨asc, lower⟩ := sa hz
    have qSmooth : ContDiffAt ℝ ∞ (diskCutoff w) p :=
      Real.smoothTransition.contDiffAt.comp p
        (((contDiffAt_const.mul (contDiffAt_snd.norm ℝ hz)).div (hw.comp p contDiffAt_fst) hp.ne').sub contDiffAt_const)
    have sk : ContDiffAt ℝ ∞ k p := contDiffAt_const.add (qSmooth.mul (asc.sub contDiffAt_const))
    have kp : 0 < k p := add_pos_of_pos_of_nonneg hm
      (mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr lower))
    apply dilateFibers_regular sk kp
    let b (t : ℝ) := m + Real.smoothTransition (2*(t*‖p.2‖)/w p.1-1)*(a p-m)
    have mono : Monotone b := by
      intro r t h
      dsimp [b]
      apply add_le_add_right
      apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr lower)
      apply Real.smoothTransition.monotone
      gcongr
    have eq : b =ᶠ[𝓝 (1:ℝ)] fun t => k (p.1,t • p.2) := by
      filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with t ht
      change b t = m + Real.smoothTransition (2*‖t • p.2‖/w p.1-1)*(a (p.1,t • p.2)-m)
      rw [hom t ht, norm_smul, Real.norm_of_nonneg ht.le]
    have line : HasDerivAt (fun t : ℝ => (p.1,t • p.2)) (0,p.2) 1 :=
      (hasDerivAt_const _ _).prodMk (((hasDerivAt_id' (1:ℝ)).smul_const p.2).congr_deriv (one_smul ℝ _))
    have d := (sk.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 1 line (by simp)
    have pos := mono.deriv_nonneg (x := 1)
    rw [eq.deriv_eq] at pos
    exact d.deriv ▸ pos

end Submission.Lib.SmoothNormalDisks

namespace Submission.Lib.SmoothNormalDisks

open Function Complex Set Filter
open scoped Topology ContDiff

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]

noncomputable def normalGain (G : S × ℂ → ℂ) (p : S × ℂ) : ℝ := ‖G p‖ / ‖p.2‖

noncomputable def normalDirection (G : S × ℂ → ℂ) (p : S × ℂ) : ℂ := (normalGain G p)⁻¹ • G p

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
/-- A positive homogeneous family splits into a radial gain and a
norm-preserving angular family. The angular map on the unit circle is
injective when the entire homogeneous map is injective. -/
private theorem normalDirection_inj {G : S × ℂ → ℂ} {s : S}
    (ig : Injective (fun z => G (s,z))) (gain : ∀ z, ‖z‖ = 1 → 0 < normalGain G (s,z))
    (hom : ∀ r : ℝ, 0 < r → ∀ z, G (s,r • z) = r • G (s,z)) :
    InjOn (fun z => normalDirection G (s,z)) {z | ‖z‖ = 1} := by
  intro z hz y hy eq
  change ‖z‖ = 1 at hz
  change ‖y‖ = 1 at hy
  have az := gain z hz
  have ay := gain y hy
  let r := normalGain G (s,z) / normalGain G (s,y)
  have hr : 0 < r := div_pos az ay
  have he : z = r • y := ig (by
    change G (s,z) = G (s,r • y)
    rw [hom r hr y]
    have h := congrArg (fun v : ℂ => normalGain G (s,z) • v) eq
    change normalGain G (s,z) • ((normalGain G (s,z))⁻¹ • G (s,z)) =
      normalGain G (s,z) • ((normalGain G (s,y))⁻¹ • G (s,y)) at h
    simpa only [smul_smul, mul_inv_cancel₀ az.ne', one_smul, r, div_eq_mul_inv] using h)
  have er := congrArg norm he
  simp only [hz, norm_smul, Real.norm_of_nonneg hr.le, hy, mul_one] at er
  rwa [← er, one_smul] at he

/-- Fill an orientation-preserving family of positively homogeneous normal
maps. It can change radius as well as angle. The cap is linear on the inner
half of each disk and agrees with the supplied family outside the disk. -/
theorem fill_homogeneous_normal_disks (oneTurn : CircleLiftPeriod) {U : Set S} (ho : IsOpen U)
    (hsc : IsSimplyConnected (U ×ˢ (univ : Set ℝ))) {G : S × ℂ → ℂ}
    (smooth : ∀ s ∈ U, ∀ z ≠ 0, ContDiffAt ℝ ∞ G (s,z))
    (inj : ∀ s ∈ U, Injective (fun z => G (s,z)))
    (hom : ∀ s ∈ U, ∀ r : ℝ, 0 < r → ∀ z, G (s,r • z) = r • G (s,z))
    {m : ℝ} (hm : 0 < m) (lower : ∀ s ∈ U, ∀ z, m*‖z‖ ≤ ‖G (s,z)‖)
    (pos : ∀ s ∈ U, ∀ t, 0 < fiberAngularSpeed (normalDirection G) s t)
    (w : S → ℝ) (hw : ∀ s ∈ U, 0 < w s ∧ ContDiffAt ℝ ∞ w s) :
    ∃ F : S × ℂ → S × ℂ, (∀ p, p.1 ∈ U → ContDiffAt ℝ ∞ F p ∧ Injective (fderiv ℝ F p)) ∧
      (∀ p, p.1 ∈ U → 2*‖p.2‖ ≤ w p.1 → F p = (p.1,m • p.2)) ∧
      (∀ p, p.1 ∈ U → w p.1 ≤ ‖p.2‖ → F p = (p.1,G p)) ∧ (∀ p, (F p).1 = p.1) ∧
      RespectsDiskRescaling U G w F := by
  let a := normalGain G
  let B := normalDirection G
  have gain (s) (hs : s ∈ U) (z : ℂ) (hz : z ≠ 0) : m ≤ a (s,z) :=
    (le_div_iff₀ (norm_pos_iff.mpr hz)).mpr (lower s hs z)
  have nonz (s) (hs : s ∈ U) (z : ℂ) (hz : z ≠ 0) : G (s,z) ≠ 0 :=
    norm_pos_iff.mp ((mul_pos hm (norm_pos_iff.mpr hz)).trans_le (lower s hs z))
  have smoothA (s) (hs : s ∈ U) (z : ℂ) (hz : z ≠ 0) : ContDiffAt ℝ ∞ a (s,z) :=
    ((smooth s hs z hz).norm ℝ (nonz s hs z hz)).div (contDiffAt_snd.norm ℝ hz) (norm_ne_zero_iff.mpr hz)
  have homA (s) (hs : s ∈ U) (t : ℝ) (ht : 0 < t) (z : ℂ) : a (s,t • z) = a (s,z) := by
    change ‖G (s,t • z)‖ / ‖t • z‖ = _
    rw [hom s hs t ht, norm_smul, norm_smul, mul_div_mul_left _ _ (norm_ne_zero_iff.mpr ht.ne')]
    rfl
  have homB (s) (hs : s ∈ U) (t : ℝ) (ht : 0 < t) (z : ℂ) : B (s,t • z) = t • B (s,z) := by
    change (a (s,t • z))⁻¹ • G (s,t • z) = t • ((a (s,z))⁻¹ • G (s,z))
    rw [homA s hs t ht, hom s hs t ht, smul_comm]
  have oneNe (z : ℂ) (h : ‖z‖ = 1) : z ≠ 0 := norm_ne_zero_iff.mp (h ▸ one_ne_zero)
  have smoothB (s) (hs : s ∈ U) (z) (hz : ‖z‖ = 1) : ContDiffAt ℝ ∞ B (s,z) :=
    ((smoothA s hs z (oneNe z hz)).inv (hm.trans_le (gain s hs z (oneNe z hz))).ne').smul
      (smooth s hs z (oneNe z hz))
  have unitB (s) (hs : s ∈ U) (z) (hz : ‖z‖ = 1) : ‖B (s,z)‖ = 1 := by
    change ‖(‖G (s,z)‖/‖z‖)⁻¹ • G (s,z)‖ = 1
    rw [hz, div_one, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (nonz s hs z (oneNe z hz)))]
  have injB (s) (hs : s ∈ U) := normalDirection_inj (inj s hs)
    (fun z hz => hm.trans_le (gain s hs z (oneNe z hz))) (hom s hs)
  obtain ⟨H, Hreg, inner, outer, coord, Hscale⟩ := fill_angular_disks oneTurn ho hsc smoothB unitB injB pos homB
    (fun s => m*w s) (fun s hs => ⟨mul_pos hm (hw s hs).1, contDiffAt_const.mul (hw s hs).2⟩)
  let k := capDiskGain m w a
  let R := dilateFibers k
  have regR (p : S × ℂ) (hs : p.1 ∈ U) := capDiskGain_regular hm p (hw _ hs).1 (hw _ hs).2
    (fun hz => ⟨smoothA _ hs _ hz, gain _ hs _ hz⟩) (fun r hr => homA _ hs r hr _)
  refine ⟨H ∘ R, ?_, ?_, ?_, fun p => (coord (R p)).1, ?_⟩
  · intro p hs
    obtain ⟨sr, ir⟩ := regR p hs
    obtain ⟨sh, ih⟩ := Hreg (R p) hs
    exact ⟨sh.comp p sr, by rw [fderiv_comp p (sh.differentiableAt (by simp)) (sr.differentiableAt (by simp))]; exact ih.comp ir⟩
  · intro p hs h
    have kr := capDiskGain_inner m a (hw _ hs).1 h
    have e : R p = (p.1,m • p.2) := Prod.ext rfl (congrArg (fun t : ℝ => t • p.2) kr)
    rw [comp_apply, e]
    apply inner (p.1,m • p.2) hs
    change 2*‖m • p.2‖ ≤ m*w p.1
    rw [norm_smul, Real.norm_of_nonneg hm.le, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h hm.le
  · intro p hs h
    have zne := norm_pos_iff.mp ((hw _ hs).1.trans_le h)
    have lowerA := gain _ hs p.2 zne
    have aPos := hm.trans_le lowerA
    have kr := capDiskGain_outer m a (hw _ hs).1 h
    have e : R p = (p.1,a p • p.2) := Prod.ext rfl (congrArg (fun t : ℝ => t • p.2) kr)
    rw [comp_apply, e, outer (p.1,a p • p.2) hs]
    · apply Prod.ext
      · rfl
      change B (p.1,a p • p.2) = G p
      rw [homB _ hs _ aPos]
      change a p • ((a p)⁻¹ • G p) = G p
      rw [smul_smul, mul_inv_cancel₀ aPos.ne', one_smul]
    · change m * w p.1 ≤ ‖a p • p.2‖
      rw [norm_smul, Real.norm_of_nonneg aPos.le]
      exact mul_le_mul lowerA h (hw _ hs).1.le aPos.le
  · intro V hc hVU fixed s hs s' hs' r hr equalWidth z
    have fixedA (b : S) (hb : b ∈ V) (b' : S) (hb' : b' ∈ V) (z : ℂ) : a (b,z) = a (b',z) := by
      change ‖G (b,z)‖/‖z‖ = ‖G (b',z)‖/‖z‖
      rw [fixed b hb b' hb']
    have fixedB (b : S) (hb : b ∈ V) (b' : S) (hb' : b' ∈ V) (z : ℂ) : B (b,z) = B (b',z) := by
      change (a (b,z))⁻¹ • G (b,z) = (a (b',z))⁻¹ • G (b',z)
      rw [fixedA b hb b' hb', fixed b hb b' hb']
    have sameK : k (s',r • z) = k (s,z) := by
      change m + diskCutoff w (s',r • z)*(a (s',r • z)-m) = m + diskCutoff w (s,z)*(a (s,z)-m)
      rw [diskCutoff_rescale s s' hr equalWidth, homA _ (hVU hs') _ hr, fixedA s' hs' s hs]
    have sameR : R (s',r • z) = (s',r • (R (s,z)).2) := by
      apply Prod.ext
      · rfl
      change k (s',r • z) • (r • z) = r • (k (s,z) • z)
      rw [sameK, smul_comm]
    change H (R (s',r • z)) = (s',r • (H (R (s,z))).2)
    rw [sameR]
    exact Hscale V hc hVU fixedB s hs s' hs' r hr (by change m*w s' = r*(m*w s); rw [equalWidth,mul_left_comm]) _

end Submission.Lib.SmoothNormalDisks
