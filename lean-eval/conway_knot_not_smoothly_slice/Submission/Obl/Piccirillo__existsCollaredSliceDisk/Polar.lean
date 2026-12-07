import Submission.Lib.SliceHandle
import Submission.Obl.Piccirillo__sliceOfTraceEmbedding.Coordinates

namespace Submission.Obl.Piccirillo__existsCollaredSliceDisk

open Submission.Lib.KnotTrace LeanEval.KnotTheory Set Function Filter
open Submission.Obl.Piccirillo__sliceOfTraceEmbedding
open scoped Topology ContDiff

noncomputable section

def unitVec (s : ℝ) : Plane := (Real.cos s, Real.sin s)
def polar (z : Plane) : Plane := z.1 • unitVec z.2
def angleOf (p : Plane) := Complex.arg (⟨p.1,p.2⟩ : ℂ)
def direction (p : Plane) := (radius p)⁻¹ • p

theorem radius_nonneg (p : Plane) : 0 ≤ radius p := Real.sqrt_nonneg _
theorem radius_sq (p : Plane) : radius p ^ 2 = p.1^2 + p.2^2 := Real.sq_sqrt (by positivity)
theorem radius_zero : radius 0 = 0 := by norm_num [radius]
theorem radius_eq_zero {p : Plane} : radius p = 0 ↔ p = 0 := by
  constructor
  · intro h
    have e := radius_sq p
    rw [h] at e
    exact Prod.ext (by change p.1 = 0; nlinarith [sq_nonneg p.2])
      (by change p.2 = 0; nlinarith [sq_nonneg p.1])
  · rintro rfl
    exact radius_zero

theorem mem_disk {p : Plane} : p ∈ disk2 ↔ radius p ≤ 1 := by
  change p.1^2 + p.2^2 ≤ 1 ↔ _
  rw [← radius_sq]
  constructor <;> intro h <;> nlinarith [radius_nonneg p]
theorem mem_circle {p : Plane} : p ∈ circle1 ↔ radius p = 1 := Real.sqrt_eq_one.symm

theorem radius_cont : Continuous radius := by unfold radius; fun_prop
theorem radius_smooth {p : Plane} (hp : 0 < radius p) : ContDiffAt ℝ ∞ radius p := by
  apply ContDiffAt.sqrt (by fun_prop)
  nlinarith [radius_sq p, sq_pos_of_pos hp]

theorem radius_smul (a : ℝ) (p : Plane) : radius (a • p) = |a| * radius p := by
  change Real.sqrt ((a*p.1)^2+(a*p.2)^2) = _
  rw [mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]
  rfl

theorem radius_unit (s : ℝ) : radius (unitVec s) = 1 :=
  mem_circle.mp (Real.cos_sq_add_sin_sq _)
theorem radius_polar {r : ℝ} (hr : 0 ≤ r) (s : ℝ) : radius (polar (r,s)) = r := by
  simp [polar, radius_smul, radius_unit, abs_of_nonneg hr]

theorem polar_angle (p : Plane) : polar (radius p, angleOf p) = p := by
  have hn : radius p = ‖(⟨p.1,p.2⟩ : ℂ)‖ := by simp [radius, Complex.norm_def, sq]
  exact Prod.ext (hn ▸ Complex.norm_mul_cos_arg _) (hn ▸ Complex.norm_mul_sin_arg _)

theorem direction_polar {r : ℝ} (hr : 0 < r) (s : ℝ) : direction (polar (r,s)) = unitVec s := by
  rw [direction, radius_polar hr.le]
  simp [polar, smul_smul, hr.ne']

theorem direction_mem {p : Plane} (hp : 0 < radius p) : direction p ∈ circle1 := by
  rw [← polar_angle p, direction_polar hp]
  exact mem_circle.mpr (radius_unit _)

theorem smul_direction (p : Plane) : radius p • direction p = p := by
  by_cases h : radius p = 0
  · simp [radius_eq_zero.mp h, radius_zero, direction]
  · simp [direction, smul_smul, h]

theorem unit_of_mem {p : Plane} (hp : p ∈ circle1) : unitVec (angleOf p) = p := by
  simpa [polar, mem_circle.mp hp] using polar_angle p

theorem direction_smooth {p : Plane} (hp : 0 < radius p) : ContDiffAt ℝ ∞ direction p :=
  ((radius_smooth hp).inv hp.ne').smul contDiffAt_id

theorem circle_compact : IsCompact circle1 := by
  apply Submission.Lib.SliceHandle.disk2_compact.of_isClosed_subset
  · exact isClosed_eq (f := fun p : Plane => p.1^2+p.2^2) (by fun_prop) continuous_const
  · intro p hp
    exact mem_disk.mpr (mem_circle.mp hp).le

/-- A neighborhood of the unit circle contains a uniform radial band. -/
theorem uniform_band {P : Plane → Prop} (h : ∀ p ∈ circle1, ∀ᶠ x in 𝓝 p, P x) :
    ∃ ε > 0, ∀ p, |radius p - 1| < ε → P p := by
  have e : ∀ᶠ r : ℝ in 𝓝 1, ∀ p ∈ circle1, P (r • p) := by
    apply circle_compact.eventually_forall_of_forall_eventually
    intro p hp
    apply (continuous_fst.smul continuous_snd : Continuous (fun z : ℝ × Plane => z.1 • z.2)).continuousAt
      (x := (1,p))
    change ∀ᶠ x in 𝓝 ((1:ℝ) • p), P x
    simpa using h p hp
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp e
  refine ⟨min ε 1, lt_min hε zero_lt_one, fun p hp => ?_⟩
  have ht := lt_min_iff.mp hp
  have hr : 0 < radius p := by linarith [(abs_lt.mp ht.2).1]
  simpa only [smul_direction] using he (show radius p ∈ Metric.ball 1 ε from ht.1)
    (direction p) (direction_mem hr)

theorem polar_smooth : ContDiff ℝ ∞ polar := by unfold polar unitVec; fun_prop

theorem polar_reg {z : Plane} (hz : z.1 ≠ 0) : RegularAt polar z := by
  refine ⟨polar_smooth.contDiffAt, ?_⟩
  change Injective (fderiv ℝ polarCoord.symm z)
  rw [(hasFDerivAt_polarCoord_symm z).fderiv]
  exact ((fderivPolarCoordSymm z).toLinearMap.equivOfDetNeZero
    ((det_fderivPolarCoordSymm z).trans_ne hz)).injective

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Regularity can be checked before a local change of plane coordinates. -/
theorem regular_of_coords {f : Plane → E} {g : Plane → Plane} {p : Plane}
    (hg : RegularAt g p) (hc : RegularAt (f ∘ g) p) : RegularAt f (g p) := by
  let e := ContinuousLinearEquiv.ofBijective (fderiv ℝ g p) (LinearMap.ker_eq_bot.mpr hg.inj)
    (LinearMap.range_eq_top.mpr (LinearMap.surjective_of_injective (f := (fderiv ℝ g p).toLinearMap) hg.inj))
  have hd : HasFDerivAt g (e : Plane →L[ℝ] Plane) p :=
    (hg.smooth.differentiableAt (by simp)).hasFDerivAt
  let L := hg.smooth.localInverse hd (by simp)
  have hL : ContDiffAt ℝ ∞ L (g p) := hg.smooth.to_localInverse hd (by simp)
  have he := hg.smooth.hasStrictFDerivAt hd (by simp)
  have hr : g ∘ L =ᶠ[𝓝 (g p)] id := he.eventually_right_inverse
  have hLp : L (g p) = p := he.eventually_left_inverse.self_of_nhds
  have reg : RegularAt L (g p) := regularAt_of_leftInverse hL (g := g)
    (by rw [hLp]; exact hg.smooth.differentiableAt (by simp)) hr
  have hc' : RegularAt (f ∘ g) (L (g p)) := hLp.symm ▸ hc
  apply (hc'.comp reg).congr
  exact hr.mono fun y hy => congrArg f hy.symm

/-- A triangular coordinate map has full rank if its varying first coordinate has
nonzero derivative along lines of constant second coordinate. -/
theorem triangular_fst {K : Plane → ℝ} {p : Plane} (hs : ContDiffAt ℝ ∞ K p)
    (hd : deriv (fun r => K (r,p.2)) p.1 ≠ 0) :
    RegularAt (fun z : Plane => (K z, z.2)) p := by
  have hK := (hs.differentiableAt (by simp)).hasFDerivAt
  have d := (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have hval : deriv (fun r => K (r,p.2)) p.1 = fderiv ℝ K p (1,0) := (hK.comp_hasDerivAt p.1 d).deriv
  refine ⟨hs.prodMk contDiffAt_snd, ?_⟩
  rw [(hK.prodMk hasFDerivAt_snd).fderiv]
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨x,y⟩ h
  change (fderiv ℝ K p (x,y),y) = (0,0) at h
  obtain ⟨eq,rfl⟩ := Prod.mk.inj h
  rw [show (x,(0:ℝ)) = x • ((1,0) : Plane) by simp, map_smul, smul_eq_mul] at eq
  rw [hval] at hd
  simp [(mul_eq_zero.mp eq).resolve_right hd]

theorem triangular_snd {K : Plane → ℝ} {p : Plane} (hs : ContDiffAt ℝ ∞ K p)
    (hd : deriv (fun s => K (p.1,s)) p.2 ≠ 0) :
    RegularAt (fun z : Plane => (z.1, K z)) p := by
  have hK := (hs.differentiableAt (by simp)).hasFDerivAt
  have d := (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have hval : deriv (fun s => K (p.1,s)) p.2 = fderiv ℝ K p (0,1) := (hK.comp_hasDerivAt p.2 d).deriv
  refine ⟨contDiffAt_fst.prodMk hs, ?_⟩
  rw [(hasFDerivAt_fst.prodMk hK).fderiv]
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨x,y⟩ h
  change (x,fderiv ℝ K p (x,y)) = (0,0) at h
  obtain ⟨rfl,eq⟩ := Prod.mk.inj h
  rw [show ((0:ℝ),y) = y • ((0,1) : Plane) by simp, map_smul, smul_eq_mul] at eq
  rw [hval] at hd
  simp [(mul_eq_zero.mp eq).resolve_right hd]

/-- Smooth monotone cutoff from zero at a to one at b. -/
def step (a b x : ℝ) := Real.smoothTransition ((x-a)/(b-a))

theorem step_smooth (a b : ℝ) : ContDiff ℝ ∞ (step a b) := by unfold step; fun_prop

theorem step_range (a b x : ℝ) : step a b x ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem step_zero {a b x : ℝ} (hab : a < b) (h : x ≤ a) : step a b x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr hab.le))

theorem step_one {a b x : ℝ} (hab : a < b) (h : b ≤ x) : step a b x = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr hab)).mpr (by linarith))

theorem step_mono {a b : ℝ} (hab : a < b) : Monotone (step a b) := by
  intro x y h
  exact Real.smoothTransition.monotone (by gcongr)

end
end Submission.Obl.Piccirillo__existsCollaredSliceDisk
