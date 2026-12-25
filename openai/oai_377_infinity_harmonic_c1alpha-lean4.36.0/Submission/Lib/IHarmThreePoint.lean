import Submission.Lib.IHarmCalculus

/-!
# Calculus for the three-point flatness test

Radial concavity, exact second variations and their bounds, and the first derivative
of the localized test in arbitrary continuous linear coordinates.

Adapted from: here:root
Written from Proposition 2.5 of the supplied flatness section.
-/


open Filter
open scoped Topology

set_option backward.isDefEq.respectTransparency false

namespace Submission.Lib.IHarmThreePoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The moving midpoint penalty's second variation in paper Proposition 2.5. -/
lemma deriv2_midpoint_penalty (h w : E) (r v : ℝ) (hr : r ≠ 0) :
    deriv (deriv (fun t : ℝ => ‖h + t • w‖ ^ 2 / (r + t * v) ^ 2)) 0 =
      2 * ‖w‖ ^ 2 / r ^ 2 - 8 * v * inner ℝ h w / r ^ 3 +
        6 * v ^ 2 * ‖h‖ ^ 2 / r ^ 4 := by
  let A : ℝ → ℝ := fun t => ‖h + t • w‖ ^ 2
  let A' : ℝ → ℝ := fun t => 2 * inner ℝ h w + 2 * t * ‖w‖ ^ 2
  let D : ℝ → ℝ := fun t => r + t * v
  let B : ℝ → ℝ := fun t => (D t)⁻¹ ^ 2
  let B' : ℝ → ℝ := fun t => -2 * v * (D t)⁻¹ ^ 3
  let Q : ℝ → ℝ := fun t => A t * B t
  have hD (t : ℝ) : HasDerivAt D v t := by
    simpa only [D, id_eq, one_mul] using ((hasDerivAt_id t).mul_const v).const_add r
  have hA (t : ℝ) : HasDerivAt A (A' t) t := by
    have hvec : HasDerivAt (fun s : ℝ => h + s • w) w t := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const w).const_add h
    convert hvec.norm_sq using 1
    dsimp only [A']
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    ring
  have hA' : HasDerivAt A' (2 * ‖w‖ ^ 2) 0 := by
    convert ((hasDerivAt_id (0 : ℝ)).const_mul (2 * ‖w‖ ^ 2)).const_add (2 * inner ℝ h w)
      using 1 <;> (try funext t) <;> (try dsimp [A']) <;> ring
  have hB (t : ℝ) (ht : D t ≠ 0) : HasDerivAt B (B' t) t := by
    convert ((hD t).inv ht).pow 2 using 1
    dsimp only [B']
    simp only [Pi.inv_apply, inv_eq_one_div]
    field_simp [ht]
    ring_nf
    field_simp [ht]
  have hNZ0 : D 0 ≠ 0 := by simpa only [D, zero_mul, add_zero] using hr
  have hB' : HasDerivAt B' (6 * v ^ 2 / r ^ 4) 0 := by
    convert (((hD 0).inv hNZ0).pow 3).const_mul (-2 * v) using 1
    dsimp only [D]
    simp only [Pi.inv_apply, zero_mul, add_zero, inv_eq_one_div]
    field_simp [hr]
    ring_nf
    field_simp [hr]
  have hNZ : ∀ᶠ t in 𝓝 (0 : ℝ), D t ≠ 0 :=
    (hD 0).continuousAt.eventually (isClosed_singleton.isOpen_compl.mem_nhds
      (by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hNZ0))
  have hQder : deriv Q =ᶠ[𝓝 (0 : ℝ)]
      fun t => A' t * B t + A t * B' t := by
    filter_upwards [hNZ] with t ht
    change deriv (A * B) t = A' t * B t + A t * B' t
    exact ((hA t).mul (hB t ht)).deriv
  have hsec := (hA'.mul (hB 0 hNZ0)).add ((hA 0).mul hB')
  have heq : (fun t : ℝ => ‖h + t • w‖ ^ 2 / (r + t * v) ^ 2) = Q := by
    funext t
    simp only [Q, A, B, D, div_eq_mul_inv, inv_pow]
  rw [heq, hQder.deriv_eq]
  convert hsec.deriv using 1
  dsimp only [A, A', B, B', D]
  simp only [zero_smul, add_zero, zero_mul, mul_zero]
  field_simp [hr]
  ring


lemma deriv2_mul {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    deriv (deriv (fun t => f t * g t)) x =
      deriv (deriv f) x * g x + 2 * deriv f x * deriv g x + f x * deriv (deriv g) x := by
  have h := iteratedDeriv_mul hf hg
  norm_num [Finset.sum_range_succ, iteratedDeriv_succ, iteratedDeriv_zero] at h
  convert h using 1 <;> ring

noncomputable def flatnessRadial (r : ℝ) : ℝ := r - r * Real.sqrt r / 8

lemma contDiffAt_flatnessRadial {r : ℝ} (hr : 0 < r) :
    ContDiffAt ℝ 2 flatnessRadial r :=
  contDiffAt_id.sub ((contDiffAt_id.mul (contDiffAt_id.sqrt hr.ne')).div_const 8)

lemma hasDerivAt_flatnessRadial {r : ℝ} (hr : 0 < r) :
    HasDerivAt flatnessRadial (1 - 3 * Real.sqrt r / 16) r := by
  have hs : Real.sqrt r ≠ 0 := (Real.sqrt_pos.2 hr).ne'
  convert (hasDerivAt_id r).sub
    (((hasDerivAt_id r).mul (Real.hasDerivAt_sqrt hr.ne')).div_const 8) using 1
  · rfl
  · simp only [id_eq, one_mul]
    field_simp [hs]
    nlinarith [Real.sq_sqrt hr.le]

lemma hasDerivAt_deriv_flatnessRadial {r : ℝ} (hr : 0 < r) :
    HasDerivAt (deriv flatnessRadial) (-3 / (32 * Real.sqrt r)) r := by
  have heq : deriv flatnessRadial =ᶠ[𝓝 r] fun t => 1 - 3 * Real.sqrt t / 16 := by
    filter_upwards [isOpen_Ioi.mem_nhds (by simpa using hr)] with t ht
    exact (hasDerivAt_flatnessRadial (by simpa using ht)).deriv
  have h := (Real.hasDerivAt_sqrt hr.ne').const_mul 3
  have hh := (h.div_const 16).const_sub 1
  convert hh.congr_of_eventuallyEq heq using 1 <;> ring

lemma deriv2_flatnessRadial {r : ℝ} (hr : 0 < r) :
    deriv (deriv flatnessRadial) r = -3 / (32 * Real.sqrt r) :=
  (hasDerivAt_deriv_flatnessRadial hr).deriv

lemma deriv_affine_scalar (f : ℝ → ℝ) (r v t : ℝ) :
    deriv (fun s => f (r + s * v)) t = v * deriv f (r + t * v) := by
  simpa only [smul_eq_mul, deriv_comp_const_add, mul_comm] using
    (deriv_comp_mul_left v (fun z => f (r + z)) t)

lemma deriv2_affine_scalar (f : ℝ → ℝ) (r v : ℝ) :
    deriv (deriv (fun t => f (r + t * v))) 0 = v ^ 2 * deriv (deriv f) r := by
  have heq : deriv (fun t => f (r + t * v)) = fun t => v * deriv f (r + t * v) :=
    funext (deriv_affine_scalar f r v)
  rw [heq, deriv_const_mul_field, deriv_affine_scalar]
  simp only [zero_mul, add_zero]
  ring

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma deriv2_affine_line_mul {B : F → ℝ} {f : ℝ → ℝ} (c w : F) (r v : ℝ)
    (hB : ContDiffAt ℝ 2 B c) (hf : ContDiffAt ℝ 2 f r) :
    deriv (deriv (fun t : ℝ => B (c + t • w) * f (r + t * v))) 0 =
      B c * deriv (deriv f) r * v ^ 2 +
        2 * deriv f r * v * (fderiv ℝ B c w) +
        f r * fderiv ℝ (fderiv ℝ B) c w w := by
  have hB0 : ContDiffAt ℝ 2 B (c + (0 : ℝ) • w) := by simpa using hB
  have hf0 : ContDiffAt ℝ 2 f (r + (0 : ℝ) * v) := by simpa using hf
  have hBc : ContDiffAt ℝ 2 (fun t : ℝ => B (c + t • w)) 0 :=
    hB0.comp 0 (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
  have hfc : ContDiffAt ℝ 2 (fun t : ℝ => f (r + t * v)) 0 :=
    hf0.comp 0 (contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const))
  have h := deriv2_mul hBc hfc
  rw [Submission.Lib.IHarmCalculus.deriv2_affine_line c w hB,
    deriv2_affine_scalar, deriv_affine_scalar] at h
  have hbder := Submission.Lib.IHarmCalculus.deriv_affine_line c w 0
    (hB0.differentiableAt (by norm_num))
  simp only [zero_mul, zero_smul, add_zero] at hbder h
  rw [hbder] at h
  convert h using 1 <;> ring

end Submission.Lib.IHarmThreePoint


open Filter
open scoped Topology

set_option backward.isDefEq.respectTransparency false

namespace Submission.Lib.IHarmThreePoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma norm_parallel_eventuallyEq {e : E} (he : ‖e‖ = 1) {r : ℝ} (hr : 0 < r) (v : ℝ) :
    (fun t : ℝ => ‖r • e + t • (v • e)‖) =ᶠ[𝓝 0] (fun t => r + t * v) := by
  have hp : ∀ᶠ t : ℝ in 𝓝 0, 0 < r + t * v :=
    (continuousAt_const.add (continuousAt_id.mul continuousAt_const)).eventually
      (isOpen_Ioi.mem_nhds (by simpa using hr))
  filter_upwards [hp] with t ht
  have hv : r • e + t • (v • e) = (r + t * v) • e := by module
  rw [hv, norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos ht]

lemma deriv2_midpoint_penalty_parallel (h w e : E) (he : ‖e‖ = 1)
    (r v : ℝ) (hr : 0 < r) :
    deriv (deriv (fun t : ℝ => ‖h + t • w‖ ^ 2 / ‖r • e + t • (v • e)‖ ^ 2)) 0 =
      2 * ‖w‖ ^ 2 / r ^ 2 - 8 * v * inner ℝ h w / r ^ 3 +
        6 * v ^ 2 * ‖h‖ ^ 2 / r ^ 4 := by
  have heq : (fun t : ℝ => ‖h + t • w‖ ^ 2 / ‖r • e + t • (v • e)‖ ^ 2) =ᶠ[𝓝 0]
      (fun t => ‖h + t • w‖ ^ 2 / (r + t * v) ^ 2) := by
    filter_upwards [norm_parallel_eventuallyEq he hr v] with t ht
    rw [ht]
  have hder := heq.iteratedDeriv_eq 2
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at hder
  rw [hder, deriv2_midpoint_penalty h w r v hr.ne']

lemma deriv2_midpoint_penalty_le (h w : E) (r v H W V : ℝ) (hr : 0 < r)
    (hH : 0 ≤ H) (hW : 0 ≤ W) (hV : 0 ≤ V)
    (hh : ‖h‖ ≤ H * r ^ 2) (hw : ‖w‖ ≤ W * r) (hv : |v| ≤ V) :
    deriv (deriv (fun t : ℝ => ‖h + t • w‖ ^ 2 / (r + t * v) ^ 2)) 0 ≤
      2 * W ^ 2 + 8 * V * H * W + 6 * V ^ 2 * H ^ 2 := by
  rw [deriv2_midpoint_penalty h w r v hr.ne']
  have hw2 : ‖w‖ ^ 2 ≤ (W * r) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg w) (mul_nonneg hW hr.le)).2 hw
  have hh2 : ‖h‖ ^ 2 ≤ (H * r ^ 2) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg h) (mul_nonneg hH (sq_nonneg r))).2 hh
  have hv2 : v ^ 2 ≤ V ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg v) hV).2 hv
  have hprod := mul_le_mul hv2 hh2 (sq_nonneg ‖h‖) (sq_nonneg V)
  have hcross : -(v * inner ℝ h w) ≤ V * H * W * r ^ 3 := by
    calc
      -(v * inner ℝ h w) ≤ |v * inner ℝ h w| := neg_le_abs _
      _ = |v| * |inner ℝ h w| := abs_mul _ _
      _ ≤ V * (‖h‖ * ‖w‖) := mul_le_mul hv (abs_real_inner_le_norm h w)
        (abs_nonneg _) hV
      _ ≤ V * ((H * r ^ 2) * (W * r)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hh hw (norm_nonneg w)
          (mul_nonneg hH (sq_nonneg r))) hV
      _ = V * H * W * r ^ 3 := by ring
  have h1 : 2 * ‖w‖ ^ 2 / r ^ 2 ≤ 2 * W ^ 2 :=
    (div_le_iff₀ (pow_pos hr 2)).2 (by nlinarith [hw2])
  have h2 : -8 * v * inner ℝ h w / r ^ 3 ≤ 8 * V * H * W :=
    (div_le_iff₀ (pow_pos hr 3)).2 (by nlinarith [hcross])
  have h3 : 6 * v ^ 2 * ‖h‖ ^ 2 / r ^ 4 ≤ 6 * V ^ 2 * H ^ 2 :=
    (div_le_iff₀ (pow_pos hr 4)).2 (by nlinarith [hprod])
  simp only [neg_mul, neg_div] at h2
  linarith

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma deriv2_flatness_weight {B : F → ℝ} (c w : F) (r a : ℝ)
    (hB : ContDiffAt ℝ 2 B c) (hr : 0 < r) :
    deriv (deriv (fun t : ℝ => B (c + t • w) * flatnessRadial (r + t * (2 * a)))) 0 =
      -3 * B c * a ^ 2 / (8 * Real.sqrt r) +
        4 * a * (1 - 3 * Real.sqrt r / 16) * (fderiv ℝ B c w) +
        flatnessRadial r * fderiv ℝ (fderiv ℝ B) c w w := by
  rw [deriv2_affine_line_mul c w r (2 * a) hB (contDiffAt_flatnessRadial hr),
    deriv2_flatnessRadial hr, (hasDerivAt_flatnessRadial hr).deriv]
  ring

lemma deriv2_flatness_weight_parallel {B : E → ℝ} (c w e : E) (he : ‖e‖ = 1)
    (r a : ℝ) (hB : ContDiffAt ℝ 2 B c) (hr : 0 < r) :
    deriv (deriv (fun t : ℝ =>
      B (c + t • w) * flatnessRadial ‖r • e + t • ((2 * a) • e)‖)) 0 =
      -3 * B c * a ^ 2 / (8 * Real.sqrt r) +
        4 * a * (1 - 3 * Real.sqrt r / 16) * (fderiv ℝ B c w) +
        flatnessRadial r * fderiv ℝ (fderiv ℝ B) c w w := by
  have heq : (fun t : ℝ => B (c + t • w) * flatnessRadial ‖r • e + t • ((2 * a) • e)‖)
      =ᶠ[𝓝 0] (fun t => B (c + t • w) * flatnessRadial (r + t * (2 * a))) := by
    filter_upwards [norm_parallel_eventuallyEq he hr (2 * a)] with t ht
    rw [ht]
  have hder := heq.iteratedDeriv_eq 2
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at hder
  rw [hder, deriv2_flatness_weight c w r a hB hr]

end Submission.Lib.IHarmThreePoint

namespace Submission.Lib.IHarmThreePoint
lemma flatnessRadial_bounds {r : ℝ} (hr : 0 ≤ r) (hr4 : r ≤ 4) :
    (3 / 4 : ℝ) * r ≤ flatnessRadial r ∧ flatnessRadial r ≤ r := by
  have hs : Real.sqrt r ≤ 2 := by
    have h := Real.sqrt_le_sqrt hr4
    norm_num at h
    exact h
  have hp := Real.sqrt_nonneg r
  dsimp only [flatnessRadial]
  constructor
  · nlinarith [mul_nonneg hr (sub_nonneg.2 hs)]
  · nlinarith [mul_nonneg hr hp]

lemma flatnessRadial_deriv_bounds {r : ℝ} (hr : 0 < r) (hr4 : r ≤ 4) :
    (1 / 2 : ℝ) ≤ deriv flatnessRadial r ∧ deriv flatnessRadial r ≤ 1 := by
  rw [(hasDerivAt_flatnessRadial hr).deriv]
  have hs : Real.sqrt r ≤ 2 := by
    have h := Real.sqrt_le_sqrt hr4
    norm_num at h
    exact h
  have hp := Real.sqrt_nonneg r
  constructor <;> linarith
end Submission.Lib.IHarmThreePoint


open Filter
open scoped Topology

set_option backward.isDefEq.respectTransparency false

namespace Submission.Lib.IHarmThreePoint

variable {G E : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma hasFDerivAt_norm_clm (S : G →L[ℝ] E) (z : G) (hz : S z ≠ 0) :
    HasFDerivAt (fun x => ‖S x‖) (‖S z‖⁻¹ • (innerSL ℝ (S z)).comp S) z := by
  have hn : ‖S z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  have hraw := S.hasFDerivAt.norm_sq.sqrt (pow_ne_zero 2 hn)
  have hraw' : HasFDerivAt (fun x => ‖S x‖)
      ((1 / (2 * ‖S z‖)) • (2 • (innerSL ℝ (S z)).comp S)) z := by
    simpa only [Real.sqrt_sq_eq_abs, abs_norm] using hraw
  convert hraw' using 1
  ext v
  simp only [smul_apply, smul_eq_mul]
  field_simp
  ring

lemma hasFDerivAt_quadratic_div_square {H : G → E} {R : G → ℝ}
    {H' : G →L[ℝ] E} {R' : G →L[ℝ] ℝ} {z : G}
    (hH : HasFDerivAt H H' z) (hR : HasFDerivAt R R' z) (hr : R z ≠ 0) :
    HasFDerivAt (fun x => ‖H x‖ ^ 2 / (R x) ^ 2)
      ((2 / (R z) ^ 2) • (innerSL ℝ (H z)).comp H' -
        (2 * ‖H z‖ ^ 2 / (R z) ^ 3) • R') z := by
  have hinv := (hasDerivAt_inv (pow_ne_zero 2 hr)).comp_hasFDerivAt z (hR.pow 2)
  have hraw := hH.norm_sq.mul hinv
  have heq : (fun x => ‖H x‖ ^ 2 / (R x) ^ 2) =
      (fun x => ‖H x‖ ^ 2) * (fun x => ((R x) ^ 2)⁻¹) := by
    funext x
    simp only [Pi.mul_apply, div_eq_mul_inv]
  rw [heq]
  convert hraw using 1
  all_goals try rfl
  ext v
  simp only [smul_apply, sub_apply, add_apply, smul_eq_mul,
    Pi.mul_apply, Pi.pow_apply, Pi.inv_apply, Function.comp_apply]
  field_simp [hr]
  ring

noncomputable def threePointTest (B : E → ℝ) (C S H : G →L[ℝ] E) (z : G) : ℝ :=
  B (C z) * flatnessRadial ‖S z‖ + ‖H z‖ ^ 2 / ‖S z‖ ^ 2

lemma threePointTest_contDiffAt {B : E → ℝ} (C S H : G →L[ℝ] E) (z : G)
    (hB : ContDiffAt ℝ 2 B (C z)) (hz : S z ≠ 0) :
    ContDiffAt ℝ 2 (threePointTest B C S H) z := by
  have hnorm : ContDiffAt ℝ 2 (fun x => ‖S x‖) z := S.contDiff.contDiffAt.norm ℝ hz
  have hrad := (contDiffAt_flatnessRadial (norm_pos_iff.2 hz)).comp z hnorm
  exact ((hB.comp z C.contDiff.contDiffAt).mul hrad).add
    (((H.contDiff.contDiffAt : ContDiffAt ℝ 2 H z).norm_sq (𝕜 := ℝ)).div
      (hnorm.pow 2) (pow_ne_zero 2 (norm_ne_zero_iff.2 hz)))

lemma fderiv_threePointTest_apply {B : E → ℝ} (C S H : G →L[ℝ] E) (z v : G)
    (hB : DifferentiableAt ℝ B (C z)) (hz : S z ≠ 0) :
    fderiv ℝ (threePointTest B C S H) z v =
      flatnessRadial ‖S z‖ * fderiv ℝ B (C z) (C v) +
        (B (C z) * (1 - 3 * Real.sqrt ‖S z‖ / 16) - 2 * ‖H z‖ ^ 2 / ‖S z‖ ^ 3) *
          (inner ℝ (S z) (S v) / ‖S z‖) +
        2 * inner ℝ (H z) (H v) / ‖S z‖ ^ 2 := by
  have hr := hasFDerivAt_norm_clm S z hz
  have hrad := (hasDerivAt_flatnessRadial (norm_pos_iff.2 hz)).comp_hasFDerivAt z hr
  have hfirst := (hB.hasFDerivAt.comp z C.hasFDerivAt).mul hrad
  have hpen := hasFDerivAt_quadratic_div_square H.hasFDerivAt hr (norm_ne_zero_iff.2 hz)
  have h := (hfirst.add hpen).fderiv
  change fderiv ℝ (threePointTest B C S H) z = _ at h
  rw [h]
  simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, smul_eq_mul, Function.comp_apply]
  field_simp [norm_ne_zero_iff.2 hz]
  ring

end Submission.Lib.IHarmThreePoint
