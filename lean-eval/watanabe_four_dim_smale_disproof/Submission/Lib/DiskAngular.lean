import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic
import Submission.Lib.FixedDisk

/-!
# The angular form for pairs of points in Euclidean four-space

The standard edge form at two distinct points is the pullback of the angular
three-form along their difference. Radial projection has singular derivative,
which implies closedness by naturality of the exterior derivative. The form
extends in center, radius and direction coordinates across the collision face.

Adapted from: here:o003
-/

namespace Submission.Lib.DiskAngular

open NormedSpace Filter Topology
open scoped ContDiff
open Submission.Lib.FixedDisk

noncomputable section

local notation "E" => V 4

/-- Oriented Euclidean four-volume in the coordinate basis. -/
def fourVolume : E [⋀^Fin 4]→L[ℝ] ℝ := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  haveI : Fact (Module.finrank ℝ E = 4) := ⟨by simp⟩
  refine b.toBasis.det.mkContinuous 1 (fun v ↦ ?_)
  simpa [b.toBasis.orientation.volumeForm_robust b rfl] using
    b.toBasis.orientation.abs_volumeForm_apply_le v

/-- The pullback of the sphere volume form along radial projection, prior to
normalization by the area of the unit three-sphere. -/
def angular (x : E) : E [⋀^Fin 3]→L[ℝ] ℝ :=
  (fourVolume.curryLeft (NormedSpace.normalize x)).compContinuousLinearMap (fderiv ℝ NormedSpace.normalize x)

private theorem smooth_normalize {x : E} (hx : x ≠ 0) : ContDiffAt ℝ ∞ NormedSpace.normalize x :=
  ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id

/-- The radial direction lies in the kernel of the derivative of normalization. -/
theorem fderiv_normalize_radial {x : E} (hx : x ≠ 0) : fderiv ℝ NormedSpace.normalize x x = 0 := by
  have hr : HasDerivAt (fun t : ℝ ↦ t • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have hn : DifferentiableAt ℝ NormedSpace.normalize ((1 : ℝ) • x) := by
    simpa using (smooth_normalize hx).differentiableAt (by simp)
  have hd := hn.hasFDerivAt.comp_hasDerivAt 1 hr
  have he : NormedSpace.normalize ∘ (fun t : ℝ ↦ t • x) =ᶠ[𝓝 1] (fun _ ↦ NormedSpace.normalize x) :=
    (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)).mono fun _ ht ↦ normalize_smul_of_pos ht x
  simpa using hd.deriv.symm.trans (he.deriv_eq.trans (deriv_const _ _))

private theorem pullback_fourForm_zero (η : E [⋀^Fin 4]→L[ℝ] ℝ)
    (A : E →L[ℝ] E) {x : E} (hx : x ≠ 0) (hA : A x = 0) :
    η.compContinuousLinearMap A = 0 := by
  have hdet : LinearMap.det A.toLinearMap = 0 := by
    apply LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
    intro hk
    exact hx (LinearMap.ker_eq_bot.mp hk (hA.trans A.map_zero.symm))
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  ext v
  change η.toAlternatingMap (A.toLinearMap ∘ v) = 0
  rw [η.toAlternatingMap.eq_smul_basis_det b]
  change η b * b.det (A.toLinearMap ∘ v) = 0
  rw [b.det_comp, hdet, zero_mul, mul_zero]

theorem extDeriv_angular {x : E} (hx : x ≠ 0) : extDeriv angular x = 0 := by
  unfold angular
  rw [extDeriv_pullback fourVolume.curryLeft.differentiableAt (smooth_normalize hx) (by simp)]
  exact pullback_fourForm_zero _ _ hx (fderiv_normalize_radial hx)

private theorem discard_radial {k : ℕ} (η : E [⋀^Fin (k + 1)]→L[ℝ] ℝ)
    (x : E) (a : Fin k → ℝ) (v : Fin k → E) :
    η.curryLeft x (fun i ↦ a i • x + v i) = η.curryLeft x v := by
  let u := fun i ↦ a i • x
  let f := η.curryLeft x
  change f.toAlternatingMap.toMultilinearMap (u + v) = _
  rw [MultilinearMap.map_add_univ, Finset.sum_eq_single (∅ : Finset (Fin k))]
  · simp only [Finset.piecewise_empty]
    rfl
  · intro s _ hs
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hs
    let w := s.piecewise u v
    have hw : w i = a i • x := Finset.piecewise_eq_of_mem _ _ _ hi
    have he : f (Function.update w i x) = 0 :=
      η.map_eq_zero_of_eq _ (i := 0) (j := i.succ) (by simp) (Fin.succ_ne_zero i).symm
    change f w = 0
    calc
      f w = f (Function.update w i (a i • x)) := by rw [← hw, Function.update_eq_self]
      _ = 0 := by rw [f.map_update_smul, he, smul_zero]
  · simp

/-- Removing the radial components of the derivative of normalization yields
the usual solid-angle formula, with denominator the fourth power of the radius. -/
theorem angular_eq {x : E} (hx : x ≠ 0) :
    angular x = (‖x‖⁻¹ ^ 4) • fourVolume.curryLeft x := by
  let c (y : E) := ‖y‖⁻¹
  have hc : DifferentiableAt ℝ c x :=
    ((contDiffAt_norm (n := ∞) ℝ hx).inv (norm_ne_zero_iff.mpr hx)).differentiableAt (by simp)
  have hD (v : E) : fderiv ℝ NormedSpace.normalize x v =
      fderiv ℝ c x v • x + c x • v := by
    change fderiv ℝ (fun y ↦ c y • id y) x v = _
    rw [fderiv_fun_smul hc differentiableAt_id]
    simp [add_comm]
  ext v
  change fourVolume.curryLeft (c x • x) (fun i ↦ fderiv ℝ NormedSpace.normalize x (v i)) =
    c x ^ 4 • fourVolume.curryLeft x v
  simp only [map_smul, ContinuousAlternatingMap.smul_apply, hD]
  rw [discard_radial fourVolume x (fun i ↦ fderiv ℝ c x (v i)) (fun i ↦ c x • v i),
    (fourVolume.curryLeft x).map_smul_univ (fun _ ↦ c x)]
  simp [smul_eq_mul]
  ring

theorem smoothAt_angular {x : E} (hx : x ≠ 0) : ContDiffAt ℝ ∞ angular x := by
  have h : ContDiffAt ℝ ∞ (fun y : E ↦ (‖y‖⁻¹ ^ 4) • fourVolume.curryLeft y) x :=
    (((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).pow 4).smul
      fourVolume.curryLeft.contDiff.contDiffAt
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy
  exact angular_eq hy

private def separation : (E × E) →L[ℝ] E :=
  ContinuousLinearMap.snd ℝ E E - ContinuousLinearMap.fst ℝ E E

/-- The unnormalized standard propagator on the complement of the diagonal. -/
def pairForm (p : E × E) : (E × E) [⋀^Fin 3]→L[ℝ] ℝ :=
  (angular (separation p)).compContinuousLinearMap separation

theorem smoothAt_pairForm {p : E × E} (hp : p.1 ≠ p.2) : ContDiffAt ℝ ∞ pairForm p := by
  unfold pairForm
  exact (ContinuousAlternatingMap.compContinuousLinearMapCLM (ι := Fin 3) (F := ℝ) separation).contDiff.contDiffAt.comp p
    ((smoothAt_angular (x := separation p) (sub_ne_zero.mpr hp.symm)).comp p
      separation.contDiff.contDiffAt)

theorem extDeriv_pairForm {p : E × E} (hp : p.1 ≠ p.2) : extDeriv pairForm p = 0 := by
  have hn : separation p ≠ 0 := sub_ne_zero.mpr hp.symm
  have h := extDeriv_pullback (f := separation) (x := p)
    ((smoothAt_angular hn).differentiableAt (by simp)) separation.contDiff.contDiffAt
    (r := ∞) (by simp)
  simp only [separation.fderiv, extDeriv_angular hn] at h
  exact h.trans (by ext; rfl)

/-- Pulling back the angular form by the antipodal map preserves it, since
the radial normal and the three tangent vectors all change sign. -/
theorem angular_antipodal {x : E} (hx : x ≠ 0) (v : Fin 3 → E) :
    angular (-x) (fun i ↦ -v i) = angular x v := by
  rw [angular_eq (neg_ne_zero.mpr hx), angular_eq hx]
  simp only [norm_neg, map_neg, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.neg_apply]
  have h := (fourVolume.curryLeft x).map_smul_univ (fun _ ↦ (-1 : ℝ)) v
  simp at h
  norm_num [h]

/-- Tangent vectors obtained by left multiplying the three imaginary
quaternion units by the radial unit quaternion. -/
def sphereFrame (x : E) : Fin 3 → E :=
  ![WithLp.toLp 2 ![-x 1, x 0, x 3, -x 2],
    WithLp.toLp 2 ![-x 2, -x 3, x 0, x 1],
    WithLp.toLp 2 ![-x 3, x 2, -x 1, x 0]]

private theorem norm_sq_coordinates (x : E) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, Real.norm_eq_abs, add_assoc]

theorem sphereFrame_orthonormal {x : E} (hx : ‖x‖ = 1) :
    Orthonormal ℝ (Matrix.vecCons x (sphereFrame x)) := by
  have hs := norm_sq_coordinates x
  rw [hx, one_pow] at hs
  rw [orthonormal_iff_ite]
  intro i j
  rw [PiLp.inner_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_succ, sphereFrame, Real.inner_apply,
      WithLp.ofLp_toLp] <;> nlinarith only [hs]

private theorem fourVolume_sphereFrame (x : E) :
    fourVolume (Matrix.vecCons x (sphereFrame x)) = (‖x‖ ^ 2) ^ 2 := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  change b.det (Matrix.vecCons x (sphereFrame x)) = _
  rw [norm_sq_coordinates, b.det_apply]
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply, Module.Basis.toMatrix_apply,
    b, sphereFrame, Fin.succAbove, Matrix.cons_val_succ]
  ring

open MeasureTheory

/-- The angular form normalized by the area of the unit three-sphere. -/
def normalizedAngular (x : E) : E [⋀^Fin 3]→L[ℝ] ℝ :=
  (2 * Real.pi ^ 2)⁻¹ • angular x

theorem extDeriv_normalizedAngular {x : E} (hx : x ≠ 0) : extDeriv normalizedAngular x = 0 := by
  unfold normalizedAngular
  exact (extDeriv_fun_smul (2 * Real.pi ^ 2)⁻¹ angular).trans (by rw [extDeriv_angular hx, smul_zero])

theorem unitSphere_area :
    (volume : Measure E).toSphere.real Set.univ = 2 * Real.pi ^ 2 := by
  rw [Measure.toSphere_real_apply_univ, measureReal_def,
    InnerProductSpace.volume_ball_of_dim_even (k := 2) (by simp) 0 1]
  norm_num [Nat.factorial, ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi ^ 2 / 2)]
  ring

/-- The integral over the sphere in its outward-oriented orthonormal frame.
This fixes both the sign and the normalization of the standard propagator. -/
theorem normalizedAngular_sphere_integral :
    (∫ x : Metric.sphere (0 : E) 1, normalizedAngular x.val (sphereFrame x.val)
      ∂(volume : Measure E).toSphere) = 1 := by
  have he (x : Metric.sphere (0 : E) 1) :
      normalizedAngular x.val (sphereFrame x.val) = (2 * Real.pi ^ 2)⁻¹ := by
    have hx : ‖x.val‖ = 1 := by simp
    have hn : x.val ≠ 0 := by intro h; simp [h] at hx
    simp [normalizedAngular, angular_eq hn, fourVolume_sphereFrame, hx]
  simp_rw [he]
  rw [integral_const, unitSphere_area, smul_eq_mul, mul_inv_cancel₀ (by positivity)]

section Collision

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P}

private theorem angular_pullback {u : P → E} (hu : DifferentiableAt ℝ u p) (hn : u p ≠ 0) :
    (angular (u p)).compContinuousLinearMap (fderiv ℝ u p) =
      (fourVolume.curryLeft (NormedSpace.normalize (u p))).compContinuousLinearMap
        (fderiv ℝ (NormedSpace.normalize ∘ u) p) := by
  rw [fderiv_comp p ((smooth_normalize hn).differentiableAt (by simp)) hu]
  rfl

/-- In center, radius and direction coordinates, the edge form only sees
the direction. Center, radius and direction may all vary with the parameter. -/
theorem pairForm_polar {c u : P → E} {r : P → ℝ}
    (hc : DifferentiableAt ℝ c p) (hr : DifferentiableAt ℝ r p) (hu : DifferentiableAt ℝ u p)
    (hpos : 0 < r p) (hn : u p ≠ 0) :
    (pairForm (c p, c p + r p • u p)).compContinuousLinearMap
      (fderiv ℝ (fun y ↦ (c y, c y + r y • u y)) p) =
    (angular (u p)).compContinuousLinearMap (fderiv ℝ u p) := by
  let F (y : P) := (c y, c y + r y • u y)
  have hF : DifferentiableAt ℝ F p := hc.prodMk (hc.add (hr.smul hu))
  have he : separation ∘ F = fun y ↦ r y • u y := funext fun _ ↦ add_sub_cancel_left _ _
  have hD : fderiv ℝ (fun y ↦ r y • u y) p = separation ∘L fderiv ℝ F p := by
    rw [← he, fderiv_comp p separation.differentiableAt hF, separation.fderiv]
  change ((angular (separation (F p))).compContinuousLinearMap separation).compContinuousLinearMap
    (fderiv ℝ F p) = _
  change (angular (separation (F p))).compContinuousLinearMap (separation ∘L fderiv ℝ F p) = _
  rw [← hD, show separation (F p) = r p • u p from congrFun he p,
    angular_pullback (u := fun y ↦ r y • u y) (hr.fun_smul hu) (smul_ne_zero hpos.ne' hn), angular_pullback hu hn]
  have H : NormedSpace.normalize ∘ (fun y ↦ r y • u y) =ᶠ[𝓝 p] NormedSpace.normalize ∘ u := by
    filter_upwards [hr.continuousAt.eventually_const_lt hpos] with y hy
    exact normalize_smul_of_pos hy _
  rw [normalize_smul_of_pos hpos, H.fderiv_eq]

end Collision

/-- The smooth extension in the Euclidean polar coordinates for a pair
collision. It is defined also at radius zero. The angular variable ranges
in a neighborhood of the unit sphere. -/
def collisionForm (q : (E × ℝ) × E) : ((E × ℝ) × E) [⋀^Fin 3]→L[ℝ] ℝ :=
  (angular q.2).compContinuousLinearMap (ContinuousLinearMap.snd ℝ (E × ℝ) E)

theorem smoothAt_collisionForm {q : (E × ℝ) × E} (hq : q.2 ≠ 0) :
    ContDiffAt ℝ ∞ collisionForm q := by
  unfold collisionForm
  exact (ContinuousAlternatingMap.compContinuousLinearMapCLM (ι := Fin 3) (F := ℝ)
    (ContinuousLinearMap.snd ℝ (E × ℝ) E)).contDiff.contDiffAt.comp q
      ((smoothAt_angular hq).comp q contDiffAt_snd)

theorem extDeriv_collisionForm {q : (E × ℝ) × E} (hq : q.2 ≠ 0) :
    extDeriv collisionForm q = 0 := by
  have h := extDeriv_pullback (f := @Prod.snd (E × ℝ) E) (x := q)
    ((smoothAt_angular hq).differentiableAt (by simp)) contDiffAt_snd (r := ∞) (by simp)
  simp only [fderiv_snd, extDeriv_angular hq] at h
  exact h.trans (by ext; rfl)

theorem collisionForm_eq_pullback {q : (E × ℝ) × E} (hr : 0 < q.1.2) (hu : q.2 ≠ 0) :
    collisionForm q =
      (pairForm (q.1.1, q.1.1 + q.1.2 • q.2)).compContinuousLinearMap
        (fderiv ℝ (fun z : (E × ℝ) × E ↦ (z.1.1, z.1.1 + z.1.2 • z.2)) q) := by
  simpa only [fderiv_snd, collisionForm, Function.comp_apply] using
    (pairForm_polar (p := q) (differentiableAt_fst.comp q differentiableAt_fst)
      (differentiableAt_snd.comp q differentiableAt_fst) differentiableAt_snd hr hu).symm

end

end Submission.Lib.DiskAngular
