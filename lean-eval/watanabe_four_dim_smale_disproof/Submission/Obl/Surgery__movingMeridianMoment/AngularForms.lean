import Submission.Obl.Surgery__movingMeridianMoment.PhysicalPage
import Submission.Obl.Surgery__movingMeridianMoment.RelativePage

namespace Submission.Obl.Surgery__movingMeridianMoment.AngularForms

open Set Filter Topology NormedSpace MeasureTheory
open scoped ContDiff
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Prism
open Submission.Lib.SurgeryVertex (Plane Space)
noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
def vol (n : ℕ) : E n [⋀^Fin n]→L[ℝ] ℝ :=
  (TypeIICap.coordinateVolume n).compContinuousLinearMap (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).toContinuousLinearMap

def unit (k : ℕ) : E (k+1) → E (k+1) := normalize
def coeff (k : ℕ) : ℝ := ((if k = 1 then 2 else 4) * Real.pi)⁻¹
def surfaceForm (k : ℕ) : Form (E (k+1)) k := fun x ↦ coeff k • (vol _).curryLeft x
def angular (k : ℕ) : Form (E (k+1)) k := pull (unit k) (surfaceForm k)

theorem smooth_unit {k : ℕ} {x : E (k+1)} (h : x ≠ 0) : ContDiffAt ℝ ∞ (unit k) x :=
  ((contDiffAt_norm ℝ h).inv (norm_ne_zero_iff.mpr h)).smul contDiffAt_id

theorem smooth_surface (k : ℕ) : ContDiff ℝ ∞ (surfaceForm k) := by
  unfold surfaceForm
  exact (vol (k+1)).curryLeft.contDiff.const_smul (coeff k)

theorem regular {k : ℕ} {x : E (k+1)} (h : x ≠ 0) : ContDiffAt ℝ ∞ (angular k) x :=
  smooth_pull (smooth_unit h) (smooth_surface k).contDiffAt

theorem closed {k : ℕ} {x : E (k+1)} (h : x ≠ 0) : extDeriv (angular k) x = 0 := by
  rw [angular,extDeriv_pull (smooth_unit h) (smooth_surface k).contDiffAt]
  let L := fderiv ℝ (unit k) x
  have hr : HasDerivAt (fun t : ℝ ↦ t • x) x 1 := by simpa using (hasDerivAt_id (1:ℝ)).smul_const x
  have hd := ((by simpa using (smooth_unit h).differentiableAt (by simp) :
    DifferentiableAt ℝ (unit k) ((1:ℝ) • x))).hasFDerivAt.comp_hasDerivAt 1 hr
  have he : unit k ∘ (fun t : ℝ ↦ t • x) =ᶠ[𝓝 1] fun _ ↦ unit k x :=
    (lt_mem_nhds (show (0:ℝ) < 1 by norm_num)).mono fun _ ht ↦ normalize_smul_of_pos ht x
  have hker : L x = 0 := by simpa [L] using hd.deriv.symm.trans (he.deriv_eq.trans (deriv_const _ _))
  have hdet : LinearMap.det L.toLinearMap = 0 := by
    apply LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
    intro hk
    exact h (LinearMap.ker_eq_bot.mp hk (hker.trans L.map_zero.symm))
  let a := extDeriv (surfaceForm k) (unit k x)
  let b := (EuclideanSpace.basisFun (Fin (k+1)) ℝ).toBasis
  ext v
  change a.toAlternatingMap (L.toLinearMap ∘ v) = 0
  rw [a.toAlternatingMap.eq_smul_basis_det b]
  change a b * b.det (L.toLinearMap ∘ v) = 0
  rw [b.det_comp,hdet,zero_mul,mul_zero]

abbrev Z := ℂ × ℝ

def circleVec : ℂ →L[ℝ] Plane :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![Complex.reCLM,Complex.imCLM])
def sphereVec : Z →L[ℝ] Space :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ),
      Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ),ContinuousLinearMap.snd ℝ ℂ ℝ])

theorem circleVec_norm (z : ℂ) : ‖circleVec z‖ = ‖z‖ := by
  have h := EuclideanSpace.real_norm_sq_eq (circleVec z)
  rw [Fin.sum_univ_two] at h
  change ‖circleVec z‖^2 = z.re^2+z.im^2 at h
  nlinarith [Complex.sq_norm z, Complex.normSq_apply z,norm_nonneg z,norm_nonneg (circleVec z)]

theorem sphereVec_norm (p : Z) : ‖sphereVec p‖ = ‖WithLp.toLp 2 p‖ := by
  have h := EuclideanSpace.real_norm_sq_eq (sphereVec p)
  rw [Fin.sum_univ_three] at h
  have h' := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 p)
  change ‖WithLp.toLp 2 p‖^2 = ‖p.1‖^2+‖p.2‖^2 at h'
  change ‖sphereVec p‖^2 = p.1.re^2+p.1.im^2+p.2^2 at h
  rw [Real.norm_eq_abs,sq_abs,Complex.sq_norm,Complex.normSq_apply] at h'
  nlinarith [norm_nonneg (sphereVec p), norm_nonneg (WithLp.toLp 2 p)]

theorem circleVec_ne {z : ℂ} (h : z ≠ 0) : circleVec z ≠ 0 :=
  norm_pos_iff.mp ((circleVec_norm z).symm ▸ norm_pos_iff.mpr h)

theorem sphereVec_ne {p : Z} (h : p ≠ 0) : sphereVec p ≠ 0 := by
  apply norm_pos_iff.mp
  rw [sphereVec_norm,norm_pos_iff]
  simpa using h

theorem circleVec_unit (z : ℂ) :
    circleVec (z / (‖z‖ : ℂ)) = unit 1 (circleVec z) := by
  change _ = ‖circleVec z‖⁻¹ • circleVec z
  rw [circleVec_norm, ← circleVec.map_smul]
  congr 1
  simp [div_eq_inv_mul,Complex.real_smul, mul_comm]

theorem sphereVec_unit (p : Z) : sphereVec (TypeIIMeridians.unitVector p) = unit 2 (sphereVec p) := by
  change sphereVec (‖WithLp.toLp 2 p‖⁻¹ • p) = ‖sphereVec p‖⁻¹ • sphereVec p
  rw [sphereVec_norm,map_smul]

theorem circle_measure (p : Plane) (v : Fin 1 → Plane) :
    surfaceForm 1 p v = Submission.Lib.SurgeryVertex.circleRow p (v 0) := by
  change (2*Real.pi)⁻¹ * (Matrix.of (fun i j : Fin 2 ↦
    (Fin.cons (α := fun _ ↦ Plane) p v i) j)).det = _
  simp [Matrix.det_fin_two,Submission.Lib.SurgeryVertex.circleRow]

theorem sphere_measure (p : Space) (v : Fin 2 → Space) :
    surfaceForm 2 p v = (4*Real.pi)⁻¹ * (p 0*((v 0) 1*(v 1) 2-(v 0) 2*(v 1) 1) +
      p 1*((v 0) 2*(v 1) 0-(v 0) 0*(v 1) 2) + p 2*((v 0) 0*(v 1) 1-(v 0) 1*(v 1) 0)) := by
  change _ * (Matrix.of (fun i j : Fin 3 ↦ (Fin.cons (α := fun _ ↦ Space) p v i) j)).det = _
  simp [Matrix.det_fin_three,coeff,show Fin.cons (α := fun _ ↦ Space) p v 2 = v 1 from rfl]
  ring

theorem sphere_rows (p : Space) (v : Fin 2 → Space) : surfaceForm 2 p v =
    Submission.Lib.SurgeryVertex.sphereRows p 0 (v 0) * Submission.Lib.SurgeryVertex.sphereRows p 1 (v 1) -
    Submission.Lib.SurgeryVertex.sphereRows p 1 (v 0) * Submission.Lib.SurgeryVertex.sphereRows p 0 (v 1) := by
  rw [sphere_measure]
  simp only [Submission.Lib.SurgeryVertex.sphereRows]
  split_ifs with h₀ h₁ <;> simp_all [EuclideanSpace.proj] <;> field_simp <;> ring

end
end Submission.Obl.Surgery__movingMeridianMoment.AngularForms
