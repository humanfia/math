/-
Adapted from: here:o016

Exact native affine velocity-bin invariance developed by session x0179.
Source: Submission/Obl/br3_measurable_oscillatory_of_ren_wang/ClassPartition/FramedGrid.lean.
-/

import Submission.Lib.BR3PacketPreparation.FiberSubdivision

namespace Submission.Lib.BR3PacketClasses

abbrev GridPlane := EuclideanSpace ℝ (Fin 2)

/-- Both framed velocity coordinates; selecting coordinate `1` gives the
normal statistic, while keeping both gives the isotropic statistic. -/
noncomputable def framedVelocityGrid (U : GridPlane →ₗᵢ[ℝ] GridPlane)
    (ref : GridPlane) (s : ℝ) (v : GridPlane) : Fin 2 → ℤ :=
  fun j => ⌊(U (v-ref)) j/s⌋

/-- The same affine change of velocity, reference and fine scale leaves
the ACTUAL integer bins unchanged, with no rounding loss. -/
theorem framedVelocityGrid_affine (U : GridPlane →ₗᵢ[ℝ] GridPlane)
    (origin ref v : GridPlane) {sv s : ℝ} (hsv : sv ≠ 0) (hs : s ≠ 0) :
    framedVelocityGrid U (origin+sv • ref) (sv*s) (origin+sv • v)=
      framedVelocityGrid U ref s v := by
  funext j
  have hdiff : (origin+sv • v)-(origin+sv • ref)=sv • (v-ref) := by module
  simp only [framedVelocityGrid,hdiff,map_smul,PiLp.smul_apply,smul_eq_mul]
  congr 1
  field_simp

theorem framedVelocityGrid_local_reference (U : GridPlane →ₗᵢ[ℝ] GridPlane)
    (origin ref v : GridPlane) {sv s : ℝ} (hsv : sv ≠ 0) (hs : s ≠ 0) :
    framedVelocityGrid U ref (sv*s) (origin+sv • v)=
      framedVelocityGrid U (sv⁻¹ • (ref-origin)) s v := by
  have href : origin+sv • (sv⁻¹ • (ref-origin))=ref := by
    rw [smul_smul,mul_inv_cancel₀ hsv,one_smul]
    abel
  simpa only [href] using framedVelocityGrid_affine U origin (sv⁻¹ • (ref-origin)) v hsv hs

theorem framedVelocityGrid_rpow (U : GridPlane →ₗᵢ[ℝ] GridPlane)
    (origin ref v : GridPlane) {e b u : ℝ} (he : 0 < e) :
    framedVelocityGrid U ref (e^u) (origin+e^b • v)=
      framedVelocityGrid U ((e^b)⁻¹ • (ref-origin)) (e^(u-b)) v := by
  have hs : e^u=e^b*e^(u-b) := by rw [← Real.rpow_add he];congr 1 <;> ring
  rw [hs]
  exact framedVelocityGrid_local_reference U origin ref v
    (Real.rpow_pos_of_pos he b).ne' (Real.rpow_pos_of_pos he (u-b)).ne'

/-- The original global preparation and its local analytic version use
EXACTLY the same source subclass. The selector treats both regimes. -/
theorem prepared_subclass_affine {I P W : Type*} [DecidableEq P] [DecidableEq W]
    (base : ℕ) (F : Finset I) (coarse : I → P) (frames : P → GridPlane →ₗᵢ[ℝ] GridPlane)
    (refs : P → GridPlane) (select : P → (Fin 2 → ℤ) → W)
    (origin : GridPlane) (V : I → GridPlane) {e b u : ℝ} (he : 0 < e) (a c : ℕ) :
    Submission.Lib.BR3PacketPreparation.FiberSubdivision.subclass base F coarse
      (fun i => select (coarse i)
        (framedVelocityGrid (frames (coarse i)) (refs (coarse i)) (e^u) (origin+e^b • V i))) a c =
    Submission.Lib.BR3PacketPreparation.FiberSubdivision.subclass base F coarse
      (fun i => select (coarse i)
        (framedVelocityGrid (frames (coarse i)) ((e^b)⁻¹ • (refs (coarse i)-origin)) (e^(u-b)) (V i))) a c := by
  congr 1
  funext i
  rw [framedVelocityGrid_rpow _ _ _ _ he]

end Submission.Lib.BR3PacketClasses
