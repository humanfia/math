-- Adapted from this LOT tree, o074/x0186 at 7b8c284, GalerkinRampTransport.lean.
-- Adapted from this LOT tree, o070 at bd740fa, GalerkinRampTransport.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.WallEvolution

/-! Transport of the cutoff wall equation to orthonormal spatial and gauge coordinates. -/

noncomputable section
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric

open HarmonicWall RegularizedFlow
open scoped RealInnerProductSpace Gradient

variable {V G V' G' : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [CompleteSpace V']
  [NormedAddCommGroup G'] [InnerProductSpace ℝ G'] [CompleteSpace G']

/-- The gradient of an action in orthonormal coordinates is the image of its native gradient. -/
theorem gradient_in_ortho_coordinates (j : V ≃ₗᵢ[ℝ] V') {f : V' → ℝ} {v d : V}
    (df : HasGradientAt (fun x => f (j x)) v d) : gradient f (j d) = j v := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  have dh := df.hasFDerivAt
  rw [← j.symm_apply_apply d] at dh
  have h := dh.comp (j d) j.symm.toContinuousLinearEquiv.hasFDerivAt
  simp only [Function.comp_def,j.apply_symm_apply] at h
  apply h.congr_fderiv
  ext x
  change ⟪v,j.symm x⟫ = ⟪j v,x⟫
  simpa only [j.apply_symm_apply] using (j.inner_map_map v (j.symm x)).symm

/-- The gauge correction and its Hilbert adjoint transform together. -/
theorem tangent_in_ortho_coordinates (j : V ≃ₗᵢ[ℝ] V') (e : G ≃ₗᵢ[ℝ] G')
    (L : G →L[ℝ] V) (J : G' →L[ℝ] V') (conj : ∀ u, J (e u) = j (L u)) (v : V) :
    j (tangent L v) = j v + J (J.adjoint (j v)) := by
  have adj : J.adjoint (j v) = e (L.adjoint v) := by
    apply ext_inner_right ℝ
    intro u
    obtain ⟨z,rfl⟩ := e.surjective u
    rw [ContinuousLinearMap.adjoint_inner_left,conj,j.inner_map_map,e.inner_map_map,
      ContinuousLinearMap.adjoint_inner_left]
  rw [adj,conj,tangent,scalar,map_neg,sub_neg_eq_add,map_add]

/-- Both components of every capped ramp, including beyond the ball of agreement. -/
theorem ortho_cutoff_derivative {Z : Type*} (j : V ≃ₗᵢ[ℝ] V') (e : G ≃ₗᵢ[ℝ] G')
    {A R κ : ℝ} (p : Transition A R κ) (L : V →L[ℝ] G →L[ℝ] V)
    (a : Z × V → V) (h : V → ℝ) (u : V → V) {B : ℝ} (hB : 0 ≤ B)
    (q : Z) (path : ℝ → Lifted V) (t : ℝ)
    (du : HasDerivAt path (truncated (field p L a h u) B hB (q,path t)) t)
    (J : G' →L[ℝ] V') (conj : ∀ z, J (e z) = j (L (path t).snd z))
    (F : V' → ℝ) (df : HasGradientAt (fun d => F (j d))
      (a (q,(path t).snd) + (((path t).fst+2)*deriv p.k (h (path t).snd)) • u (path t).snd)
      (path t).snd) :
    let cap := cutoff B hB (path t)
    let w := gradient F (j (path t).snd)
    HasDerivAt (fun s => (path s).fst)
      (-cap * (A*((path t).fst^2-1) + p.k (h (path t).snd))) t ∧
    HasDerivAt (fun s => j (path s).snd) (-cap • (w + J (J.adjoint w))) t := by
  dsimp only
  let x := path t
  let v := a (q,x.snd) + ((x.fst+2)*deriv p.k (h x.snd)) • u x.snd
  have comp := downward_components p (L x.snd) h x (a (q,x.snd)) (u x.snd)
  change (field p L a h u (q,x)).fst = _ ∧ (field p L a h u (q,x)).snd = -tangent (L x.snd) v at comp
  obtain ⟨fst_eq,snd_eq⟩ := comp
  constructor
  · apply ((WithLp.fstL 2 ℝ ℝ V).hasFDerivAt.comp_hasDerivAt t du).congr_deriv
    change (cutoff B hB x • field p L a h u (q,x)).fst = _
    rw [WithLp.smul_fst,fst_eq]
    simp only [HarmonicWall.velocity,smul_eq_mul,mul_neg,neg_mul,x]
  · have hd := (WithLp.sndL 2 ℝ ℝ V).hasFDerivAt.comp_hasDerivAt t du
    apply (j.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t hd).congr_deriv
    change j ((cutoff B hB x • field p L a h u (q,x)).snd) = _
    rw [WithLp.smul_snd,snd_eq,map_smul,map_neg,smul_neg,neg_smul,
      gradient_in_ortho_coordinates j df,tangent_in_ortho_coordinates j e (L x.snd) J conj v]

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric
