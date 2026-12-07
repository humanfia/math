-- Adapted from LOT o068/x0161, 64994e8, Submission/Obl/Surgery__framedTorusMomentProduct/ConfigurationOrientation.lean.
-- Adapted from LOT o003/x0008, 11ad1df, Submission/Obl/Disk__nontrivialFundamentalGroup/ConfigurationOrientation.lean.
import Submission.Obl.Surgery__localizedTetrahedronTori.SwitchExcision

/-! # The positive change of configuration density off a static cut -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.ConfigurationOrientation

open Submission.Lib.TetrahedronIntegral Set Function Filter Topology SwitchSupport
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
open scoped ContDiff Manifold

noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem det_ne_zero (e : X ≃ₘ[ℝ] X) (p : X) : (fderiv ℝ e p).det ≠ 0 := by
  have he : (e.symm : X → X) ∘ e = id := funext e.symm_apply_apply
  have chain := fderiv_comp p (e.symm.contDiff.differentiable (by simp) _) (e.contDiff.differentiable (by simp) p)
  rw [he,fderiv_id] at chain
  have h := congrArg (fun f : X →L[ℝ] X ↦ LinearMap.det f.toLinearMap) chain
  change LinearMap.det LinearMap.id = LinearMap.det
    ((fderiv ℝ e.symm (e p)).toLinearMap.comp (fderiv ℝ e p).toLinearMap) at h
  rw [LinearMap.det_id,LinearMap.det_comp] at h
  intro hz
  change LinearMap.det (fderiv ℝ e p).toLinearMap = 0 at hz
  rw [hz,mul_zero] at h
  exact one_ne_zero h

/-- A Euclidean diffeomorphism which fixes one open germ has positive
Jacobian everywhere. -/
theorem det_positive (e : X ≃ₘ[ℝ] X) {x₀ : X} (h₀ : (e : X → X) =ᶠ[𝓝 x₀] id) (x : X) :
    0 < (fderiv ℝ e x).det := by
  let J (x : X) := (fderiv ℝ e x).det
  have hu : J x₀ = 1 := by
    unfold J
    rw [h₀.fderiv_eq,fderiv_id]
    exact LinearMap.det_id
  have cont : Continuous J := ContinuousLinearMap.continuous_det.comp (e.contDiff.continuous_fderiv (by simp))
  by_contra! hn
  obtain ⟨z,hz⟩ := intermediate_value_univ x x₀ cont (show (0:ℝ) ∈ Icc (J x) (J x₀) from ⟨hn,hu ▸ zero_le_one⟩)
  exact det_ne_zero e z hz

/-- Different vertices can lie on different sides of a cut. -/
def applyFour (f : Fin 4 → E → E) (z : Total) : Total :=
  packConfiguration (parameter z) (fun i ↦ f i (vertex z i))

theorem smooth_four {f : Fin 4 → E → E} (hf : ∀ i, ContDiff ℝ ∞ (f i)) : ContDiff ℝ ∞ (applyFour f) :=
  smooth_packConfiguration.comp (contDiff_parameter.prodMk (contDiff_pi.mpr fun i ↦ (hf i).comp (contDiff_vertex i)))

private theorem four_inverse (g : Fin 4 → E → E) (f : Fin 4 → E → E) (h : ∀ i, LeftInverse (g i) (f i)) (z : Total) :
    applyFour g (applyFour f z) = z := by
  simp only [applyFour,parameter_packConfiguration,vertex_packConfiguration]
  exact (congrArg (packConfiguration (parameter z)) (funext (fun i ↦ h i (vertex z i)))).trans (packConfiguration_eta z)

def diffeoFour (e : Fin 4 → E ≃ₘ[ℝ] E) : Total ≃ₘ[ℝ] Total where
  toEquiv := ⟨applyFour (fun i ↦ e i),applyFour (fun i ↦ (e i).symm),
    four_inverse _ _ (fun i ↦ (e i).symm_apply_apply),four_inverse _ _ (fun i ↦ (e i).apply_symm_apply)⟩
  contMDiff_toFun := (smooth_four (fun i ↦ (e i).contDiff)).contMDiff
  contMDiff_invFun := (smooth_four (fun i ↦ (e i).symm.contDiff)).contMDiff

theorem four_germ {f g : Fin 4 → E → E} {z : Total} (h : ∀ i, f i =ᶠ[𝓝 (vertex z i)] g i) :
    applyFour f =ᶠ[𝓝 z] applyFour g := by
  have all := Filter.eventually_all.mpr (fun i ↦ (contDiff_vertex i).continuous.continuousAt.eventually (h i))
  filter_upwards [all] with y hy
  exact congrArg (packConfiguration (parameter y)) (funext (fun i ↦ hy i))

theorem four_pos (e : Fin 4 → E ≃ₘ[ℝ] E) (h : ∀ i, ∃ u : E, (e i : E → E) =ᶠ[𝓝 u] id) (z : Total) :
    0 < (fderiv ℝ (diffeoFour e) z).det := by
  choose u hu using h
  let z₀ := packConfiguration 0 u
  have he : applyFour (fun i ↦ (e i : E → E)) =ᶠ[𝓝 z₀] applyFour (fun _ ↦ id) := by
    apply four_germ
    intro i
    simpa only [z₀,vertex_packConfiguration] using hu i
  have hid : applyFour (fun _ ↦ id) = id := funext packConfiguration_eta
  apply det_positive (diffeoFour e) (x₀ := z₀) _ z
  exact hid ▸ he

/-- An ambient cut map only needs a smooth orientation-preserving completion
in a neighborhood of each of the four evaluated points. -/
theorem positive_change {f : E → E} {z : Total}
    (h : ∀ i, ∃ e : E ≃ₘ[ℝ] E, f =ᶠ[𝓝 (vertex z i)] e ∧ ∃ u : E, (e : E → E) =ᶠ[𝓝 u] id) :
    0 < (fderiv ℝ (changeVertices (fun p ↦ f p.2)) z).det := by
  choose e he hu using h
  have hc := four_germ (f := fun _ ↦ f) (g := fun i ↦ e i) he
  change 0 < (fderiv ℝ (applyFour (fun _ ↦ f)) z).det
  rw [hc.fderiv_eq]
  exact four_pos e hu z

end
end Submission.Obl.Surgery__localizedTetrahedronTori.ConfigurationOrientation
