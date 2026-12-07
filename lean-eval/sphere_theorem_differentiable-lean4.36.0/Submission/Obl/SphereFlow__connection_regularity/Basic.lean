import Mathlib
import Submission.Seed.SphereBridge

/-!
Local smoothness tools for finite-dimensional linear maps and directional derivatives.
-/

open Bundle Set Function
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__connection_regularity

section LinearMaps
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ∞ω} {x : M} {f : M → F →L[ℝ] G}

/-- Smoothness of a finite-dimensional family of linear maps can be tested on each vector. -/
lemma contMDiffAt_clm_of_apply
    (h : ∀ v, ContMDiffAt I 𝓘(ℝ, G) n (fun y ↦ f y v) x) :
    ContMDiffAt I 𝓘(ℝ, F →L[ℝ] G) n f x := by
  let d := Module.finrank ℝ F
  have hd : d = Module.finrank ℝ (Fin d → ℝ) := (Module.finrank_fin_fun ℝ).symm
  let e₁ := ContinuousLinearEquiv.ofFinrankEq hd
  let e₂ := (e₁.arrowCongr (1 : G ≃L[ℝ] G)).trans (ContinuousLinearEquiv.piRing (Fin d))
  rw [← id_comp f, ← e₂.symm_comp_self]
  exact e₂.symm.contDiff.comp_contMDiffAt (contMDiffAt_pi_space.mpr fun i ↦ h _)

end LinearMaps

section Derivatives
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x : M} {f : M → F} {X : Π y : M, TangentSpace I y}

/-- Differentiating a smooth vector-valued function along a smooth vector field is smooth. -/
lemma contMDiffAt_mvfderiv_apply (hf : ContMDiffAt I 𝓘(ℝ, F) ∞ f x)
    (hX : ContMDiffAt I I.tangent ∞ (T% X) x) :
    ContMDiffAt I 𝓘(ℝ, F) ∞ (fun y ↦ mvfderiv I f y (X y)) x := by
  have hd := hf.mfderiv_const (m := ∞) (by simp)
  have ha := hd.clm_apply_of_inCoordinates hX hf
  exact (contMDiff_snd_tangentBundle_modelSpace F 𝓘(ℝ, F)).contMDiffAt.comp x ha

end Derivatives

end Submission.Obl.SphereFlow__connection_regularity
