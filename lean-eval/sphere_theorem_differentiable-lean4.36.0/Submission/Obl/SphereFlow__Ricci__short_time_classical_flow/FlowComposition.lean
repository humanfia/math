import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.LocalGaugeFlow
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.FieldPullback

/-! Composition of time-dependent manifold flows. -/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
namespace ChartFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

lemma Solves.mono {W : ℝ → (x : M) → TangentSpace I x} {F : ℝ → M → M} {D S : Set ℝ}
    (h : Solves W F D) (hsub : S ⊆ D) : Solves W F S :=
  fun t ht x => (h t (hsub ht) x).mono hsub

lemma Solves.timeDerivative {W : ℝ → (x : M) → TangentSpace I x}
    {F : ℝ → M → M} {D : Set ℝ} (h : Solves W F D) (hD : UniqueDiffOn ℝ D)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (Function.uncurry F) (D ×ˢ univ))
    {t : ℝ} (ht : t ∈ D) (y : M) :
    mfderivWithin (𝓘(ℝ, ℝ).prod I) I (Function.uncurry F) (D ×ˢ univ) (t, y) (1, 0) =
      W t (F t y) := by
  have hinc : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I)
      (fun s : ℝ => (s, y)) D t ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] E)) :=
    (hasMFDerivAt_id t).hasMFDerivWithinAt.prodMk (hasMFDerivAt_const y t).hasMFDerivWithinAt
  have hcomp := ((hF (t, y) ⟨ht, mem_univ _⟩).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt.comp t hinc
    (fun (s : ℝ) (hs : s ∈ D) =>
      (show s ∈ (fun s : ℝ => (s, y)) ⁻¹' (D ×ˢ univ) from ⟨hs, mem_univ y⟩))
  have heq := (hD.uniqueMDiffOn t ht).eq hcomp (h t ht y)
  let L : (ℝ × E) →L[ℝ] E := mfderivWithin (𝓘(ℝ, ℝ).prod I) I
    (Function.uncurry F) (D ×ˢ univ) (t, y)
  have heq' : L.comp ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] E)) =
      (1 : ℝ →L[ℝ] ℝ).smulRight (W t (F t y) : E) := heq
  have hval := congrArg (fun L : ℝ →L[ℝ] E => L 1) heq'
  change L (1, 0) = (1 : ℝ) • (W t (F t y) : E) at hval
  rw [one_smul] at hval
  exact hval

/-- Composing flows adds the transported velocity to the first velocity. -/
lemma Solves.comp {U V : ℝ → (x : M) → TangentSpace I x}
    {F G : ℝ → M → M} {D : Set ℝ}
    (hFode : Solves U F D) (hGode : Solves V G D) (hD : UniqueDiffOn ℝ D)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (Function.uncurry F) (D ×ˢ univ))
    {t : ℝ} (ht : t ∈ D) (x : M) :
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun s => F s (G s x)) D t
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (U t (F t (G t x)) + mfderiv I I (F t) (G t x) (V t (G t x)))) := by
  have harg := (hasMFDerivAt_id t).hasMFDerivWithinAt.prodMk (hGode t ht x)
  have hcomp := ((hF (t, G t x) ⟨ht, mem_univ _⟩).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt.comp t harg
    (fun (s : ℝ) (hs : s ∈ D) => (show s ∈ (fun s : ℝ => (s, G s x)) ⁻¹' (D ×ˢ univ) from ⟨hs, mem_univ _⟩))
  let L : (ℝ × E) →L[ℝ] E := mfderivWithin (𝓘(ℝ, ℝ).prod I) I
    (Function.uncurry F) (D ×ˢ univ) (t, G t x)
  let u : E := U t (F t (G t x))
  let v : E := V t (G t x)
  let dF : E →L[ℝ] E := mfderiv I I (F t) (G t x)
  have hlin : L.comp ((ContinuousLinearMap.id ℝ ℝ).prod
      ((1 : ℝ →L[ℝ] ℝ).smulRight v)) = (1 : ℝ →L[ℝ] ℝ).smulRight (u + dF v) := by
    apply ContinuousLinearMap.ext_ring
    change L (1, (1 : ℝ) • v) = (1 : ℝ) • (u + dF v)
    simp only [one_smul]
    have hsplit : ((1 : ℝ), v) = (1, 0) + (0, v) := by simp
    rw [hsplit, map_add]
    exact congrArg₂ (· + ·) (hFode.timeDerivative hD hF ht (G t x))
      (spatial_mfderivWithin F hF ht (G t x) (V t (G t x))).symm
  exact hcomp.congr_mfderiv hlin

/-- Pulling the additional velocity back before composing gives the sum of the original fields. -/
lemma Solves.comp_mpullback {U V : ℝ → (x : M) → TangentSpace I x}
    {F G : ℝ → M → M} {D : Set ℝ}
    (hFode : Solves U F D)
    (hGode : Solves (fun t x => (mfderiv I I (F t) x).inverse (V t (F t x))) G D)
    (hD : UniqueDiffOn ℝ D)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (Function.uncurry F) (D ×ˢ univ))
    (hi : ∀ t ∈ D, ∀ x, (mfderiv I I (F t) x).IsInvertible) :
    Solves (fun t x => U t x + V t x) (fun t x => F t (G t x)) D := by
  intro t ht x
  have h := hFode.comp hGode hD hF ht x
  apply h.congr_mfderiv
  congr 1
  exact congrArg (fun v : TangentSpace I (F t (G t x)) => U t (F t (G t x)) + v)
    ((hi t ht (G t x)).self_apply_inverse (V t (F t (G t x))))

end ChartFlow
end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
