/- Adapted from this workspace's o113/x0269, commit 71317c141f8133f7d9c01c6ca76bb1125fede697. -/
import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.NormalCoordinates

/-!
# Constructing the quadratic correction from the metric

The first metric jet and the inverse metric determine the symmetric
Christoffel symbol needed by `normalCoordinateMap`. Thus its compatibility
assumption does not require additional geometric data.
-/

open Set Filter
open scoped Topology ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- Fix the canonical operator-norm structures before elaborating the third
-- curried argument; inference otherwise takes an incompatible intermediate path.
noncomputable local instance MetricJet_local_1 : NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance MetricJet_local_2 : NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
noncomputable local instance MetricJet_local_3 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance MetricJet_local_4 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

/-- Koszul's formula with its vector index lowered by the metric. -/
noncomputable def metricKoszul
    (D : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  let S := (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  let K : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ := D + (S.comp D).flip
  let L : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ := K - S.comp D.flip
  (1 / 2 : ℝ) • L

lemma metricKoszul_apply (D : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (a b c : E) :
    metricKoszul D a b c = (D a b c + D b c a - D c a b) / 2 := by
  simp [metricKoszul, ContinuousLinearMap.flip_apply]
  ring

/-- Raise the last index of the Koszul formula by the inverse metric. -/
noncomputable def metricChristoffel
    (B : E →L[ℝ] E →L[ℝ] ℝ) (D : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :
    E →L[ℝ] E →L[ℝ] E :=
  (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E B.inverse).comp (metricKoszul D)

lemma metricChristoffel_apply
    (B : E →L[ℝ] E →L[ℝ] ℝ) (D : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (a b : E) :
    metricChristoffel B D a b = B.inverse (metricKoszul D a b) := rfl

lemma metricChristoffel_pairing
    {B : E →L[ℝ] E →L[ℝ] ℝ} (hB : B.IsInvertible)
    (D : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (a b c : E) :
    B (metricChristoffel B D a b) c = (D a b c + D b c a - D c a b) / 2 := by
  rw [metricChristoffel_apply, hB.self_apply_inverse, metricKoszul_apply]

lemma metricChristoffel_symmetric
    (B : E →L[ℝ] E →L[ℝ] ℝ) {D : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ}
    (hD : ∀ a b c, D a b c = D a c b) (a b : E) :
    metricChristoffel B D a b = metricChristoffel B D b a := by
  rw [metricChristoffel_apply, metricChristoffel_apply]
  congr 1
  ext c
  simp only [metricKoszul_apply]
  rw [hD a b c, hD b c a, hD c a b]
  ring

/-- The inverse-metric Koszul symbol satisfies compatibility with the metric's
first derivative. -/
lemma metricChristoffel_compatible
    {B : E →L[ℝ] E →L[ℝ] ℝ} (hB : B.IsInvertible)
    (hsym : ∀ a b, B a b = B b a)
    {D : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ}
    (hD : ∀ a b c, D a b c = D a c b) (v a b : E) :
    D v a b = B (metricChristoffel B D v a) b +
      B a (metricChristoffel B D v b) := by
  rw [hsym a, metricChristoffel_pairing hB, metricChristoffel_pairing hB]
  rw [hD v b a, hD a b v, hD b v a]
  ring

/-- Every differentiable symmetric nondegenerate metric admits quadratic
coordinates whose first metric derivatives vanish. -/
theorem metric_normalCoordinateMap_hasFDerivAt_zero
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} {D : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ}
    (hG : HasFDerivAt G D 0) (hB : (G 0).IsInvertible)
    (hsym : ∀ᶠ x in 𝓝 (0 : E), ∀ a b, G x a b = G x b a) (a b : E) :
    HasFDerivAt
      (fun x => G (normalCoordinateMap (metricChristoffel (G 0) D) x)
        (fderiv ℝ (normalCoordinateMap (metricChristoffel (G 0) D)) x a)
        (fderiv ℝ (normalCoordinateMap (metricChristoffel (G 0) D)) x b))
      (0 : E →L[ℝ] ℝ) 0 := by
  have hD := metric_derivative_symmetric hG hsym
  exact normalCoordinateMap_metric_hasFDerivAt_zero hG _
    (metricChristoffel_symmetric _ hD)
    (metricChristoffel_compatible hB (hsym.self_of_nhds) hD) a b

/-- The metric determines regular local coordinates inside any prescribed
neighborhood of the center, with vanishing first metric derivatives. -/
theorem exists_metric_normal_coordinates [CompleteSpace E]
    {G : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hG : DifferentiableAt ℝ G 0) (hB : (G 0).IsInvertible)
    (hsym : ∀ᶠ x in 𝓝 (0 : E), ∀ a b, G x a b = G x b a)
    {U : Set E} (hU : U ∈ 𝓝 (0 : E)) :
    ∃ (Ψ : E → E) (V : Set E),
      ContDiff ℝ (∞ : ℕ∞ω) Ψ ∧ Ψ 0 = 0 ∧
      HasFDerivAt Ψ (ContinuousLinearMap.id ℝ E) 0 ∧
      IsOpen V ∧ (0 : E) ∈ V ∧ InjOn Ψ V ∧ MapsTo Ψ V U ∧
      (∀ x ∈ V, Function.Injective (fderiv ℝ Ψ x)) ∧
      ∀ a b, HasFDerivAt
        (fun x => G (Ψ x) (fderiv ℝ Ψ x a) (fderiv ℝ Ψ x b))
        (0 : E →L[ℝ] ℝ) 0 := by
  let Γ := metricChristoffel (G 0) (fderiv ℝ G 0)
  let Ψ := normalCoordinateMap Γ
  have hΓ : ∀ a b, Γ a b = Γ b a :=
    metricChristoffel_symmetric _ (metric_derivative_symmetric hG.hasFDerivAt hsym)
  obtain ⟨W, hWo, hW0, hWi, hWd⟩ := normalCoordinateMap_regular_on_nhds Γ hΓ
  have hΨ := normalCoordinateMap_contDiff Γ
  have hΨ0 : Ψ 0 = 0 := normalCoordinateMap_zero Γ
  have hpre : Ψ ⁻¹' U ∈ 𝓝 (0 : E) := by
    exact hΨ.continuous.continuousAt.preimage_mem_nhds
      (by simpa only [normalCoordinateMap_zero] using hU)
  obtain ⟨V, hVU, hVo, hV0⟩ := mem_nhds_iff.mp (inter_mem (hWo.mem_nhds hW0) hpre)
  refine ⟨Ψ, V, hΨ, hΨ0, normalCoordinateMap_hasFDerivAt_zero Γ,
    hVo, hV0, hWi.mono (fun x hx => (hVU hx).1),
    (fun x hx => (hVU hx).2), (fun x hx => hWd x (hVU hx).1), ?_⟩
  exact metric_normalCoordinateMap_hasFDerivAt_zero hG.hasFDerivAt hB hsym

end Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
