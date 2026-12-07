import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.PinchingRegion
import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
import Submission.Obl.SphereFlow__Hamilton__compact_tensor_maximum_principle

open Set Bundle
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay

open Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

noncomputable def frameCurvatureArray
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x) (x : M) :
    CurvatureArray (Module.finrank ℝ E) :=
  fun i j k l => g.inner x (LeanEval.Geometry.SphereTheorem.curv D (X i) (X j) (X l) x) (X k x)

/-- The accepted compact tensor maximum principle preserves the quantitative
power-pinching region along the geometric Ricci flow. -/
theorem powerPinching_preserved_by_flow (hn : 3 ≤ Module.finrank ℝ E) {ε : ℝ}
    (hε : 0 < ε) (hsmall : 10 * (Module.finrank ℝ E : ℝ) ^ 6 * ε < 1)
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) (T : ℝ)
    (hg : MetricTests g (Ico 0 T)) (hD : ConnectionTests g D (Ico 0 T))
    (hRF : RicciTests g D (Ico 0 T))
    (hinit : ∀ X : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x,
      (∀ i, ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X i x))) →
      ∀ x : M, (∀ i j, (g 0).inner x (X i x) (X j x) = if i = j then 1 else 0) →
      frameCurvatureArray (g 0) (D 0) X x ∈ powerPinchingSet (Module.finrank ℝ E) ε) :
    ∀ t ∈ Ico 0 T, ∀ X : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x,
      (∀ i, ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X i x))) →
      ∀ x : M, (∀ i j, (g t).inner x (X i x) (X j x) = if i = j then 1 else 0) →
      frameCurvatureArray (g t) (D t) X x ∈ powerPinchingSet (Module.finrank ℝ E) ε := by
  intro t ht X hX x horth
  by_cases ht₀ : t = 0
  · subst t
    exact hinit X hX x horth
  obtain ⟨K, hK, u, P, hu, hder, hdiff, hrange⟩ :=
    Submission.SphereFlow.Hamilton.curvature_diffusion_realization g D T hD hg hRF
      t (lt_of_le_of_ne ht.1 (Ne.symm ht₀)) ht.2
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hzero : ∀ z : K, u 0 z ∈ powerPinchingSet (Module.finrank ℝ E) ε := by
    intro z
    have hz : u 0 z ∈ range (u 0) := mem_range_self z
    rw [hrange 0 ⟨le_rfl, ht.1⟩] at hz
    obtain ⟨Y, hY, y, hframe, heq⟩ := hz
    exact heq ▸ hinit Y hY y hframe
  have hpres := Submission.SphereFlow.Hamilton.compact_tensor_maximum_principle
    (Module.finrank ℝ E) t u P (powerPinchingSet (Module.finrank ℝ E) ε)
    (powerPinchingSet_closed hn ε) (powerPinchingSet_convex hn hε.le)
    (powerPinchingSet_ode_invariant hn hε hsmall) hu hder hdiff hzero
  have hframe : frameCurvatureArray (g t) (D t) X x ∈ range (u t) := by
    rw [hrange t ⟨ht.1, le_rfl⟩]
    exact ⟨X, hX, x, horth, rfl⟩
  obtain ⟨z, hz⟩ := hframe
  exact hz ▸ hpres t ⟨ht.1, le_rfl⟩ z

end Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay
