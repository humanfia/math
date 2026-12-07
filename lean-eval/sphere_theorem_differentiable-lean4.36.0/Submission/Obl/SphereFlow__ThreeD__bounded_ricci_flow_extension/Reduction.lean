import Submission.Obl.SphereFlow__ThreeD__bounded_ricci_flow_extension.FullCurvature

namespace Submission.Obl.SphereFlow__ThreeD__bounded_ricci_flow_extension

open Bundle
open scoped Manifold ContDiff
open Submission.Obl.SphereFlow__Ricci__maximalize_classical_flow (Flow)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
  {T : ℝ}
  {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
  {c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}

/-- The dimension-three obligation reduces to continuation under a sectional bound.
The continuation statement is an explicit hypothesis here; this lemma supplies
only the algebraic reduction, not the missing analytic continuation theorem. -/
lemma extension_of_sectional_continuation
    (hF : Flow I M T g c R) (hdim : Module.finrank ℝ E = 3)
    (hcontinue : ∀ K : ℝ,
      (∀ t ∈ Set.Ico 0 T, ∀ x : M, ∀ X Y : (x : M) → TangentSpace I x,
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
        (g t).inner x (X x) (X x) = 1 →
        (g t).inner x (Y x) (Y x) = 1 →
        (g t).inner x (X x) (Y x) = 0 →
        |(g t).inner x (LeanEval.Geometry.SphereTheorem.curv (c t) X Y Y x) (X x)| ≤ K) →
      ∃ (T' : ℝ) (g' : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
        (c' : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
        (R' : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E),
        T < T' ∧ Flow I M T' g' c' R' ∧ ∀ t ∈ Set.Ico 0 T, g' t = g t)
    (hb : ∃ B : ℝ, ∀ t ∈ Set.Ico 0 T, ∀ x (v : TangentSpace I x),
      |LinearMap.trace ℝ E (((R t x).flip v).flip v)| ≤ B * (g t).inner x v v) :
    ∃ (T' : ℝ) (g' : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
      (c' : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
      (R' : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E),
      T < T' ∧ Flow I M T' g' c' R' ∧ ∀ t ∈ Set.Ico 0 T, g' t = g t := by
  obtain ⟨B, hB⟩ := hb
  apply hcontinue (3 * |B| / 2)
  intro t ht x X Y hX hY hXX hYY hXY
  exact flow_sectional_field_bound hF hdim (ricci_bound_abs hB) ht X Y hX hY x hXX hYY hXY

end Submission.Obl.SphereFlow__ThreeD__bounded_ricci_flow_extension
