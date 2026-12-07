import Submission.Obl.SphereFlow__ThreeD__bounded_ricci_flow_extension.Geometry
import Submission.Obl.SphereFlow__Ricci__sectional_full_tensor_bound.Geometry

namespace Submission.Obl.SphereFlow__ThreeD__bounded_ricci_flow_extension

open Bundle
open scoped Manifold ContDiff
open Submission.Obl.SphereFlow__Ricci__maximalize_classical_flow (Flow)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
  {T B : ℝ}
  {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
  {c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}

/-- The sectional estimate expressed on smooth test fields. -/
lemma flow_sectional_field_bound (hF : Flow I M T g c R)
    (hdim : Module.finrank ℝ E = 3)
    (hb : ∀ t ∈ Set.Ico 0 T, ∀ x (v : TangentSpace I x),
      |LinearMap.trace ℝ E (((R t x).flip v).flip v)| ≤ B * (g t).inner x v v)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T)
    (X Y : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)))
    (hY : ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)))
    (x : M) (hXX : (g t).inner x (X x) (X x) = 1)
    (hYY : (g t).inner x (Y x) (Y x) = 1)
    (hXY : (g t).inner x (X x) (Y x) = 0) :
    |(g t).inner x (LeanEval.Geometry.SphereTheorem.curv (c t) X Y Y x) (X x)| ≤
      3 * B / 2 := by
  have hR := (hF.2 t ⟨ht.1, WithTop.coe_lt_coe.mpr ht.2⟩).2.2.2.1
  rw [← hR X Y Y hX hY hY x]
  exact flow_sectional_bound hF hdim hb ht x (X x) (Y x) hXX hYY hXY

/-- In dimension three a relative Ricci bound controls the full curvature tensor.
The constant comes from the sectional estimate and Berger polarization. -/
lemma flow_full_curvature_bound (hF : Flow I M T g c R)
    (hdim : Module.finrank ℝ E = 3) (hB : 0 ≤ B)
    (hb : ∀ t ∈ Set.Ico 0 T, ∀ x (v : TangentSpace I x),
      |LinearMap.trace ℝ E (((R t x).flip v).flip v)| ≤ B * (g t).inner x v v)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) (x : M) (a b d e : TangentSpace I x) :
    |(g t).inner x (R t x a b d) e| ≤
      (12 * B) * Real.sqrt ((g t).inner x a a) * Real.sqrt ((g t).inner x b b) *
        Real.sqrt ((g t).inner x d d) * Real.sqrt ((g t).inner x e e) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g t⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨(g t).inner, flow_metric_slice hF ht, fun _ _ _ => rfl⟩
  obtain ⟨hc, htor, hmet, hR, _⟩ := hF.2 t ⟨ht.1, WithTop.coe_lt_coe.mpr ht.2⟩
  let : CovariantDerivative.ContMDiffCovariantDerivative (c t) ∞ := hc
  have h := Submission.Obl.SphereFlow__Ricci__sectional_full_tensor_bound.tensor_curvature_bound
    (c t) htor hmet (R t) hR (3 * B / 2)
    (fun X Y hX hY y hXX hYY hXY =>
      flow_sectional_field_bound hF hdim hb ht X Y hX hY y hXX hYY hXY) x a b d e
  have hconst : 8 * |3 * B / 2| = 12 * B := by
    rw [abs_of_nonneg (by positivity : 0 ≤ 3 * B / 2)]
    ring
  rw [hconst] at h
  exact h

end Submission.Obl.SphereFlow__ThreeD__bounded_ricci_flow_extension
