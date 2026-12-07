import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.IntegratingFactors
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.Anisotropy

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A power estimate on the full normalized Ricci defect gives exactly the metric
lower bound needed in the frozen target. This is stronger than pointwise decay of
the traceless part: it also controls the scalar part relative to the extinction
scale. -/
lemma normalized_metric_lower_bound_of_ricci_defect
    (T : ℝ) (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (hT : 0 < T)
    (hflow : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
      HasDerivWithinAt (fun s => (g s).inner x v v)
        (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)) (Ico 0 T) t)
    (hdefect : ∃ C α : ℝ, 0 ≤ C ∧ 0 < α ∧
      ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
        |2 * (T - t) * LinearMap.trace ℝ E (((R t x).flip v).flip v) -
            (g t).inner x v v| ≤ C * (T - t) ^ α * (g t).inner x v v) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
      κ * (g 0).inner x v v ≤ (4 * (T - t))⁻¹ * (g t).inner x v v := by
  obtain ⟨C, α, hC, hα, he⟩ := hdefect
  refine ⟨Real.exp (-(C / α) * T ^ α) / (4 * T), by positivity, ?_⟩
  intro t ht x v
  let q : ℝ → ℝ := fun s => (4 * (T - s))⁻¹ * (g s).inner x v v
  let q' : ℝ → ℝ := fun s =>
    ((g s).inner x v v - 2 * (T - s) *
      LinearMap.trace ℝ E (((R s x).flip v).flip v)) / (4 * (T - s) ^ 2)
  have hq : 0 ≤ q 0 := mul_nonneg (by positivity)
    (((g 0).toCore x).re_inner_nonneg v)
  have hd : ∀ s ∈ Ico 0 T, HasDerivWithinAt q (q' s) (Ico 0 T) s :=
    fun s hs => hasDerivWithinAt_normalized_pairing (hflow s hs x v) hs.2
  have hb : ∀ s ∈ Ico 0 T, |q' s| ≤ C * (T - s) ^ (α - 1) * q s := by
    intro s hs
    have h := abs_normalized_derivative_le hs.2 (he s hs x v)
    have heq : (C * (T - s) ^ α) / (T - s) = C * (T - s) ^ (α - 1) := by
      rw [Real.rpow_sub_one (sub_pos.mpr hs.2).ne']
      ring
    rw [heq] at h
    exact h
  have h := lower_bound_of_relative_power_derivative hT hC hα hq hd hb t ht
  simpa only [q, sub_zero, div_eq_mul_inv, mul_assoc] using h

variable [IsManifold I (⊤ : ℕ∞) M]

/-- Time-derivative estimates for every chart jet give the exact chartwise
convergence statement used by the frozen target. The neighbourhood is chosen
before the derivative order, as required there. -/
lemma chartwise_convergence_of_power_bounds
    (T : ℝ) (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (hjets : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
        (fun x => Bundle.TotalSpace.mk' E x (X x)) →
      ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
        (fun x => Bundle.TotalSpace.mk' E x (Y x)) →
      ∀ x₀ : M, ∃ U ∈ nhds (extChartAt I x₀ x₀),
        ∀ k : ℕ, ∃ a C α : ℝ, a < T ∧ 0 < α ∧
          ∃ D : ℝ → E → ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ,
            (∀ z ∈ U, ∀ t ∈ Ioo a T,
              HasDerivAt (fun t => iteratedFDeriv ℝ k
                (fun y => (4 * (T - t))⁻¹ * (g t).inner ((extChartAt I x₀).symm y)
                  (X ((extChartAt I x₀).symm y)) (Y ((extChartAt I x₀).symm y))) z)
                (D t z) t) ∧
            (∀ t ∈ Ioo a T, ∀ z ∈ U, ‖D t z‖ ≤ C * (T - t) ^ (α - 1))) :
    ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
        (fun x => Bundle.TotalSpace.mk' E x (X x)) →
      ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
        (fun x => Bundle.TotalSpace.mk' E x (Y x)) →
      ∀ x₀ : M, ∃ U ∈ nhds (extChartAt I x₀ x₀), ∀ k : ℕ,
        ∃ F : E → ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ,
          TendstoUniformlyOn (fun t z => iteratedFDeriv ℝ k
            (fun y => (4 * (T - t))⁻¹ * (g t).inner ((extChartAt I x₀).symm y)
              (X ((extChartAt I x₀).symm y)) (Y ((extChartAt I x₀).symm y))) z)
            F (nhdsWithin T (Iio T)) U := by
  intro X Y hX hY x₀
  obtain ⟨U, hU, h⟩ := hjets X Y hX hY x₀
  refine ⟨U, hU, ?_⟩
  intro k
  obtain ⟨a, C, α, ha, hα, D, hd, hb⟩ := h k
  exact exists_uniformLimit_of_power_derivative_bound _ D ha hα hd hb

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
