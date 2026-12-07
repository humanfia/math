import Mathlib

namespace Submission.Obl.SphereFlow__ThreeD__bounded_ricci_flow_extension

open Filter
open scoped Topology

/-- A pointwise limit of bilinear forms on a finite-dimensional space is again a
continuous bilinear form. -/
lemma exists_bilinear_limit {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {α : Type*} {l : Filter α} [l.NeBot]
    (G : α → V →L[ℝ] V →L[ℝ] ℝ)
    (h : ∀ u v, ∃ a : ℝ, Tendsto (fun t => G t u v) l (𝓝 a)) :
    ∃ A : V →L[ℝ] V →L[ℝ] ℝ, ∀ u v, Tendsto (fun t => G t u v) l (𝓝 (A u v)) := by
  classical
  choose a ha using h
  let L : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ a
    (fun u v w => tendsto_nhds_unique (ha (u + v) w) (by
      simpa only [map_add, add_apply] using (ha u w).add (ha v w)))
    (fun r u v => tendsto_nhds_unique (ha (r • u) v) (by
      simpa only [map_smul, smul_apply] using (ha u v).const_smul r))
    (fun u v w => tendsto_nhds_unique (ha u (v + w)) (by
      simpa only [map_add] using (ha u v).add (ha u w)))
    (fun r u v => tendsto_nhds_unique (ha u (r • v)) (by
      simpa only [map_smul] using (ha u v).const_smul r))
  let A : V →L[ℝ] V →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (V →L[ℝ] ℝ)).toLinearMap.comp L)
  exact ⟨A, ha⟩

end Submission.Obl.SphereFlow__ThreeD__bounded_ricci_flow_extension
