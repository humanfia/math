-- Adapted from LOT tree oai_304_hilbert_smith, obligation o194, session x0692,
-- commit 82d9ccc9b6cdf264ed30d48474226111fc67ce75, file Submission/Obl/hs304_geometric_pole_rows/SemialgebraicSource/SourceModels/HalfspaceNormalization.lean.
-- Earlier source attribution is preserved below.
-- Adapted from this LOT tree oai_304_hilbert_smith, obligation o173, session x0756,
-- commit db2b3e7, file Submission/Obl/hs304_semialgebraic_sphere_comparison/SourceModels/HalfspaceNormalization.lean.
-- Existing source credits, including x0610 source-model provenance, are retained below.
-- Adapted from LOT tree oai_304_hilbert_smith, obligation o165, session x0610,
-- commit 7f573f3, file Submission/Obl/hs304_concrete_sphere_lattice/HalfspaceNormalization.lean.
-- Original attribution comments, where present, are retained below.
import Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels.PolyhedralGauge

set_option autoImplicit false

namespace Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels

open Set
open scoped Pointwise

noncomputable section

/-- Absorbent finite halfspace intersections admit normalized inequalities.
A zero bound forces its corresponding linear functional to vanish. -/
theorem halfspace_normalization {ι E : Type} [Fintype ι]
    [AddCommGroup E] [Module ℝ E] (a : ι → E →ₗ[ℝ] ℝ) (c : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hS : Absorbent ℝ {x : E | ∀ i, a i x ≤ c i}) :
    {x : E | ∀ i, a i x ≤ c i} =
      {x : E | ∀ i, (c i)⁻¹ * a i x ≤ 1} := by
  have hzero : ∀ i, c i = 0 → ∀ x, a i x = 0 := by
    intro i hi
    have hnonpos : ∀ x : E, a i x ≤ 0 := by
      intro x
      obtain ⟨r, hr, y, hy, hxy⟩ := hS.gauge_set_nonempty (x := x)
      rw [← hxy, map_smul, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos hr.le (by simpa only [hi] using hy i)
    intro x
    exact le_antisymm (hnonpos x) (by simpa only [map_neg, neg_nonpos] using hnonpos (-x))
  ext x
  change (∀ i, a i x ≤ c i) ↔ ∀ i, (c i)⁻¹ * a i x ≤ 1
  apply forall_congr'
  intro i
  rcases (hc i).eq_or_lt with hi | hi
  · simp only [← hi, inv_zero, zero_mul, zero_le_one, iff_true]
    rw [hzero i hi.symm x]
  · rw [inv_mul_le_iff₀ hi, mul_one]

/-- Consequently the actual Minkowski gauge of any such intersection has
the normalized finite-max formula. -/
theorem gauge_halfspace_normalization {ι E : Type} [Fintype ι]
    [AddCommGroup E] [Module ℝ E] (a : ι → E →ₗ[ℝ] ℝ) (c : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hS : Absorbent ℝ {x : E | ∀ i, a i x ≤ c i}) (x : E) :
    gauge {y : E | ∀ i, a i y ≤ c i} x =
      polyhedralGauge (fun i => (c i)⁻¹ • a i) x := by
  rw [halfspace_normalization a c hc hS]
  exact gauge_halfspace_eq_polyhedralGauge (fun i => (c i)⁻¹ • a i) x

end

end Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels
