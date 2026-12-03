/-
Adapted from: here:o079
Characteristic cone geometry, smooth slice identities, and common-sequence tools.
Written by session x0290 from the supplied Section 6 argument and Mathlib.
-/

import Submission.Lib.BR3CharacteristicTools.Geometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp

namespace Submission.Lib.BR3CharacteristicTools

open Set Filter Metric
open scoped Topology

/-- Equally Lipschitz errors that vanish on a dense set vanish uniformly
on every compact subset of its closure. This includes the cone's faces. -/
theorem uniform_error_on_compact_of_dense {V : Type*} [PseudoMetricSpace V]
    {H : ℕ → V → ℝ} {K : NNReal} (hH : ∀ l, LipschitzWith K (H l))
    {T Q : Set V} (hQ : IsCompact Q) (hQT : Q ⊆ closure T)
    (hT : ∀ ξ ∈ T, Tendsto (fun l => H l ξ) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ l in atTop, ∀ ξ ∈ Q, |H l ξ| ≤ ε := by
  classical
  let δ : ℝ := ε / (2 * ((K : ℝ) + 1))
  have hK : 0 ≤ (K : ℝ) := K.coe_nonneg
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hKδ : (K : ℝ) * δ ≤ ε / 2 := by
    calc
      _ ≤ ((K : ℝ) + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _ = ε / 2 := by
        dsimp [δ]
        field_simp
  have hcover : Q ⊆ ⋃ ξ ∈ T, ball ξ δ := by
    intro ξ hξ
    obtain ⟨η, hη, hdist⟩ := Metric.mem_closure_iff.mp (hQT hξ) δ hδ
    exact mem_iUnion.mpr ⟨η, mem_iUnion.mpr ⟨hη, hdist⟩⟩
  obtain ⟨T', hT'T, hfin, hcover'⟩ := hQ.elim_finite_subcover_image
    (fun _ _ => isOpen_ball) hcover
  have hevent : ∀ᶠ l in atTop, ∀ ξ ∈ T', dist (H l ξ) 0 < ε / 2 := by
    apply (eventually_all_finite hfin).mpr
    intro ξ hξ
    exact (hT ξ (hT'T hξ)) (ball_mem_nhds _ (half_pos hε))
  filter_upwards [hevent] with l hl ξ hξ
  obtain ⟨η, hη, hξη⟩ := mem_iUnion₂.mp (hcover' hξ)
  have hdist : dist (H l ξ) 0 < ε := by
    calc
      _ ≤ dist (H l ξ) (H l η) + dist (H l η) 0 := dist_triangle _ _ _
      _ ≤ (K : ℝ) * dist ξ η + dist (H l η) 0 :=
        add_le_add ((hH l).dist_le_mul ξ η) le_rfl
      _ ≤ (K : ℝ) * δ + dist (H l η) 0 :=
        add_le_add (mul_le_mul_of_nonneg_left hξη.le hK) le_rfl
      _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hKδ (hl η hη)
      _ = ε := by ring
  simpa [Real.dist_eq] using hdist.le

/-- Uniform convergence on bounded parts of a closed depth cone follows
from convergence on any subset dense in that cone. -/
theorem uniform_error_on_depthCone_of_dense {n : ℕ}
    (c : Fin n → ℝ) (E : Finset (Fin n × Fin n))
    {H : ℕ → (Fin (n + 1) → ℝ) → ℝ} {K : NNReal}
    (hH : ∀ l, LipschitzWith K (H l)) {T : Set (Fin (n + 1) → ℝ)}
    (hCT : depthCone c E ⊆ closure T)
    (hT : ∀ ξ ∈ T, Tendsto (fun l => H l ξ) atTop (𝓝 0))
    {R ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ l in atTop, ∀ ξ : Fin (n + 1) → ℝ,
      ξ ∈ depthCone c E → ‖ξ‖ ≤ R → |H l ξ| ≤ ε := by
  have hcompact : IsCompact (depthCone c E ∩ closedBall 0 R) :=
    (isCompact_closedBall 0 R).inter_left (isClosed_depthCone c E)
  have huniform := uniform_error_on_compact_of_dense hH hcompact
    (fun ξ hξ => hCT hξ.1) hT hε
  filter_upwards [huniform] with l hl ξ hξ hnorm
  exact hl ξ ⟨hξ, by simpa using hnorm⟩

end Submission.Lib.BR3CharacteristicTools
