/- Adapted from: here:o267
   Session x0945, commit83b193ae, Submission/Obl/k4_original_potential_reference_completion/GraphPencilWitnesses.lean.
   Actual witness/polynomial certificate export; earlier provenance retained. -/
import Submission.Lib.K4PotentialStripAtlas.Basic
import Submission.Lib.K4PotentialStripAtlas.FiniteVelocityWitnesses
import Submission.Lib.K4PotentialStripAtlas.ObservedPencilCertificates
import Submission.Lib.K4PotentialStripAtlas.CoarsePlaneAssignments

namespace Submission.Lib.K4PotentialStripAtlas.GraphPencilWitnesses
open Submission.Lib.K4PotentialPlaneMenus

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- One graph strip and one short horizontal interval lie in a small actual
velocity ball. Its offset is unrestricted. -/
theorem graph_interval_subset_ball {v : Plane} {a b δ r w : ℝ}
    (ha : |a| ≤ 1) (hstrip : |v 1 - a * v 0 - b| ≤ δ) (hv : |v 0 - w| ≤ r) :
    dist v (WithLp.toLp 2 ![w, a * w + b]) ≤ δ + 2 * r := by
  have h1 : |v 1 - (a * w + b)| ≤ δ + r := by
    have he : v 1 - (a * w + b) = (v 1 - a * v 0 - b) + a * (v 0 - w) := by ring
    rw [he]
    apply (abs_add_le _ _).trans
    apply add_le_add hstrip
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul ha hv (abs_nonneg _) zero_le_one
  rw [dist_eq_norm]
  have hh := Submission.Lib.K4ChartLifting.plane_norm_le (v - WithLp.toLp 2 ![w, a * w + b])
  change ‖v - WithLp.toLp 2 ![w, a * w + b]‖ ≤ _
  have h0 : |(v - WithLp.toLp 2 ![w, a * w + b]) 0| ≤ r := hv
  have h1' : |(v - WithLp.toLp 2 ![w, a * w + b]) 1| ≤ δ + r := h1
  exact hh.trans ((add_le_add h0 h1').trans_eq (by ring))

/-- Angular ball caps on the SAME original narrow state select any fixed
number of actual rows separated in the graph parameter. -/
theorem graph_pencil_witnesses_of_ball_cap
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : Set Ω)
    (V : Ω → Plane) (a b δ r : ℝ) (cap : ENNReal) (ha : |a| ≤ 1)
    (hstrip : ∀ p ∈ A, |V p 1 - a * V p 0 - b| ≤ δ)
    (hball : ∀ c : Plane, μ (A ∩ {p | dist (V p) c ≤ δ + 2 * r}) ≤ cap) :
    ∀ n : ℕ, (n : ENNReal) * cap < μ A →
      ∃ p : Fin n → Ω, (∀ i, p i ∈ A) ∧
        ∀ i j, i ≠ j → r < |V (p i) 0 - V (p j) 0| := by
  apply finite_separated_velocity_witnesses μ A (fun p => V p 0) r cap
  intro w
  apply (measure_mono ?_).trans (hball (WithLp.toLp 2 ![w, a * w + b]))
  rintro p ⟨hp, hv⟩
  exact ⟨hp, graph_interval_subset_ball ha (hstrip p hp) hv⟩

/-- Every selected row is close to the pencil through ANY target row in
the strip. A fine global slope net only adds its stated rounding error. -/
theorem graph_pencil_direction_error {v v0 : Plane} {a af b δ B ζ : ℝ}
    (ha : |af - a| ≤ ζ) (hv : |v 0| ≤ B) (hv0 : |v0 0| ≤ B)
    (hstrip : |v 1 - a * v 0 - b| ≤ δ) (hstrip0 : |v0 1 - a * v0 0 - b| ≤ δ) :
    |v0 1 + (v 0 - v0 0) * af - v 1| ≤ 2 * δ + 2 * B * ζ := by
  have hparam : |v 0 - v0 0| ≤ 2 * B := (abs_sub _ _).trans ((add_le_add hv hv0).trans_eq (by ring))
  have he : v0 1 + (v 0 - v0 0) * af - v 1 =
      ((v0 1 - a * v0 0 - b) - (v 1 - a * v 0 - b)) + (v 0 - v0 0) * (af - a) := by ring
  rw [he]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · exact (abs_sub _ _).trans ((add_le_add hstrip0 hstrip).trans_eq (by ring))
  · rw [abs_mul]
    exact mul_le_mul hparam ha (abs_nonneg _) (by linarith [abs_nonneg (v 0), hv])

end

end Submission.Lib.K4PotentialStripAtlas.GraphPencilWitnesses
