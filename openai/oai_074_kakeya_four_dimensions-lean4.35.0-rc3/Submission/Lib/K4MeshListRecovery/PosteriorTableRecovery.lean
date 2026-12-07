import Submission.Lib.K4MeshListRecovery.CoarseLists
import Submission.Lib.K4MeshListRecovery.PosteriorLists

/-!
Adapted from: here:o064

Aggregate neighbor agreement on an arbitrary analytical sublaw gives an
actual original-law table. Only the coarse base code and original observed
record enter the table; posterior denominators occur only in the hypothesis.
-/

namespace Submission.Lib.K4MeshListRecovery

open Finset MeasureTheory
open Submission.Lib.K4OriginalLists

/-- The combined posterior and original-law recovery step of candidate conversion. -/
theorem recover_posterior_neighbor_table
    {X ι o β : Type*} [MeasurableSpace X] [Fintype ι] [Fintype o] [Fintype β]
    (μ : Measure X) (code : X → ι) (hcode : ∀ j, MeasurableSet {x | code x = j})
    (p mask : o → X → β → ℝ) (ρ : X → ℝ) (w : (ι × o) → β → ℝ)
    (hp : ∀ b a, Integrable (fun x => p b x a) μ)
    (hmaskmeas : ∀ b a, Measurable (fun x => mask b x a))
    (hmaskint : ∀ b a, Integrable (fun x => mask b x a) μ)
    (hmasknonneg : ∀ b x a, 0 ≤ mask b x a)
    (hmask : ∀ b x a, mask b x a ≤ p b x a)
    (hρint : Integrable ρ μ) (hρ : ∀ x, 0 ≤ ρ x)
    (e mass : ℝ)
    (herror : (∑ b, ∫ x, ∑ a, |p b x a - ρ x * w (code x, b) a| ∂μ) ≤ e)
    (allowed : Finset β) (D : ℕ) (neighbors : β → Finset β)
    (hneighbors : ∀ a, neighbors a ⊆ allowed ∧ (neighbors a).card ≤ D)
    (hpair : mass ≤ ∑ b, ∫ x,
      (∑ a, mask b x a * ∑ a' ∈ neighbors a, mask b x a') /
        (∑ a, mask b x a) ∂μ) :
    ∃ table : (ι × o) → Finset β,
      (∀ c, table c ⊆ allowed ∧ (table c).card ≤ D) ∧
      mass - 2 * e ≤ ∑ b, ∫ x, ∑ a ∈ table (code x, b), p b x a ∂μ := by
  classical
  have hposterior (b : o) := recover_neighbor_density_mass μ (mask b)
    (hmaskmeas b) (hmaskint b) (hmasknonneg b) allowed D neighbors hneighbors
    (∫ x, (∑ a, mask b x a * ∑ a' ∈ neighbors a, mask b x a') /
      (∑ a, mask b x a) ∂μ) le_rfl
  choose L hLmeas hL hsuccess using hposterior
  apply recover_original_coarse_list μ code hcode p mask ρ w hp hmaskint hρint hρ
    hmask e mass herror allowed D L hLmeas hL
  exact hpair.trans (sum_le_sum (fun b _ => hsuccess b))

end Submission.Lib.K4MeshListRecovery
