/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/Filling/Broad/VelocityKakeya.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/Filling/Broad/VelocityKakeya.lean.
   Concrete original-law construction; no completion end theorem is used. -/
-- Adapted from this LOT tree, o267, session x1028, commit 4316121bf6f0e665480e4dc793a0b157f9e74aeb,
-- file Submission/Obl/k4_original_potential_reference_completion/Broad/VelocityKakeya.lean. Existing attributions are retained below.
/- Adapted from this LOT tree, obligation o204, session x0706, branch x0706, commit
   7d685445d6f7737c24b290b9e94f6556b575e750, file Submission/Obl/k4_uniform_sampled_isotropic_branches/VelocityKakeya.lean
   (namespace renamed to Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Filling.Broad; Native.* read as x0945's adapted Narrowing.*).
   The attributions that file carries are kept below. -/
import Submission.Lib.K4ContinuousKakeya.Incidence

/-!
# Determinant moments under the continuous Kakeya cell estimate

This moment version of the incidence estimate uses the accepted continuous
cell theorem and finite-product domination. It directly controls the fourth
moments needed by velocity-row extraction, without a determinant threshold
or a discretization of the original line law.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Filling.Broad.VelocityGraph

open MeasureTheory Set
open scoped ENNReal NNReal
open Submission.Lib.K4ContinuousKakeya

noncomputable section

/-- If every original cell law is dominated by `c` times one line prior and
almost every attached tube covers the cell, its entire determinant moment
can be inserted into the continuous multilinear Kakeya cell estimate. -/
theorem determinant_moment_cell_bound {n : ℕ} (hn : 2 ≤ n) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : FiniteMK n C)
    {α I : Type*} [MeasurableSpace α]
    (θ : Measure α) [IsFiniteMeasure θ]
    (ν : I → Measure α) (hν : ∀ j, IsFiniteMeasure (ν j))
    (a e : α → EuclideanSpace ℝ (Fin n)) (ha : Measurable a) (he : Measurable e)
    (he1 : ∀ l, ‖e l‖ = 1) {B : ℝ} (hB : ∀ l, ‖a l‖ ≤ B)
    {r : ℝ} (hr : 0 < r) (R : ℝ) (s : Finset I)
    (E : I → Set (EuclideanSpace ℝ (Fin n)))
    (hEm : ∀ j ∈ s, MeasurableSet (E j))
    (hEd : (s : Set I).PairwiseDisjoint E)
    (hER : ∀ j ∈ s, E j ⊆ Metric.closedBall 0 R)
    (c : ℝ≥0) (hdom : ∀ j ∈ s, ν j ≤ c • θ)
    (htube : ∀ j ∈ s, ∀ x ∈ E j, ∀ᵐ l ∂ν j, x ∈ tube r (a l) (e l)) :
    ∑ j ∈ s, volume (E j) *
      ((∫⁻ l : Fin n → α, ENNReal.ofReal
          |Matrix.det (Matrix.of fun i k : Fin n => e (l i) k)|
          ∂Measure.pi (fun _ : Fin n => ν j)) / (c : ENNReal) ^ n) ^
        ((1 : ℝ) / ((n : ℝ) - 1)) ≤
      ENNReal.ofReal (2 ^ n * C * r ^ n) *
        ∏ _i : Fin n, θ univ ^ ((1 : ℝ) / ((n : ℝ) - 1)) := by
  have (j : I) : IsFiniteMeasure (ν j) := hν j
  apply sum_volume_mul_rpow_le hn hC0 hC (fun _ : Fin n => θ)
    (fun _ => a) (fun _ => e) (fun _ => ha) (fun _ => he)
    (fun _ => he1) (fun _ => hB) hr R s E _ hEm hEd hER
  intro j hj x hx
  have hpi : Measure.pi (fun _ : Fin n => ν j) ≤
      ((c : ENNReal) ^ n) • Measure.pi (fun _ : Fin n => θ) := by
    calc
      _ ≤ Measure.pi (fun _ : Fin n => c • θ) := pi_mono (fun _ => hdom j hj)
      _ = _ := by rw [pi_smul, Fintype.card_fin]
  have hAE : ∀ᵐ l : Fin n → α ∂Measure.pi (fun _ : Fin n => ν j),
      ∀ i, x ∈ tube r (a (l i)) (e (l i)) :=
    Filter.eventually_all.mpr (fun i => (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => ν j) (i := i)).eventually
      (htube j hj x hx))
  have hchain : (∫⁻ l : Fin n → α, ENNReal.ofReal
        |Matrix.det (Matrix.of fun i k : Fin n => e (l i) k)|
        ∂Measure.pi (fun _ : Fin n => ν j)) ≤
      contTubeSum (fun _ : Fin n => θ) (fun _ => a) (fun _ => e) r x * (c : ENNReal) ^ n := by
    calc
      _ = ∫⁻ l : Fin n → α, ENNReal.ofReal
          |Matrix.det (Matrix.of fun i k : Fin n => e (l i) k)| *
          ∏ i, (tube r (a (l i)) (e (l i))).indicator (fun _ => (1 : ENNReal)) x
          ∂Measure.pi (fun _ : Fin n => ν j) := by
        apply lintegral_congr_ae
        filter_upwards [hAE] with l hl
        have hp : ∏ i : Fin n,
            (tube r (a (l i)) (e (l i))).indicator (fun _ => (1 : ENNReal)) x = 1 :=
          Finset.prod_eq_one (fun i _ => indicator_of_mem (hl i) _)
        rw [hp, mul_one]
      _ ≤ ∫⁻ l : Fin n → α, ENNReal.ofReal
          |Matrix.det (Matrix.of fun i k : Fin n => e (l i) k)| *
          ∏ i, (tube r (a (l i)) (e (l i))).indicator (fun _ => (1 : ENNReal)) x
          ∂((c : ENNReal) ^ n • Measure.pi (fun _ : Fin n => θ)) :=
        lintegral_mono' hpi le_rfl
      _ = _ := by
        rw [lintegral_smul_measure, contTubeSum, smul_eq_mul, mul_comm]
  exact ENNReal.div_le_of_le_mul hchain

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Filling.Broad.VelocityGraph
