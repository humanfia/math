/-
Adapted from: here:root
Original proofs by session x0001.
-/
import Submission.Lib.K4PolynomialNorming.NormalizedLabelRefresh
import Submission.Lib.K4PolynomialNorming.KernelDomination

open Set MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace Submission.Lib.K4PolynomialNorming

/-- Under the original joint law, the time marginal of the label posterior
is a disintegration of that joint law over its first marginal. -/
theorem posterior_fst_map_snd_compProd {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace (X × Y)] [Nonempty (X × Y)]
    (P : Measure (X × Y)) [IsFiniteMeasure P] :
    P.fst ⊗ₘ ((Kernel.deterministic Prod.fst measurable_fst)†P).map Prod.snd = P := by
  have hf : P.fst = (Kernel.deterministic Prod.fst measurable_fst : Kernel (X × Y) X) ∘ₘ P := by
    rw [Measure.deterministic_comp_eq_map]
    rfl
  rw [Measure.compProd_map measurable_snd, hf, compProd_posterior_eq_map_swap,
    Measure.compProd_deterministic measurable_fst,
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  change P.map id = P
  exact Measure.map_id

/-- The canonical posterior of a label refresh has precisely the normalized
retained-time law, almost everywhere for the original incidence law. -/
theorem conditionalRefresh_fst_map_snd {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y]
    [StandardBorelSpace (X × Y)] [Nonempty (X × Y)]
    (μ : Measure X) [IsFiniteMeasure μ] (κ : Kernel X Y) [IsFiniteKernel κ] :
    ∀ᵐ z ∂μ ⊗ₘ κ,
      (conditionalRefresh (μ ⊗ₘ κ) Prod.fst measurable_fst z).map Prod.snd =
        normalizedFiniteKernel κ z.1 := by
  letI := normalizedFiniteKernel_isFinite κ
  have hn : (μ ⊗ₘ κ).fst ⊗ₘ normalizedFiniteKernel κ = μ ⊗ₘ κ := by
    rw [compProd_fst_eq_withDensity_total, normalizedFiniteKernel_reweight_all]
  have ha :
      ((Kernel.deterministic Prod.fst measurable_fst)†(μ ⊗ₘ κ)).map Prod.snd =ᵐ[(μ ⊗ₘ κ).fst]
        normalizedFiniteKernel κ :=
    Kernel.ae_eq_of_compProd_eq ((posterior_fst_map_snd_compProd (μ ⊗ₘ κ)).trans hn.symm)
  have hb : ∀ᵐ z ∂μ ⊗ₘ κ,
      (((Kernel.deterministic Prod.fst measurable_fst)†(μ ⊗ₘ κ)).map Prod.snd) z.1 =
        normalizedFiniteKernel κ z.1 :=
    ae_of_ae_map measurable_fst.aemeasurable ha
  filter_upwards [hb] with z hz
  simpa only [conditionalRefresh, Kernel.comp_deterministic_eq_comap,
    Kernel.comap_apply, Kernel.map_apply _ measurable_snd] using hz

/-- A positive retained-duration floor bounds the actual posterior law of
a signed time step. The floor is required only almost everywhere under the
original incidence law; labels with zero retained duration need no cut. -/
theorem conditionalRefresh_fst_relative_time_le {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace (X × ℝ)] [Nonempty (X × ℝ)]
    (μ : Measure X) [IsFiniteMeasure μ] (κ : Kernel X ℝ) [IsFiniteKernel κ]
    (c B : ENNReal) (hc : c ≠ 0)
    (hfloor : ∀ᵐ z ∂μ ⊗ₘ κ, c ≤ κ z.1 univ)
    (hcap : ∀ x, κ x ≤ B • volume) :
    ∀ᵐ z ∂μ ⊗ₘ κ,
      (conditionalRefresh (μ ⊗ₘ κ) Prod.fst measurable_fst z).map
        (fun w => w.2 - z.2) ≤ (c⁻¹ * B) • volume := by
  filter_upwards [conditionalRefresh_fst_map_snd μ κ, hfloor] with z hz hf
  have hx : κ z.1 univ ≠ 0 := by
    intro h
    rw [h] at hf
    exact hc (bot_unique hf)
  have heq : (conditionalRefresh (μ ⊗ₘ κ) Prod.fst measurable_fst z).map
        (fun w => w.2 - z.2) =
      ((conditionalRefresh (μ ⊗ₘ κ) Prod.fst measurable_fst z).map Prod.snd).map
        (fun t => t - z.2) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [heq, hz]
  apply Measure.le_iff.mpr
  intro E hE
  rw [Measure.map_apply (by fun_prop) hE, Measure.smul_apply, smul_eq_mul]
  have hb := normalizedFiniteKernel_le_at κ volume c B z.1 hx hf (hcap z.1)
    ((fun t => t - z.2) ⁻¹' E)
  rw [Measure.smul_apply, smul_eq_mul] at hb
  have hv : volume ((fun t : ℝ => t - z.2) ⁻¹' E) = volume E := by
    simpa only [sub_eq_add_neg] using
      (measurePreserving_add_right volume (-z.2)).measure_preimage hE.nullMeasurableSet
  simpa only [hv] using hb

end Submission.Lib.K4PolynomialNorming

