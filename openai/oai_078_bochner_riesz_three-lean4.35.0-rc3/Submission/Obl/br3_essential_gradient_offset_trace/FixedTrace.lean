import Submission.Obl.br3_essential_gradient_offset_trace.Completion
import Submission.Obl.br3_essential_gradient_offset_trace.Parameters
import Submission.Obl.br3_essential_gradient_offset_trace.Geometry
import Mathlib.Analysis.Calculus.FDeriv.Measurable

open Filter MeasureTheory Set Metric
open scoped Topology ENNReal NNReal

namespace Submission.Obl.br3_essential_gradient_offset_trace

open Submission.Lib.BR3CharacteristicTools

/-- The nonsmooth local slice estimate used to construct each trace. -/
def SliceEstimate {n : ℕ} (c : Fin n → ℝ) (E : Finset (Fin n × Fin n))
    (f : (Fin (n + 1) → ℝ) → ℝ) (α : Fin (n + 1))
    (G : Set (Fin (n + 1) → ℝ)) : Prop :=
  ∀ Q : Set (ℝ × ℝ), IsCompact Q → Q ⊆ planeStrip →
    ∃ r : ℝ, 0 < r ∧ ∃ M : ℝ, 0 ≤ M ∧
      ∀ η ∈ G, ∀ θ ∈ G, η ∈ interior (depthCone c E) →
        θ ∈ interior (depthCone c E) → ‖η‖ < r → ‖θ‖ < r → η α = θ α →
        (∫ q in Q, |fderiv ℝ f (planeMap c q + η) (Pi.single α 1) -
          fderiv ℝ f (planeMap c q + θ) (Pi.single α 1)|) ≤ M * ‖η - θ‖

/-- Complete the local slice estimates at zero while fixing one ambient
coordinate. The measurable representative is shared by all compact patches. -/
theorem exists_fixed_coordinate_trace {n : ℕ}
    (c : Fin n → ℝ) (hc : StrictMono c)
    (E : Finset (Fin n × Fin n)) (hE : ∀ e ∈ E, e.1 < e.2)
    (d : Fin (n + 1) → ℝ) (hd : ∀ α, 0 ≤ d α)
    {K : ℝ≥0} (f : (Fin (n + 1) → ℝ) → ℝ) (hf : LipschitzWith K f)
    (hinc : ∀ z α t, z ∈ depthDomain c E → 0 ≤ t →
      z + t • Pi.single α 1 ∈ depthDomain c E →
      0 ≤ f (z + t • Pi.single α 1) - f z ∧
        f (z + t • Pi.single α 1) - f z ≤ d α * t)
    (α : Fin (n + 1))
    {G : Set (Fin (n + 1) → ℝ)}
    (hG : ∀ᵐ η ∂volume, η ∈ G)
    (hGi : ∀ η ∈ G, ∀ τ : ℝ × ℝ, planeMap c τ + η ∈ G)
    (hslice : SliceEstimate c E f α G) :
    ∃ A : (ℝ × ℝ) → ℝ, Measurable A ∧ (∀ q, 0 ≤ A q ∧ A q ≤ d α) ∧
      ∀ Q : Set (ℝ × ℝ), IsCompact Q → Q ⊆ planeStrip →
        ∃ r : ℝ, 0 < r ∧ ∃ M : ℝ, 0 ≤ M ∧
          ∀ η ∈ G, η ∈ interior (depthCone c E) → ‖η‖ < r → η α = 0 →
            (∫ q in Q, |fderiv ℝ f (planeMap c q + η) (Pi.single α 1) - A q|) ≤
              M * ‖η‖ := by
  classical
  obtain ⟨Q, hQc, hQW, hcover, hcompact_cover⟩ := exists_strip_compact_exhaustion
  choose r hr M hM hL using fun k => hslice (Q k) (hQc k) (hQW k)
  choose ρ hρ hcap using fun k =>
    exists_local_capacity_radius c E d hd f hinc (hQc k) (hQW k)
  let R : ℕ → ℝ := fun k => min (r k) (ρ k)
  have hR (k : ℕ) : 0 < R k := lt_min (hr k) (hρ k)
  let S : Set (coordinateHyperplane α) :=
    {η | (η : Fin (n + 1) → ℝ) ∈ interior (depthCone c E) ∧
      (η : Fin (n + 1) → ℝ) ∈ G}
  have hS : (0 : coordinateHyperplane α) ∈ closure S :=
    zero_mem_closure_good_hyperplane_offsets c hc E hE α hG hGi
  let F : coordinateHyperplane α → (ℝ × ℝ) → ℝ :=
    fun η q => fderiv ℝ f (planeMap c q + (η : Fin (n + 1) → ℝ)) (Pi.single α 1)
  have hFm (η : coordinateHyperplane α) : Measurable (F η) :=
    (measurable_fderiv_apply_const ℝ f (Pi.single α 1)).comp
      ((planeMap c).continuous.measurable.add measurable_const)
  have hFb (η : coordinateHyperplane α) (q : ℝ × ℝ) : |F η q| ≤ (K : ℝ) := by
    simpa only [F, Real.norm_eq_abs, Pi.norm_single, norm_one, mul_one] using
      (ContinuousLinearMap.le_opNorm (fderiv ℝ f (planeMap c q +
        (η : Fin (n + 1) → ℝ))) (Pi.single α 1)).trans
        (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hf) (norm_nonneg _))
  obtain ⟨A, hAm, hAb, hAlip⟩ :=
    measurable_trace_of_local_integral_lipschitz volume planeStrip
      isOpen_planeStrip.measurableSet Q (fun k => (hQc k).measurableSet)
      (fun k => (hQc k).measure_lt_top) hQW hcover S hS F hFm
      (K : ℝ) (d α) K.coe_nonneg (hd α) hFb R M hR hM
      (fun k η hη hsmall q hq =>
        hcap k _ hη.1 (hsmall.trans_le (min_le_right _ _)) q hq α)
      (fun k η θ hη hθ hηsmall hθsmall =>
        hL k _ hη.2 _ hθ.2 hη.1 hθ.1
          (hηsmall.trans_le (min_le_left _ _))
          (hθsmall.trans_le (min_le_left _ _)) (by simp))
  refine ⟨A, hAm, hAb, ?_⟩
  intro T hTc hTW
  obtain ⟨k, hTQ⟩ := hcompact_cover T hTc hTW
  refine ⟨R k, hR k, M k, hM k, ?_⟩
  intro η hηG hηC hηsmall hηα
  let η' : coordinateHyperplane α := ⟨η, hηα⟩
  have hη'S : η' ∈ S := ⟨hηC, hηG⟩
  haveI : IsFiniteMeasure (volume.restrict (Q k)) := ⟨by simpa using (hQc k).measure_lt_top⟩
  have hint : IntegrableOn (fun q => |F η' q - A q|) (Q k) := by
    apply (integrable_const ((K : ℝ) + d α)).mono' ((hFm η').sub hAm).abs.aestronglyMeasurable
    exact Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs, abs_abs]
      exact (abs_sub _ _).trans (add_le_add (hFb η' q)
        (by rw [abs_of_nonneg (hAb q).1]; exact (hAb q).2))
  exact (setIntegral_mono_set hint (Eventually.of_forall fun q => abs_nonneg _)
    hTQ.eventuallySubset).trans (hAlip k η' hη'S hηsmall)

end Submission.Obl.br3_essential_gradient_offset_trace
