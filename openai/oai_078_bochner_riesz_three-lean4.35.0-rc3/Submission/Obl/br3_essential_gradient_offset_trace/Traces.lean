import Submission.Obl.br3_essential_gradient_offset_trace.FixedTrace
import Submission.Obl.br3_essential_gradient_offset_trace.FullOffset

open Filter MeasureTheory Set Metric
open scoped Topology ENNReal NNReal

namespace Submission.Obl.br3_essential_gradient_offset_trace

open Submission.Lib.BR3CharacteristicTools

/-- Assemble all coordinate traces and discard the common exceptional set
of ambient offsets, including the null cone boundary. -/
theorem essential_trace_of_slice_estimates {n : ℕ}
    (c : Fin n → ℝ) (hc : StrictMono c)
    (E : Finset (Fin n × Fin n)) (hE : ∀ e ∈ E, e.1 < e.2)
    (d : Fin (n + 1) → ℝ) (hd : ∀ α, 0 ≤ d α)
    {K : ℝ≥0} (f : (Fin (n + 1) → ℝ) → ℝ) (hf : LipschitzWith K f)
    (hinc : ∀ z α t, z ∈ depthDomain c E → 0 ≤ t →
      z + t • Pi.single α 1 ∈ depthDomain c E →
      0 ≤ f (z + t • Pi.single α 1) - f z ∧
        f (z + t • Pi.single α 1) - f z ≤ d α * t)
    {G : Set (Fin (n + 1) → ℝ)} (hG : ∀ᵐ η ∂volume, η ∈ G)
    (hGi : ∀ η ∈ G, ∀ τ : ℝ × ℝ, planeMap c τ + η ∈ G)
    (hslice : ∀ α : Fin (n + 1), SliceEstimate c E f α G) :
    ∃ A : Fin (n + 1) → (ℝ × ℝ) → ℝ,
      (∀ α, Measurable (A α)) ∧ (∀ α q, 0 ≤ A α q ∧ A α q ≤ d α) ∧
        ∀ Q : Set (ℝ × ℝ), IsCompact Q → Q ⊆ planeStrip →
          ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
            ∀ᵐ η ∂volume.restrict (depthCone c E ∩ ball 0 δ),
              (∫ q in Q, ∑ α : Fin (n + 1),
                |fderiv ℝ f (planeMap c q + η) (Pi.single α 1) - A α q|) ≤ ε := by
  classical
  choose A hAm hAb hfixed using fun α =>
    exists_fixed_coordinate_trace c hc E hE d hd f hf hinc α hG hGi (hslice α)
  refine ⟨A, hAm, hAb, ?_⟩
  intro Q hQ hQW ε hε
  have hden : (0 : ℝ) < (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
  have hε' : 0 < ε / (n + 1 : ℕ) := div_pos hε hden
  choose r hr hest using fun α =>
    full_offset_trace_of_fixed_coordinate_trace c E f hf α hGi (A α) (hAm α)
      (hAb α) (hfixed α) Q hQ hQW (ε / (n + 1 : ℕ)) hε'
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty r
  have hδ : 0 < δ := (Finset.lt_inf'_iff _).mpr (fun α _ => hr α)
  refine ⟨δ, hδ, ?_⟩
  rw [ae_restrict_iff' ((isClosed_depthCone c E).measurableSet.inter measurableSet_ball)]
  filter_upwards [hG, depthCone_ae_interior c E] with η hηG hηC hη
  have hηnorm : ‖η‖ < δ := by simpa using hη.2
  have hbound (α : Fin (n + 1)) :
      (∫ q in Q, |fderiv ℝ f (planeMap c q + η) (Pi.single α 1) - A α q|) ≤
        ε / (n + 1 : ℕ) :=
    hest α η hηG (hηC hη.1)
      (hηnorm.trans_le (Finset.inf'_le r (Finset.mem_univ α)))
  haveI : IsFiniteMeasure (volume.restrict Q) := ⟨by simpa using hQ.measure_lt_top⟩
  have hint (α : Fin (n + 1)) :
      IntegrableOn (fun q => |fderiv ℝ f (planeMap c q + η) (Pi.single α 1) - A α q|) Q := by
    have hm : Measurable (fun q => fderiv ℝ f (planeMap c q + η) (Pi.single α 1)) :=
      (measurable_fderiv_apply_const ℝ f (Pi.single α 1)).comp
        ((planeMap c).continuous.measurable.add_const η)
    apply (integrable_const ((K : ℝ) + d α)).mono' (hm.sub (hAm α)).abs.aestronglyMeasurable
    exact Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs, abs_abs]
      apply (abs_sub _ _).trans
      apply add_le_add
      · simpa only [Real.norm_eq_abs, Pi.norm_single, norm_one, mul_one] using
          (ContinuousLinearMap.le_opNorm (fderiv ℝ f (planeMap c q + η))
            (Pi.single α 1)).trans
            (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hf) (norm_nonneg _))
      · rw [abs_of_nonneg (hAb α q).1]
        exact (hAb α q).2
  rw [integral_finsetSum _ (fun α _ => hint α)]
  calc
    _ ≤ ∑ _α : Fin (n + 1), ε / (n + 1 : ℕ) :=
      Finset.sum_le_sum fun α _ => hbound α
    _ = ε := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [div_eq_mul_inv, mul_left_comm, mul_inv_cancel₀ hden.ne', mul_one]

end Submission.Obl.br3_essential_gradient_offset_trace
