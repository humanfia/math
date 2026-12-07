import Submission.Lib.K4HighRetention

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory
open Submission.Lib.K4StateFractionKeep
open Submission.Lib.K4HighRetention
open scoped RealInnerProductSpace

noncomputable section

/-- A small actual deletion is repaired simultaneously in every original
cell. Retaining half a cell only doubles its original strip CAP. -/
theorem restore_cell_strip_caps {Ω I : Type*} [MeasurableSpace Ω]
    [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I]
    (μ : Measure Ω) [IsFiniteMeasure μ] (state : Ω → I) (hstate : Measurable state)
    (vel : Ω → EuclideanSpace ℝ (Fin 2)) {width : ℝ} {θ : ENNReal}
    (hb : ∀ i (n : EuclideanSpace ℝ (Fin 2)) (c : ℝ), ‖n‖ = 1 →
      μ ((state ⁻¹' {i}) ∩ {x | |inner ℝ n (vel x)-c| ≤ width}) ≤ θ*μ (state ⁻¹' {i}))
    (R : Set Ω) (hR : MeasurableSet R) :
    ∃ Q : Set Ω, MeasurableSet Q ∧ Q ⊆ R ∧ μ Qᶜ ≤ 2*μ Rᶜ ∧
      ∀ i (n : EuclideanSpace ℝ (Fin 2)) (c : ℝ), ‖n‖ = 1 →
        μ ((Q ∩ state ⁻¹' {i}) ∩ {x | |inner ℝ n (vel x)-c| ≤ width}) ≤
          (2*θ)*μ (Q ∩ state ⁻¹' {i}) := by
  classical
  let Q := fractionKeep μ state R (ENNReal.ofReal (1/2 : ℝ))
  have hQ : MeasurableSet Q := measurableSet_fractionKeep hstate hR _
  have hcharge : μ Qᶜ ≤ 2*μ Rᶜ := by
    have hh := StateRetention.measure_compl_fractionKeep_le μ state hstate R hR
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) < 1)
    norm_num only [show (1 : ℝ)/(1-1/2) = 2 by norm_num, ENNReal.ofReal_ofNat] at hh
    exact hh
  refine ⟨Q,hQ,inter_subset_left,hcharge,?_⟩
  intro i n c hn
  have hh := fractionKeep_state_ratio μ state R
    (by positivity : ENNReal.ofReal (1/2 : ℝ) ≠ 0)
    (by finiteness : ENNReal.ofReal (1/2 : ℝ) ≠ ⊤)
    {x | |inner ℝ n (vel x)-c| ≤ width} θ (fun i => hb i n c hn) i
  have heq : θ/ENNReal.ofReal (1/2 : ℝ) = 2*θ := by
    rw [div_eq_mul_inv, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
      ENNReal.ofReal_one,ENNReal.ofReal_ofNat,one_div,inv_inv,mul_comm]
  simpa only [Q,heq] using hh

end
end Submission.Obl.k4_profile_adapted_degree_reduction
