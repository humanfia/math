/- Adapted from: here:o250
Session x0877; original source Submission/Obl/k4_horizontal_wide_interval_return/MeasuredDirections.lean. -/
import Submission.Lib.K4CommonFieldCore.PaletteDirections
import Submission.Lib.K4ScalarCoreTools.Finalization.FiniteBinChoice

namespace Submission.Lib.K4CommonFieldCore

open MeasureTheory Set Finset
open Submission.Lib.K4ScalarActualSwitching
open Submission.Lib.K4ScalarCoreTools.Finalization
open scoped ENNReal Classical

/-- Finite state tests integrate against their exact original fiber
weights, including fibers of mass zero. -/
theorem gridMean_state_test {Ω Q : Type*} [MeasurableSpace Ω] [Fintype Q]
    (μ : Measure Ω) [IsFiniteMeasure μ] (state : Ω → Q)
    (hstate : ∀ q, MeasurableSet {p | state p=q}) (P : Q → Prop) :
    gridMean (fun q => (μ {p | state p=q}).toReal) (fun q => if P q then 1 else 0) =
      (μ {p | P (state p)}).toReal := by
  rw [measure_eq_sum_observation_fibers μ state hstate, ENNReal.toReal_sum
    (fun q _ => measure_ne_top μ _)]
  unfold gridMean
  apply Finset.sum_congr rfl
  intro q _
  by_cases hq : P q
  · have heq : {p | P (state p)} ∩ {p | state p=q} = {p | state p=q} := by
      ext p
      simp only [mem_inter_iff, mem_ofPred_eq]
      constructor
      · exact And.right
      · intro hp
        exact ⟨hp ▸ hq,hp⟩
    simp only [ite_eq_left hq, mul_one, heq]
  · have heq : {p | P (state p)} ∩ {p | state p=q} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro p ⟨hp, hstatep⟩
      exact hq (hstatep ▸ hp)
    simp only [ite_eq_right hq, mul_zero, heq, measure_empty, ENNReal.toReal_zero]

/-- Joint palette ceilings on finite measurable observations yield two
separated directions compatible with a dense set of ORIGINAL states. -/
theorem measured_two_direction_witnesses {Ω Q V : Type*}
    [MeasurableSpace Ω] [Fintype Q] [Fintype V]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (state : Ω → Q) (vel : Ω → V)
    (hstate : ∀ q, MeasurableSet {p | state p=q})
    (hvel : ∀ v, MeasurableSet {p | vel p=v})
    (π : V → ℝ) (R : Q → V → Prop) (sep : V → V → Prop) {K B : ℝ}
    (hK : 0 < K) (hπ : ∀ v, 0 ≤ π v) (hπ1 : ∑ v, π v ≤ 1)
    (hcap : ∀ q v, μ {p | state p=q ∧ vel p=v} ≤
      ENNReal.ofReal K*μ {p | state p=q}*ENNReal.ofReal (π v))
    (hcompatible : ∀ q v, μ {p | state p=q ∧ vel p=v} ≠ 0 → R q v)
    (hB0 : 0 ≤ B) (hB : B < K⁻¹ ^ 2)
    (hnear : ∀ v, gridMean π (fun u => if sep v u then 0 else 1) ≤ B) :
    ∃ v₁ v₂, sep v₁ v₂ ∧ ENNReal.ofReal (K⁻¹ ^ 2-B) ≤
      μ {p | R (state p) v₁ ∧ R (state p) v₂} := by
  let p : Q → ℝ := fun q => (μ {ω | state ω=q}).toReal
  let w : Q → V → ℝ := fun q v => (μ {ω | state ω=q ∧ vel ω=v}).toReal
  have hp1 : ∑ q, p q = 1 := by
    have h := measure_eq_sum_observation_fibers μ state hstate univ
    simp only [univ_inter, measure_univ] at h
    have h' := congrArg ENNReal.toReal h.symm
    simpa only [p, ENNReal.toReal_sum (fun q _ => measure_ne_top μ _),
      ENNReal.toReal_one] using h'
  have hmarginal (q : Q) : ∑ v, w q v = p q := by
    have h := measure_eq_sum_observation_fibers μ vel hvel {ω | state ω=q}
    have heq (v : V) : {ω | state ω=q} ∩ {ω | vel ω=v} = {ω | state ω=q ∧ vel ω=v} := by
      ext ω
      rfl
    simp_rw [heq] at h
    have h' := congrArg ENNReal.toReal h.symm
    simpa only [w, p, ENNReal.toReal_sum (fun v _ => measure_ne_top μ _)] using h'
  have hcap' (q : Q) (v : V) : w q v ≤ K*p q*π v := by
    have h := ENNReal.toReal_mono (by finiteness) (hcap q v)
    simpa only [w, p, ENNReal.toReal_mul, ENNReal.toReal_ofReal hK.le,
      ENNReal.toReal_ofReal (hπ v)] using h
  obtain ⟨v₁,v₂,hsep,hmass⟩ := two_direction_witnesses_of_palette_caps p π w R sep
    hK (fun q => ENNReal.toReal_nonneg) hp1 hπ hπ1 (fun q v => ENNReal.toReal_nonneg)
    hmarginal hcap' (fun q v hw => hcompatible q v (by
      intro hz
      have : w q v=0 := by simp only [w,hz,ENNReal.toReal_zero]
      linarith)) hB0 hB hnear
  refine ⟨v₁,v₂,hsep,?_⟩
  apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mpr
  rw [← gridMean_state_test μ state hstate (fun q => R q v₁ ∧ R q v₂)]
  convert hmass using 1
  unfold gridMean
  apply Finset.sum_congr rfl
  intro q _
  dsimp only [p]
  by_cases h : R q v₁ ∧ R q v₂ <;> simp [h]

end Submission.Lib.K4CommonFieldCore
