import Submission.Obl.k4_physical_parent_potential_candidates.LaneB.ClockCore
import Submission.Obl.k4_physical_parent_potential_candidates.PhysicalBranch

namespace Submission.Obl.k4_physical_parent_potential_candidates

open Set MeasureTheory PhysicalPotentialData
open scoped ENNReal

noncomputable section

namespace PhysicalSource

variable {q T j : ℕ} {ν : Measure Ln} [IsFiniteMeasure ν] {B a ζ d : ℝ} {c u : P2} {P0 : Po}
  {A : Set Ln} {F H : Set Ev}
  (source : PhysicalSource q ν B a ζ d T j c u P0 A F H)

def clockCodes (α : ℝ) : Set ((Fin 3 → ℤ) × ℤ) :=
  {k | k.1 0 ∈ Analytic.ClockCore.goodCodes source.ε α}

def clockCore (G : Set Ev) (α : ℝ) : Set Ev := G ∩ source.fineState ⁻¹' source.clockCodes α

theorem measurable_clockCore (G : Set Ev) (hG : MeasurableSet G) (α : ℝ) :
    MeasurableSet (source.clockCore G α) :=
  hG.inter (source.measurable_fineState (Set.to_countable _).measurableSet)

/-- The actual old physical group has a clock-interior core of at least
half its original mass. Its cut is a union of complete original states. -/
theorem physical_clock_core
    (hSA : source.S ⊆ A ×ˢ Icc ((j:ℝ)*((2:ℝ)^T)⁻¹)
      ((j:ℝ)*((2:ℝ)^T)⁻¹+((2:ℝ)^T)⁻¹))
    (G : Set Ev) (hG : MeasurableSet G) (hGS : G ⊆ source.S)
    (hfin : (ν.prod volume) G ≠ ⊤) {D : ℝ} (hD : 0 < D)
    (hdom : ∀ U : Set P3, MeasurableSet U →
      ((ν.prod volume).restrict G) {e | packetBase T j c u e ∈ U} ≤
        ENNReal.ofReal D*((ν.prod volume).restrict G) univ*volume U)
    (hε : source.ε ≤ (32*D*source.K^2)⁻¹) :
    let α := (32*D*source.K^2)⁻¹
    MeasurableSet (source.clockCore G α) ∧ source.clockCore G α ⊆ G ∧
    (ν.prod volume) G ≤ 2*(ν.prod volume) (source.clockCore G α) ∧
    ∀ e ∈ source.clockCore G α, ∀ t : ℝ, |t-e.2| ≤ α*((2:ℝ)^T)⁻¹ →
      t ∈ Icc ((j:ℝ)*((2:ℝ)^T)⁻¹) (((j:ℝ)+1)*((2:ℝ)^T)⁻¹) := by
  intro α
  have hK : 0 < source.K := by linarith [source.K_two]
  have hα : 0 < α := by dsimp [α]; positivity
  have hh : 0 < ((2:ℝ)^T)⁻¹ := by positivity
  let code : Ev → ℤ := fun e => (source.fineState e).1 0
  have hc : Measurable code := (measurable_pi_apply 0).comp
    (measurable_fst.comp source.measurable_fineState)
  have hsupport (e:Ev) (he:e∈G) : 0 ≤ packetBase T j c u e 0 ∧
      packetBase T j c u e 0 ≤ 1 ∧ ‖packetBase T j c u e‖ ≤ source.K := by
    have ht := (hSA (hGS he)).2
    refine ⟨?_,?_,(source.point_bounds e (hGS he)).1⟩
    · change 0 ≤ (e.2-(j:ℝ)*((2:ℝ)^T)⁻¹)/((2:ℝ)^T)⁻¹
      exact div_nonneg (by linarith [ht.1]) hh.le
    · change (e.2-(j:ℝ)*((2:ℝ)^T)⁻¹)/((2:ℝ)^T)⁻¹ ≤ 1
      exact (div_le_one hh).mpr (by linarith [ht.2])
  have hd (U:Set P3) (hU:MeasurableSet U) :
      (ν.prod volume) (G ∩ packetBase T j c u ⁻¹' U) ≤
        ENNReal.ofReal D*(ν.prod volume) G*volume U := by
    have hx := hdom U hU
    change ((ν.prod volume).restrict G) (packetBase T j c u ⁻¹' U) ≤
      ENNReal.ofReal D*((ν.prod volume).restrict G) univ*volume U at hx
    rw [Measure.restrict_apply ((measurable_packetBase T j c u) hU),
      Measure.restrict_apply_univ] at hx
    simpa only [inter_comm] using hx
  obtain ⟨hm,hmass,hclock⟩ := Analytic.ClockCore.clock_core (ν.prod volume) G hG hfin
    (packetBase T j c u) (measurable_packetBase T j c u) code hc hD.le hK.le
    source.ε_pos hα.le (fun _ _ => rfl) hsupport hd
    (Analytic.ClockCore.smallness_of_margin hD hK hε)
  refine ⟨hm,inter_subset_left,hmass,?_⟩
  intro e he t ht
  obtain ⟨hlo,hhi⟩ := hclock e he
  have hi := Analytic.ClockCore.time_window hh hlo hhi t ht
  convert hi using 1 <;> congr 1 <;> ring

/-- Clock pruning preserves the physical packet's strip tests at exactly
their original conditional ratio, on every union of original states. -/
theorem clock_core_breadth (G:Set Ev) (hG:MeasurableSet G) (α δ : ℝ) (κ : ℝ≥0∞)
    (hb : ∀ L : Set ((Fin 3 → ℤ) × ℤ), ∀ n : P2, ∀ t : ℝ, ‖n‖ = 1 →
      ((ν.prod volume).restrict G) {e | source.fineState e ∈ L ∧ |inner ℝ n (v e.1)-t| ≤ δ} ≤
        κ*((ν.prod volume).restrict G) {e | source.fineState e ∈ L}) :
    ∀ L : Set ((Fin 3 → ℤ) × ℤ), ∀ n : P2, ∀ t : ℝ, ‖n‖ = 1 →
      ((ν.prod volume).restrict (source.clockCore G α))
        {e | source.fineState e ∈ L ∧ |inner ℝ n (v e.1)-t| ≤ δ} ≤
      κ*((ν.prod volume).restrict (source.clockCore G α)) {e | source.fineState e ∈ L} := by
  intro L n t hn
  have hJ : MeasurableSet (source.fineState ⁻¹' source.clockCodes α) :=
    source.measurable_fineState (Set.to_countable _).measurableSet
  have hlaw : (ν.prod volume).restrict (source.clockCore G α) =
      ((ν.prod volume).restrict G).restrict (source.fineState ⁻¹' source.clockCodes α) := by
    rw [Measure.restrict_restrict hJ]
    congr 1
    exact inter_comm _ _
  rw [hlaw]
  have htst : MeasurableSet {e:Ev | |inner ℝ n (v e.1)-t| ≤ δ} := by
    apply measurableSet_le ?_ measurable_const
    unfold v
    fun_prop
  exact Analytic.ClockCore.code_restriction_bound ((ν.prod volume).restrict G)
    source.fineState source.measurable_fineState (source.clockCodes α) _ htst κ
    (fun L => hb L n t hn) L

end PhysicalSource

end

end Submission.Obl.k4_physical_parent_potential_candidates
