import Submission.Obl.k4_physical_parent_potential_candidates.LaneB.StateSampling
import Submission.Lib.K4ScalarCoreAssembly.PositiveCodeCore

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open MeasureTheory Set
open Submission.Obl.k4_physical_parent_potential_candidates.Analytic.GeneralPositionSampling

noncomputable section

/-- The parametric version of original broad-cell sampling, using the accepted
product-law general-position estimate. The source can be arbitrary measurable. -/
theorem exists_many_of_broad_cell {X : Type*} [MeasurableSpace X]
    (n : ℕ) (μ₀ : Measure X) (S : Set X) (hS : MeasurableSet S)
    (hpos : μ₀ S ≠ 0) (hfin : μ₀ S ≠ ⊤)
    (vel : X → EuclideanSpace ℝ (Fin 2)) (hvel : Measurable vel)
    {δ : ℝ} (hδ : 0 < δ) {κ : ENNReal}
    (hκ : 2*((n+1 : ℕ) : ENNReal)^3*κ < 1)
    (hb : ∀ (m : EuclideanSpace ℝ (Fin 2)) (c : ℝ), ‖m‖ = 1 →
      μ₀ (S ∩ vel ⁻¹' {x | |inner ℝ m x-c| ≤ δ}) ≤ κ*μ₀ S) :
    ∃ event : Fin (n+1) → X, (∀ i, event i ∈ S) ∧
      ∀ i j k : Fin (n+1), i ≠ j → i ≠ k → j ≠ k →
        δ^2 ≤ |tripleDet (vel (event i)) (vel (event j)) (vel (event k))| := by
  classical
  let ρ := (μ₀ S)⁻¹ • μ₀.restrict S
  have hρS : ρ S = 1 := by
    simp only [ρ, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hS, inter_self]
    exact ENNReal.inv_mul_cancel hpos hfin
  have hρuniv : ρ univ = 1 := by
    simp only [ρ, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hpos hfin
  haveI : IsProbabilityMeasure ρ := ⟨hρuniv⟩
  let μ := ρ.map vel
  haveI : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hvel.aemeasurable).mpr inferInstance
  have hbreadth : StripBreadth μ δ κ := by
    intro m c hm
    have hmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | |inner ℝ m x-c| ≤ δ} :=
      measurableSet_le (by fun_prop) measurable_const
    rw [show μ = ρ.map vel from rfl, Measure.map_apply hvel hmeas]
    simp only [ρ, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (hvel hmeas)]
    calc
      _ = (μ₀ S)⁻¹*μ₀ (S ∩ vel ⁻¹' {x | |inner ℝ m x-c| ≤ δ}) := by rw [inter_comm]
      _ ≤ (μ₀ S)⁻¹*(κ*μ₀ S) := mul_le_mul' le_rfl (hb m c hm)
      _ = κ := by rw [mul_comm κ, ← mul_assoc, ENNReal.inv_mul_cancel hpos hfin, one_mul]
  let Bad : Set (Fin (n+1) → EuclideanSpace ℝ (Fin 2)) :=
    {v | ∃ i j k : Fin (n+1), i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      |tripleDet (v i) (v j) (v k)| < δ^2}
  have hdet (i j k : Fin (n+1)) :
      Continuous fun v : Fin (n+1) → EuclideanSpace ℝ (Fin 2) => tripleDet (v i) (v j) (v k) := by
    simp only [tripleDet_eq]
    fun_prop
  have hBad : MeasurableSet Bad := by
    simp only [Bad, setOf_exists]
    refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
      MeasurableSet.iUnion fun k => ?_
    by_cases hne : i ≠ j ∧ i ≠ k ∧ j ≠ k
    · obtain ⟨hij, hik, hjk⟩ := hne
      have hm : MeasurableSet {v : Fin (n+1) → EuclideanSpace ℝ (Fin 2) |
          |tripleDet (v i) (v j) (v k)| < δ^2} :=
        measurableSet_lt (hdet i j k).abs.measurable measurable_const
      convert hm using 1
      ext v
      simp only [mem_ofPred_eq]
      tauto
    · have he : {v : Fin (n+1) → EuclideanSpace ℝ (Fin 2) |
          i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ |tripleDet (v i) (v j) (v k)| < δ^2} = ∅ := by
        ext v
        simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
        tauto
      rw [he]
      exact MeasurableSet.empty
  let π : Measure (Fin (n+1) → X) := Measure.pi fun _ => ρ
  let V : (Fin (n+1) → X) → (Fin (n+1) → EuclideanSpace ℝ (Fin 2)) := fun x i => vel (x i)
  have hV : Measurable V := measurable_pi_iff.mpr fun i => hvel.comp (measurable_pi_apply i)
  have hmap : π.map V = Measure.pi fun _ : Fin (n+1) => μ :=
    Measure.pi_map_pi (fun _ => hvel.aemeasurable)
  have hlt : π (V ⁻¹' Bad) < 1 := by
    rw [← Measure.map_apply hV hBad, hmap]
    exact (general_position_of_breadth μ hδ hbreadth n).trans_lt
      (by simpa only [Nat.cast_add, Nat.cast_one] using hκ)
  have hπS : π (Set.pi univ fun _ : Fin (n+1) => S) = 1 := by
    rw [show π = Measure.pi (fun _ : Fin (n+1) => ρ) from rfl, Measure.pi_pi]
    simp only [hρS, Finset.prod_const_one]
  haveI : IsProbabilityMeasure π := by dsimp only [π]; infer_instance
  have hcompl : π (Set.pi univ fun _ : Fin (n+1) => S)ᶜ = 0 := by
    rw [prob_compl_eq_zero_iff (MeasurableSet.univ_pi fun _ => hS)]
    exact hπS
  have hne : (V ⁻¹' Bad ∪ (Set.pi univ fun _ : Fin (n+1) => S)ᶜ) ≠ univ := by
    intro heq
    have hh := (measure_union_le (μ := π) (V ⁻¹' Bad) (Set.pi univ fun _ : Fin (n+1) => S)ᶜ).trans_lt
      (by simpa only [hcompl, add_zero] using hlt)
    rw [heq, measure_univ] at hh
    exact lt_irrefl _ hh
  obtain ⟨event, hevent⟩ : ∃ x, x ∉ V ⁻¹' Bad ∪ (Set.pi univ fun _ : Fin (n+1) => S)ᶜ := by
    by_contra hall
    push_neg at hall
    exact hne (eq_univ_of_forall hall)
  simp only [mem_union, mem_preimage, mem_compl_iff, not_or, not_not] at hevent
  refine ⟨event, fun i => hevent.2 i (mem_univ _), ?_⟩
  intro i j k hij hik hjk
  by_contra hbad
  exact hevent.1 ⟨i, j, k, hij, hik, hjk, lt_of_not_ge hbad⟩

/-- After deleting only null original cells, each remaining point has an
arbitrary prescribed finite number of original witnesses of its own state. -/
theorem exists_many_state_core {X I : Type*} [MeasurableSpace X]
    [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I]
    (n : ℕ) (μ : Measure X) (G : Set X) (hG : MeasurableSet G) (hfin : μ G ≠ ⊤)
    (code : X → I) (hcode : Measurable code)
    (vel : X → EuclideanSpace ℝ (Fin 2)) (hvel : Measurable vel)
    {δ : ℝ} (hδ : 0 < δ) {κ : ENNReal}
    (hκ : 2*((n+1 : ℕ) : ENNReal)^3*κ < 1)
    (hb : ∀ i : I, ∀ (m : EuclideanSpace ℝ (Fin 2)) (c : ℝ), ‖m‖ = 1 →
      μ ((G ∩ code ⁻¹' {i}) ∩ vel ⁻¹' {x | |inner ℝ m x-c| ≤ δ}) ≤
        κ*μ (G ∩ code ⁻¹' {i})) :
    ∃ U : Set X, MeasurableSet U ∧ U ⊆ G ∧ μ.restrict U = μ.restrict G ∧
      ∀ x ∈ U, ∃ event : Fin (n+1) → X,
        (∀ i, event i ∈ G ∧ code (event i) = code x) ∧
        ∀ i j k : Fin (n+1), i ≠ j → i ≠ k → j ≠ k →
          δ^2 ≤ |tripleDet (vel (event i)) (vel (event j)) (vel (event k))| := by
  obtain ⟨U, hUm, hUG, hlaw, hpos⟩ :=
    Submission.Lib.K4ScalarCoreAssembly.exists_original_positive_code_core μ G hG code hcode
  refine ⟨U, hUm, hUG, hlaw, ?_⟩
  intro x hx
  have hS := hG.inter (hcode (measurableSet_singleton (code x)))
  obtain ⟨event, hevent, hdet⟩ := exists_many_of_broad_cell n μ (G ∩ code ⁻¹' {code x}) hS
    (hpos x hx) (ne_top_of_le_ne_top hfin (measure_mono inter_subset_left)) vel hvel hδ hκ (hb _)
  exact ⟨event, fun i => ⟨(hevent i).1, (hevent i).2⟩, hdet⟩

end
end Submission.Obl.k4_profile_adapted_degree_reduction
