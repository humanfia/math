import Submission.Obl.k4_critical_derivative_evaluation_lists.GroupCodes
import Submission.Obl.k4_critical_derivative_evaluation_lists.GroupReferenceBudget
import Submission.Obl.k4_critical_derivative_evaluation_lists.FiniteKeys

namespace Submission.Obl.k4_critical_derivative_evaluation_lists

open MeasureTheory Set Finset
open scoped ENNReal Classical

noncomputable section

def paletteBinMass (π : Measure ℝ) (δ : ℝ) (v : ℤ) : ℝ :=
  π.real ((fun w : ℝ => ⌊w / δ⌋) ⁻¹' {v})

theorem paletteBinMass_nonneg (π : Measure ℝ) (δ : ℝ) (v : ℤ) :
    0 ≤ paletteBinMass π δ v := measureReal_nonneg

theorem sum_paletteBinMass_le_one (π : Measure ℝ) [IsProbabilityMeasure π]
    (δ : ℝ) (F : Finset ℤ) : ∑ v ∈ F, paletteBinMass π δ v ≤ 1 := by
  have hm : Measurable (fun w : ℝ => (⌊w / δ⌋ : ℤ)) := by fun_prop
  have hs := sum_measureReal_preimage_singleton (μ := π) F
    (fun v _ => hm (measurableSet_singleton v))
  calc
    _ = π.real ((fun w : ℝ => (⌊w / δ⌋ : ℤ)) ⁻¹' (F : Set ℤ)) := hs
    _ ≤ π.real univ := measureReal_mono (Set.subset_univ _)
    _ = 1 := by simp

def originalGroupWeight (π : Measure ℝ) (D δ : ℝ) (g : ℤ × (Fin 2 → ℤ)) : ℝ :=
  paletteBinMass π δ g.1 * D ^ 2

theorem originalGroupWeight_nonneg (π : Measure ℝ) (D δ : ℝ) (g : ℤ × (Fin 2 → ℤ)) :
    0 ≤ originalGroupWeight π D δ g := mul_nonneg measureReal_nonneg (sq_nonneg _)

theorem original_group_reference_budget (π : Measure ℝ) [IsProbabilityMeasure π]
    (S : Finset (ℤ × (Fin 2 → ℤ))) (K D δ : ℝ)
    (hK : 1 ≤ K) (hD : 0 < D) (hD1 : D ≤ 1)
    (hwitness : ∀ q ∈ S, ∃ x : Fin 2 → ℝ,
      (∀ i, |x i| ≤ K) ∧ ∀ i, ⌊x i / D⌋ = q.2 i) :
    (∑ g ∈ S, originalGroupWeight π D δ g) ≤ 100 * K ^ 2 :=
  group_reference_weight_budget S (paletteBinMass π δ) K D
    (paletteBinMass_nonneg π δ) (sum_paletteBinMass_le_one π δ _) hK hD hD1 hwitness

theorem measurable_coarseGroup {α : Type*} [MeasurableSpace α]
    (D δ : ℝ) {b : α → Fin 6 → ℝ} (hb : Measurable b) :
    Measurable (fun l => coarseGroup D δ (b l)) := by
  unfold coarseGroup
  fun_prop

theorem coarse_groups_finite {Y : Type*}
    (b : Y → Fin 6 → ℝ) (G : Set Y) (D δ K : ℝ)
    (hD : 0 < D) (hδ : 0 < δ) (hK : 0 ≤ K)
    (hb : ∀ e ∈ G, |b e 0| ≤ K ∧ |b e 1| ≤ K ∧ |b e 3| ≤ K) :
    ((fun e => coarseGroup D δ (b e)) '' G).Finite := by
  let x : Y → Fin 3 → ℝ := fun e => ![b e 0, b e 1, b e 3]
  let p : Fin 3 → ℝ := ![D, D, δ]
  have hx : ∀ e ∈ G, ∀ j, |x e j| ≤ K := by
    intro e he j
    fin_cases j
    · exact (hb e he).1
    · exact (hb e he).2.1
    · exact (hb e he).2.2
  have hf := finite_grid_code_image x p G K hK
    (by intro j; fin_cases j <;> assumption) hx
  have hfin := hf.image (fun q : Fin 3 → ℤ => (q 2, ![q 0, q 1]))
  apply hfin.subset
  rintro q ⟨e, he, rfl⟩
  refine ⟨(fun j => ⌊x e j / p j⌋), ⟨e, he, rfl⟩, ?_⟩
  rfl

end
end Submission.Obl.k4_critical_derivative_evaluation_lists
