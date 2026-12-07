import Submission.Obl.k4_critical_derivative_evaluation_lists.GroupedInput
import Submission.Obl.k4_critical_derivative_evaluation_lists.GroupedSubbins
import Submission.Obl.k4_critical_derivative_evaluation_lists.StateBudget
import Submission.Obl.k4_plank_projected_multiplicity.DirectionPacking

namespace Submission.Obl.k4_critical_derivative_evaluation_lists

open MeasureTheory Set Finset
open scoped ENNReal Classical
open Submission.Obl.k4_scalar_coefficient_clustering

noncomputable section

/-- Full original group/coefficient tables become derivative lists on short
time subbins; all floors are summed against the earlier group weights. -/
theorem coefficient_tables_to_subbin_lists
    {α Γ : Type*} [MeasurableSpace α] [MeasurableSpace Γ]
    [MeasurableSingletonClass Γ] [Countable Γ] [DecidableEq Γ]
    {N K c d : ℝ} (hN : 1 ≤ N) (hK : 0 ≤ K) (hc : 0 < c)
    (p : GroupedScalarInput α Γ N K c d)
    (σ₀ : Measure (α × ℝ)) (hσ₀ : σ₀ ≤ p.current)
    (G : Finset Γ) (hG : G ⊆ p.groups) (hW : ∀ g ∈ G, 0 < p.weight g)
    (C : Γ → Finset (Fin 3 → ℤ)) (A L : ℝ) (hA : 0 ≤ A) (hL : 0 < L)
    (hC : ∀ g ∈ G, ((C g).card : ℝ) * (N ^ (-c)) ^ d ≤ A)
    (hmem : ∀ᵐ z ∂σ₀, p.group z.1 ∈ G ∧
      coefficientCode (N ^ (-c)) (p.coefficients z.1) ∈ C (p.group z.1)) :
    ∃ (σ : Measure (α × ℝ)) (lists : Γ → ℤ → ℤ → Finset ℤ),
      σ ≤ σ₀ ∧ σ₀ univ ≤ σ univ + ENNReal.ofReal (4 * A * K / L) ∧
      (∀ g u j, ((lists g u j).card : ℝ) ≤ K * L) ∧
      ∀ᵐ z ∂σ, ⌊p.coefficients z.1 1 / N ^ (-c)⌋ ∈
        lists (p.group z.1) ⌊z.2 / N ^ (-4 * c)⌋
          ⌊quadratic (p.coefficients z.1) z.2 / N ^ (-c)⌋ := by
  letI := p.current_finite
  letI : IsFiniteMeasure σ₀ := isFiniteMeasure_of_le p.current hσ₀
  have hNp : 0 < N := by linarith
  let a : ℝ := N ^ (-c)
  let h : ℝ := N ^ (-4 * c)
  let q : ℝ := a ^ d
  have ha : 0 < a := Real.rpow_pos_of_pos hNp _
  have hh : 0 < h := Real.rpow_pos_of_pos hNp _
  have hq : 0 < q := Real.rpow_pos_of_pos ha _
  have hh1 : h ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN (by linarith)
  obtain ⟨T, hT, hTcover⟩ := unit_time_subbins hh hh1
  let F := subbinStateTable G T C
  let θ : Γ → ℝ := fun g => h * p.weight g * q / L
  let M : Γ → ℝ := fun g => K * h * p.weight g * q
  have hgood : ∀ᵐ z ∂p.current, z ∈ p.good := by rw [ae_iff]; exact p.good_full
  have hgood₀ : ∀ᵐ z ∂σ₀, z ∈ p.good := ae_mono hσ₀ hgood
  have hfull₀ : σ₀ p.goodᶜ = 0 := ae_iff.mp hgood₀
  have hgrp : Measurable (fun z : α × ℝ => p.group z.1) :=
    p.group_measurable.comp measurable_fst
  have hcoef : Measurable (fun z : α × ℝ => p.coefficients z.1) :=
    p.coefficients_measurable.comp measurable_fst
  have hsubbin : Measurable (fun z : α × ℝ => (⌊z.2 / h⌋ : ℤ)) := by fun_prop
  have hcover : ∀ᵐ z ∂σ₀, (p.group z.1, ⌊z.2 / h⌋, coefficientCode a (p.coefficients z.1)) ∈ F := by
    filter_upwards [hmem, hgood₀] with z hz hzg
    apply (mem_subbinStateTable G T C _ _ _).mpr
    exact ⟨hz.1, hTcover z.2 (p.good_window hzg).2, hz.2⟩
  have hθ : ∀ z ∈ F, 0 < θ z.1 := by
    intro z hz
    have hg : z.1 ∈ G := ((mem_subbinStateTable G T C _ _ _).mp hz).1
    exact div_pos (mul_pos (mul_pos hh (hW _ hg)) hq) hL
  have hM : ∀ z ∈ F, M z.1 ≤ (K * L) * θ z.1 := by
    intro z hz
    apply le_of_eq
    dsimp only [M, θ]
    field_simp
  have hband : ∀ g u, (∃ z, (g, u, z) ∈ F) → ∀ j : ℤ,
      (σ₀.restrict {z | p.group z.1 = g ∧ ⌊z.2 / h⌋ = u}).real
        {z | |quadratic (p.coefficients z.1) z.2 - a * (j : ℝ)| ≤ 10 * a + 3 * K * h} ≤ M g := by
    intro g u hactive j
    have hle := Measure.restrict_mono_measure hσ₀ {z | p.group z.1 = g ∧ ⌊z.2 / h⌋ = u}
    have hh' := ENNReal.toReal_mono (measure_ne_top _ _)
      (hle {z | |quadratic (p.coefficients z.1) z.2 - a * (j : ℝ)| ≤ 10 * a + 3 * K * h})
    exact hh'.trans (p.subbin_band g u j)
  obtain ⟨σ, lists, hσ, hbudget, hcard, hsuccess⟩ := grouped_subbin_derivative_lists σ₀
    (fun z : α × ℝ => p.coefficients z.1) hcoef Prod.snd
    (fun z : α × ℝ => p.group z.1) hgrp (fun z : α × ℝ => ⌊z.2 / h⌋) hsubbin
    p.good p.good_measurable hfull₀ C F a K h (K * L) θ M ha
    (mul_nonneg hK hL.le) hθ hM
    (fun z hz => ((mem_subbinStateTable G T C _ _ _).mp hz).2.2) hcover
    (fun z _ => p.coefficients_bound z.1) (fun z hz => (p.good_window hz).2)
    (fun z _ z' _ hzz =>
      Submission.Obl.k4_plank_projected_multiplicity.abs_sub_le_mesh_of_floor_eq hh hzz) hband
  have hweights : ∑ g ∈ G, p.weight g ≤ K := by
    exact (Finset.sum_le_sum_of_subset_of_nonneg hG (fun g _ _ => p.weight_nonneg g)).trans p.weight_budget
  have hsum : (∑ z ∈ F, ENNReal.ofReal (θ z.1)) ≤ ENNReal.ofReal (4 * A * K / L) := by
    exact subbin_state_floor_budget G T C p.weight h q L A K 4 hh.le hq.le hL hA
      p.weight_nonneg hC hT hweights
  exact ⟨σ, lists, hσ, hbudget.trans (add_le_add le_rfl hsum), hcard, hsuccess⟩

end
end Submission.Obl.k4_critical_derivative_evaluation_lists
