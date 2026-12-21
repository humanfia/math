import Submission.Obl.k4_critical_derivative_evaluation_lists.UniformGroupLists
import Submission.Obl.k4_critical_derivative_evaluation_lists.CoefficientBounds
import Submission.Obl.k4_critical_derivative_evaluation_lists.NativeObserver
import Submission.Obl.k4_critical_derivative_evaluation_lists.ObserverScales
import Submission.Obl.k4_critical_derivative_evaluation_lists.SmallDepth

namespace Submission.Obl.k4_critical_derivative_evaluation_lists

open MeasureTheory Set Filter
open scoped ENNReal Classical
open Submission.Obl.k4_scalar_coefficient_clustering

noncomputable section
namespace Data

variable {α : Type} [MeasurableSpace α]

/-- The grouped scalar construction, tied to the unchanged frozen current
law and actual trajectory coordinates. -/
structure NativeScalarInput (cfg : Data α) (k : ℕ) (s K D : ℝ) where
  scalar : GroupedScalarInput α (ℤ × (Fin 2 → ℤ)) (cfg.N k) K s cfg.d
  current_eq : scalar.current = cfg.ρ k
  group_eq : ∀ l, scalar.group l = coarseGroup D (cfg.N k ^ (-(200 * s))) (cfg.b k l)
  coefficients_eq : ∀ p ∈ scalar.good, scalar.coefficients p.1 = scalarCoefficients (cfg.b k p.1)
  bounded_good : ∀ p ∈ scalar.good, ∀ e, |cfg.b k p.1 e| ≤ 4 * cfg.K k ^ 2
  defect_good : ∀ p ∈ scalar.good, |cfg.b k p.1 4 + cfg.b k p.1 0| ≤ cfg.N k ^ (-s)
  initial_positive : 0 < D
  initial_comparison : cfg.N k ^ (-s) ≤ cfg.K k ^ 2 * D

variable {cfg : Data α}

/-- Every quantitative loss is chosen after the single fixed depth. The
grouped scalar list construction and actual observer reconstruction then
give the exact frozen conclusion. -/
theorem Valid.lists_of_native_scalar_inputs (h : cfg.Valid)
    (hinput : ∀ s : ℝ, 0 < s → 1000 * s < cfg.U → 1000 * s < cfg.e₀ → s < 1 →
      ∀ ζ : ℝ, 0 < ζ → ∀ᶠ k in atTop, ∃ K D : ℝ,
        1 ≤ K ∧ K ≤ cfg.N k ^ ζ ∧ Nonempty (NativeScalarInput cfg k s K D)) : cfg.Lists := by
  apply h.lists_of_fixed_depth
  intro s hs hsU hse hs1 η hη
  obtain ⟨ζ, hζ, N₀, hN₀, hscalar⟩ := scalar_lists_of_grouped_input cfg.d s (η / 2)
    h.dimension_nonneg h.dimension_lt_one hs (by positivity)
  have hsU' : s ≤ cfg.U := by linarith
  filter_upwards [hinput s hs hsU hse hs1 ζ hζ,
    h.eventually_assignment_level hs hsU',
    h.scale_limit.eventually (eventually_ge_atTop N₀),
    h.eventually_observer_budget hη] with k hkin lev hkN hkobs
  obtain ⟨K, D, hK, hKN, ⟨inp⟩⟩ := hkin
  obtain ⟨σ, lists, hσ, hmass, hcard, hmem⟩ :=
    hscalar (cfg.N k) hkN K hK hKN α (ℤ × (Fin 2 → ℤ)) inp.scalar
  have hσρ : σ ≤ cfg.ρ k := by simpa only [inp.current_eq] using hσ
  have hgood : ∀ᵐ p ∂σ, p ∈ inp.scalar.good :=
    ae_mono hσ (ae_iff.mpr inp.scalar.good_full)
  have hN1 : 1 ≤ cfg.N k := by linarith [h.scale k]
  have hNp : 0 < cfg.N k := by linarith
  have hmass' : ENNReal.ofReal (cfg.N k ^ (-η)) ≤ σ univ :=
    (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))).trans hmass
  have hmem' : ∀ᵐ p ∂σ, ⌊cfg.b k p.1 5 / cfg.N k ^ (-s)⌋ ∈
      lists (coarseGroup D (cfg.N k ^ (-(200 * s))) (cfg.b k p.1))
        ⌊p.2 / cfg.N k ^ (-4 * s)⌋
        ⌊(cfg.b k p.1 2 + p.2 * cfg.b k p.1 5) / cfg.N k ^ (-s)⌋ := by
    filter_upwards [hmem, hgood] with p hp hpg
    simp only [inp.coefficients_eq p hpg, quadratic_scalarCoefficients, inp.group_eq] at hp
    simpa [scalarCoefficients] using hp
  have hJ : 1 ≤ cfg.K k ^ 2 := one_le_pow₀ (h.subpower.1 k)
  have hscales := h.fine_observer_scales k hs.le
  exact lev.listAt_of_coarse_lists h hs.le σ hσρ hmass' inp.scalar.good hgood
    inp.bounded_good (fun p hp => (inp.scalar.good_window hp).2) inp.defect_good
    inp.initial_positive (Real.rpow_pos_of_pos hNp _) (Real.rpow_pos_of_pos hNp _)
    hJ inp.initial_comparison (Real.rpow_nonneg hNp.le _)
    hscales.1 hscales.2.1 hscales.2.2 le_rfl
    (hkobs _ hJ le_rfl) lists hcard hmem'

end Data
end
end Submission.Obl.k4_critical_derivative_evaluation_lists
