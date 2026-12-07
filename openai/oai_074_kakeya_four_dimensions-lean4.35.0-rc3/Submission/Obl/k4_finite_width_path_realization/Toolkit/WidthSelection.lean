/- Adapted from same-tree o119, session x0401, commit 19d6f4b3eda81f6d7228948a9996d889733ab672,
   Submission/Obl/k4_finite_width_critical_contradiction/WidthSelection.lean (namespace renamed; any
   earlier provenance is kept below). -/
import Submission.Obl.k4_finite_width_path_realization.Toolkit.Subatlases
import Submission.Obl.k4_finite_width_path_realization.Toolkit.ExclusionGuards

/-! A forbidden terminal width forces a substantial subfamily of wider charts.
The retained slack can be arbitrarily smaller than the fixed guard tolerance. -/

namespace Submission.Obl.k4_finite_width_path_realization

open MeasureTheory

noncomputable def Atlas.narrowLabels {p : Data} {k : ℕ} (a : Atlas p k)
    (threshold : ℝ) : Finset (Fin a.C) := by
  classical
  exact Finset.univ.filter fun b => |Matrix.det (a.Q b)| * (4 : ℝ) ^ a.T ≤ threshold

theorem Atlas.mem_narrowLabels {p : Data} {k : ℕ} (a : Atlas p k)
    (threshold : ℝ) (b : Fin a.C) :
    b ∈ a.narrowLabels threshold ↔ |Matrix.det (a.Q b)| * (4 : ℝ) ^ a.T ≤ threshold := by
  classical
  simp [Atlas.narrowLabels]

/-- If the narrow subfamily carried enough mass, it would itself be a true
terminal system at the forbidden width. -/
theorem narrow_subatlas_mass_lt {p : Data} (hp : p.Valid) {M D k : ℕ}
    {h w ε κ' : ℝ} (hguard : ¬ NarrowTerminalAt p M D h w ε k)
    {a : Atlas p k} (hκ : 1 ≤ a.κ) (hK : p.K k ≤ a.κ)
    (hκ' : a.κ ≤ κ') (hκN : κ' ≤ p.N k ^ ε)
    (hT : (2 : ℝ) ^ a.T ≤ p.N k ^ (h + ε)) (ha : a.TrueAt M D p.L) :
    (a.restrictTo (a.narrowLabels (p.N k ^ (-w + ε)))).mass < ENNReal.ofReal κ'⁻¹ := by
  classical
  let s := a.narrowLabels (p.N k ^ (-w + ε))
  by_contra! hm
  have hmass : ENNReal.ofReal κ'⁻¹ ≤
      ∑ b ∈ s, ENNReal.ofReal (p.ω k (a.γ b)) * ((p.ν k (a.γ b)).prod volume) (a.F b) := by
    simpa only [Atlas.mass_restrictTo] using hm
  let b := (a.restrictTo s).enlarge κ'
  apply hguard
  refine ⟨b, hκ.trans hκ', hK.trans hκ', hκN, hT, ?_,
    ha.restrictTo hp hκ hκ' s hmass⟩
  intro i
  change |Matrix.det (a.Q (s.orderEmbOfFin rfl i))| * (4 : ℝ) ^ a.T ≤ p.N k ^ (-w + ε)
  exact (a.mem_narrowLabels _ _).mp (s.orderEmbOfFin_mem rfl i)

/-- A mass lower bound with a factor two survives deletion of the forbidden
narrow labels. Every retained chart has a uniform lower determinant bound. -/
theorem wide_subatlas {p : Data} (hp : p.Valid) {M D k : ℕ}
    {h w ε κ' : ℝ} (hguard : ¬ NarrowTerminalAt p M D h w ε k)
    {a : Atlas p k} (hκ : 1 ≤ a.κ) (hK : p.K k ≤ a.κ)
    (hκ' : a.κ ≤ κ') (hκN : κ' ≤ p.N k ^ ε)
    (hT : (2 : ℝ) ^ a.T ≤ p.N k ^ (h + ε)) (ha : a.TrueAt M D p.L)
    (hmass : ENNReal.ofReal κ'⁻¹ + ENNReal.ofReal κ'⁻¹ ≤ a.mass) :
    ∃ s : Finset (Fin a.C),
      ENNReal.ofReal κ'⁻¹ ≤ (a.restrictTo s).mass ∧
      (∀ b ∈ s, p.N k ^ (-w + ε) < |Matrix.det (a.Q b)| * (4 : ℝ) ^ a.T) ∧
      ((a.restrictTo s).enlarge κ').TrueAt M D p.L := by
  classical
  let s := a.narrowLabels (p.N k ^ (-w + ε))
  have hsmall : (a.restrictTo s).mass < ENNReal.ofReal κ'⁻¹ :=
    narrow_subatlas_mass_lt hp hguard hκ hK hκ' hκN hT ha
  have hsplit : (a.restrictTo s).mass + (a.restrictTo sᶜ).mass = a.mass := by
    rw [Atlas.mass_restrictTo, Atlas.mass_restrictTo]
    exact Finset.sum_add_sum_compl s _
  have hwide : ENNReal.ofReal κ'⁻¹ ≤ (a.restrictTo sᶜ).mass := by
    by_contra! hn
    have hsum := ENNReal.add_lt_add hsmall hn
    rw [hsplit] at hsum
    exact (not_lt_of_ge hmass) hsum
  refine ⟨sᶜ, hwide, ?_, ha.restrictTo hp hκ hκ' sᶜ ?_⟩
  · intro b hb
    have hn : b ∉ s := Finset.mem_compl.mp hb
    exact lt_of_not_ge (fun h => hn ((a.mem_narrowLabels _ _).mpr h))
  · simpa only [Atlas.mass_restrictTo] using hwide

end Submission.Obl.k4_finite_width_path_realization
