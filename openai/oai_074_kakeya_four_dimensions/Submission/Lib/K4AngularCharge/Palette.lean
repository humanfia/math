/- Adapted from: here:o107 (session x0359, branch x0359-libcharge, commit dbbe0acd). -/
import Mathlib
import Submission.Lib.K4AngularCharge.AngularCharge
import Submission.Lib.K4AngularCharge.ChartCells

/-!
# The one-dimensional palette of a narrow label

`narrow_label_palette`: a label whose velocities lie in a strip `|v₁ - c₃ - c₄ v₀| ≤ W` has, after
share pruning, at most `3 (2 W / ε + 2 |c₄| + 2) (α / β) / θ` of its mass in each cell of the
major velocity `v₀` (on the good set of the angular and pure densities). This is how the
two-dimensional angular cap gives the one-dimensional palette bound `π(B_p) ≤ K p^S` of a
finite-narrowness parent (paper Prop. 4.7(3)).
-/

namespace Submission.Lib.K4AngularCharge

open MeasureTheory ProbabilityTheory

open scoped ENNReal

variable {P O : Type*} [MeasurableSpace P] [StandardBorelSpace P] [Nonempty P] [MeasurableSpace O]

/-- **One-dimensional palette of a narrow label.** If the velocities `(v₀, v₁)` of a label lie in
a strip `|v₁ - c₃ - c₄ v₀| ≤ W`, then after share pruning each cell `⌊v₀ / ε⌋ = a` of the major
velocity carries, on the good set, at most `3 (2 W / ε + 2 |c₄| + 2) (α / β) / θ` of the label
mass (paper Prop. 4.7(3): the finite-narrowness palette is one-dimensional). -/
theorem narrow_label_palette [MeasurableEq O] (μ : Measure P) [IsFiniteMeasure μ] (obs : P → O)
    (hobs : Measurable obs) (vel : P → Fin 2 → ℝ) (hvel : Measurable vel) {ε : ℝ} (hε : 0 < ε)
    (lam : Measure O) [SigmaFinite lam] (g : O → ℝ≥0∞) (hg : Measurable g)
    (hmap : μ.map obs = lam.withDensity g) (G : O × (Fin 2 → ℤ) → ℝ≥0∞) (hG : Measurable G)
    (hmapG : μ.map (fun p => (obs p, fun j => ⌊vel p j / ε⌋)) =
      (lam.prod Measure.count).withDensity G)
    {F : Set P} (hF : MeasurableSet F) {c₃ c₄ W : ℝ} (hW : 0 ≤ W)
    (hstrip : ∀ p ∈ F, |vel p 1 - c₃ - c₄ * vel p 0| ≤ W)
    (θ α β : ℝ≥0∞) (hθ : θ ≠ 0) (hβ : β ≠ 0) (a : ℤ) :
    μ (F ∩ {p | θ ≤ labelShare μ obs F p} ∩
        {p | G (obs p, fun j => ⌊vel p j / ε⌋) ≤ α ∧ β ≤ g (obs p)} ∩
        {p | ⌊vel p 0 / ε⌋ = a}) ≤
      ENNReal.ofReal (3 * (2 * W / ε + 2 * |c₄| + 2)) * ((α / β) / θ * μ F) := by
  classical
  set cell : P → (Fin 2 → ℤ) := fun p j => ⌊vel p j / ε⌋ with hcell_def
  have hcell : Measurable cell := by
    refine measurable_pi_iff.mpr fun j => Int.measurable_floor.comp ?_
    exact ((measurable_pi_apply j).comp hvel).div_const ε
  -- the strip over the major cell `a` is a tilted box around its center
  obtain ⟨V, hVcard, hVmem⟩ := exists_cells_tilted ((a + 1 / 2 : ℝ) * ε)
    (c₃ + c₄ * ((a + 1 / 2 : ℝ) * ε)) c₄ (ε / 2) W ε hε (by positivity) hW
  set S := F ∩ {p | θ ≤ labelShare μ obs F p} ∩
    {p | G (obs p, cell p) ≤ α ∧ β ≤ g (obs p)}
  have hsub : S ∩ {p | ⌊vel p 0 / ε⌋ = a} ⊆ ⋃ c ∈ V, (S ∩ {p | cell p = c}) := by
    intro p ⟨hpS, hpa⟩
    have hpa' : ⌊vel p 0 / ε⌋ = a := hpa
    have hF' : p ∈ F := hpS.1.1
    have hlo := Int.floor_le (vel p 0 / ε)
    have hhi := Int.lt_floor_add_one (vel p 0 / ε)
    rw [hpa'] at hlo hhi
    have hlo' : (a : ℝ) * ε ≤ vel p 0 := by
      have := mul_le_mul_of_nonneg_right hlo hε.le; rwa [div_mul_cancel₀ _ hε.ne'] at this
    have hhi' : vel p 0 < ((a : ℝ) + 1) * ε := by
      have := mul_lt_mul_of_pos_right hhi hε; rwa [div_mul_cancel₀ _ hε.ne'] at this
    have h0 : |vel p 0 - (a + 1 / 2 : ℝ) * ε| ≤ ε / 2 := by
      rw [abs_le]; constructor <;> nlinarith
    have h1 : |vel p 1 - (c₃ + c₄ * ((a + 1 / 2 : ℝ) * ε)) - c₄ * (vel p 0 - (a + 1 / 2 : ℝ) * ε)|
        ≤ W := by
      have := hstrip p hF'
      calc _ = |vel p 1 - c₃ - c₄ * vel p 0| := by ring_nf
        _ ≤ W := this
    have hmem := hVmem _ _ h0 h1
    have hcp : cell p = (![⌊vel p 0 / ε⌋, ⌊vel p 1 / ε⌋] : Fin 2 → ℤ) := by
      funext j; fin_cases j <;> rfl
    simp only [Set.mem_iUnion, exists_prop]
    exact ⟨cell p, hcp ▸ hmem, hpS, rfl⟩
  calc μ (S ∩ {p | ⌊vel p 0 / ε⌋ = a})
      ≤ ∑ c ∈ V, μ (S ∩ {p | cell p = c}) :=
        (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _c ∈ V, (α / β) / θ * μ F := by
        refine Finset.sum_le_sum fun c _ => ?_
        exact label_conditional_cap μ obs hobs cell hcell lam g hg hmap G hG hmapG hF θ α β hθ hβ c
    _ = V.card * ((α / β) / θ * μ F) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal (3 * (2 * W / ε + 2 * |c₄| + 2)) * ((α / β) / θ * μ F) := by
        gcongr
        rw [← ENNReal.ofReal_natCast]
        apply ENNReal.ofReal_le_ofReal
        refine hVcard.trans (le_of_eq ?_)
        field_simp
        ring

end Submission.Lib.K4AngularCharge
