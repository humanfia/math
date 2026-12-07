import Submission.KacWardSymbol

open Filter MeasureTheory
open scoped BigOperators Pointwise Topology

namespace Submission.SymbolLimit

/-- The real form of the determinant of one square-lattice Fourier block. -/
noncomputable def squareSymbol (t x y : ℝ) : ℝ :=
  (1 + t ^ 2) ^ 2 -
    2 * t * (1 - t ^ 2) *
      (Real.cos (2 * Real.pi * x) + Real.cos (2 * Real.pi * y))

/-- A normalized `L × L` logarithmic Fourier sum, with independent half-mode
shifts in the two directions. -/
noncomputable def gridLogSymbol (L : ℕ) (a b t : ℝ) : ℝ :=
  (∑ j : Fin L, ∑ k : Fin L,
      Real.log (squareSymbol t ((((j : ℕ) : ℝ) + a) / L)
        ((((k : ℕ) : ℝ) + b) / L))) / (L : ℝ) ^ 2

theorem continuous_squareSymbol (t : ℝ) :
    Continuous fun p : Fin 2 → ℝ => squareSymbol t (p 0) (p 1) := by
  unfold squareSymbol
  fun_prop

theorem squareSymbol_pos_of_abs_le_eighth {t x y : ℝ}
    (ht : |t| ≤ 1 / 8) : 0 < squareSymbol t x y := by
  have hcosx : |Real.cos (2 * Real.pi * x)| ≤ 1 := Real.abs_cos_le_one _
  have hcosy : |Real.cos (2 * Real.pi * y)| ≤ 1 := Real.abs_cos_le_one _
  have htL : -(1 / 8 : ℝ) ≤ t := (abs_le.mp ht).1
  have htU : t ≤ (1 / 8 : ℝ) := (abs_le.mp ht).2
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  have ht2U : t ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by nlinarith
  have honeSub : 0 ≤ 1 - t ^ 2 := by nlinarith
  have honeSubAbs : |1 - t ^ 2| ≤ 1 := by
    rw [abs_of_nonneg honeSub]
    linarith
  have hsumAbs :
      |Real.cos (2 * Real.pi * x) + Real.cos (2 * Real.pi * y)| ≤ 2 := by
    calc
      _ ≤ |Real.cos (2 * Real.pi * x)| + |Real.cos (2 * Real.pi * y)| :=
        abs_add_le _ _
      _ ≤ 2 := by linarith
  have hperturb :
      |2 * t * (1 - t ^ 2) *
          (Real.cos (2 * Real.pi * x) + Real.cos (2 * Real.pi * y))| ≤ 1 / 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      2 * |t| * |1 - t ^ 2| *
          |Real.cos (2 * Real.pi * x) + Real.cos (2 * Real.pi * y)| ≤
          2 * (1 / 8 : ℝ) * 1 * 2 := by gcongr
      _ = 1 / 2 := by norm_num
  have hbase : 1 ≤ (1 + t ^ 2) ^ 2 := by nlinarith [sq_nonneg (t ^ 2)]
  unfold squareSymbol
  linarith [le_abs_self
    (2 * t * (1 - t ^ 2) *
      (Real.cos (2 * Real.pi * x) + Real.cos (2 * Real.pi * y)))]

theorem continuous_log_squareSymbol {t : ℝ} (ht : |t| ≤ 1 / 8) :
    Continuous fun p : Fin 2 → ℝ =>
      Real.log (squareSymbol t (p 0) (p 1)) := by
  exact (continuous_squareSymbol t).log fun p =>
    (squareSymbol_pos_of_abs_le_eighth (x := p 0) (y := p 1) ht).ne'

/-- The half-open unit square, represented in the coordinate model used by
Mathlib's lattice-sum convergence theorem. -/
def unitBox : Set (Fin 2 → ℝ) :=
  Set.univ.pi fun _ => Set.Ico 0 1

theorem unitBox_isBounded : Bornology.IsBounded unitBox := by
  exact Bornology.IsBounded.pi fun _ => Metric.isBounded_Ico 0 1

theorem unitBox_measurable : MeasurableSet unitBox := by
  exact MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem unitBox_frontier_volume : volume (frontier unitBox) = 0 := by
  exact (Set.ordConnected_pi fun _ _ => Set.ordConnected_Ico).null_frontier

noncomputable def integerLattice : Set (Fin 2 → ℝ) :=
  ↑(Submodule.span ℤ (Set.range ⇑(Pi.basisFun ℝ (Fin 2))))

noncomputable def latticeLogSymbol (L : ℕ) (t : ℝ) : ℝ :=
  (∑' p : ↑(unitBox ∩ (L : ℝ)⁻¹ • integerLattice),
      Real.log (squareSymbol t (p.1 0) (p.1 1))) / (L : ℝ) ^ 2

noncomputable def integralLogSymbol (t : ℝ) : ℝ :=
  ∫ p in unitBox, Real.log (squareSymbol t (p 0) (p 1))

theorem tendsto_latticeLogSymbol {t : ℝ} (ht : |t| ≤ 1 / 8) :
    Tendsto (fun L : ℕ => latticeLogSymbol L t) atTop
      (𝓝 (integralLogSymbol t)) := by
  simpa only [latticeLogSymbol, integralLogSymbol, integerLattice,
    Fintype.card_fin] using
    tendsto_tsum_div_pow_atTop_integral unitBox
      (fun p : Fin 2 → ℝ => Real.log (squareSymbol t (p 0) (p 1)))
      (continuous_log_squareSymbol ht) unitBox_isBounded unitBox_measurable
      unitBox_frontier_volume

end Submission.SymbolLimit
