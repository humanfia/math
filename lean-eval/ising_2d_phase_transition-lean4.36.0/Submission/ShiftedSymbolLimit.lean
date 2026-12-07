import Submission.SymbolLimit

open Filter MeasureTheory
open scoped BigOperators Pointwise Topology
open Submodule Pointwise

namespace Submission.ShiftedSymbolLimit

open SymbolLimit

noncomputable def shiftedLatticeLogSymbol
    (L : ℕ) (a b t : ℝ) : ℝ :=
  (∑' p : ↑(unitBox ∩ (L : ℝ)⁻¹ • integerLattice),
      Real.log (squareSymbol t (p.1 0 + a / L) (p.1 1 + b / L))) /
    (L : ℝ) ^ 2

theorem one_half_le_squareSymbol {t x y : ℝ} (ht : |t| ≤ 1 / 8) :
    1 / 2 ≤ squareSymbol t x y := by
  have hcosx : |Real.cos (2 * Real.pi * x)| ≤ 1 := Real.abs_cos_le_one _
  have hcosy : |Real.cos (2 * Real.pi * y)| ≤ 1 := Real.abs_cos_le_one _
  have ht2 : t ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
    have hmul : |t| * |t| ≤ (1 / 8 : ℝ) * (1 / 8) :=
      mul_le_mul ht ht (abs_nonneg t) (by norm_num)
    nlinarith [sq_abs t]
  have honeSub : 0 ≤ 1 - t ^ 2 := by nlinarith [sq_nonneg t]
  have honeSubAbs : |1 - t ^ 2| ≤ 1 := by
    rw [abs_of_nonneg honeSub]
    nlinarith [sq_nonneg t]
  have hsumAbs :
      |Real.cos (2 * Real.pi * x) + Real.cos (2 * Real.pi * y)| ≤ 2 := by
    calc
      _ ≤ |Real.cos (2 * Real.pi * x)| + |Real.cos (2 * Real.pi * y)| :=
        abs_add_le _ _
      _ ≤ 2 := by linarith
  have hperturb :
      |2 * t * (1 - t ^ 2) *
          (Real.cos (2 * Real.pi * x) + Real.cos (2 * Real.pi * y))| ≤
        1 / 2 := by
    rw [abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      2 * |t| * |1 - t ^ 2| *
          |Real.cos (2 * Real.pi * x) + Real.cos (2 * Real.pi * y)| ≤
          2 * (1 / 8 : ℝ) * 1 * 2 := by gcongr
      _ = 1 / 2 := by norm_num
  have hbase : 1 ≤ (1 + t ^ 2) ^ 2 := by
    nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
  rw [squareSymbol]
  linarith [le_abs_self
    (2 * t * (1 - t ^ 2) *
      (Real.cos (2 * Real.pi * x) + Real.cos (2 * Real.pi * y)))]

theorem abs_log_sub_log_le_of_half_le {x y : ℝ}
    (hx : 1 / 2 ≤ x) (hy : 1 / 2 ≤ y) :
    |Real.log y - Real.log x| ≤ 2 * |y - x| := by
  simpa only [Real.norm_eq_abs] using
    (Convex.norm_image_sub_le_of_norm_deriv_le
      (𝕜 := ℝ) (f := Real.log) (s := Set.Ici (1 / 2 : ℝ))
      (fun z hz => by
        change 1 / 2 ≤ z at hz
        exact Real.differentiableAt_log
          (ne_of_gt ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hz)))
      (fun z hz => by
        change 1 / 2 ≤ z at hz
        have hzpos : 0 < z := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hz
        rw [Real.deriv_log, Real.norm_eq_abs, abs_inv,
          abs_of_pos hzpos]
        rw [inv_le_comm₀ hzpos (by norm_num : (0 : ℝ) < 2)]
        norm_num at hz ⊢
        linarith)
      (convex_Ici (1 / 2 : ℝ)) hx hy)

theorem abs_symbolCoefficient_le {t : ℝ} (ht : |t| ≤ 1 / 8) :
    |2 * t * (1 - t ^ 2)| ≤ 1 / 4 := by
  have ht2 : t ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
    have hmul : |t| * |t| ≤ (1 / 8 : ℝ) * (1 / 8) :=
      mul_le_mul ht ht (abs_nonneg t) (by norm_num)
    nlinarith [sq_abs t]
  have hone : 0 ≤ 1 - t ^ 2 := by nlinarith [sq_nonneg t]
  have honeAbs : |1 - t ^ 2| ≤ 1 := by
    rw [abs_of_nonneg hone]
    nlinarith [sq_nonneg t]
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    2 * |t| * |1 - t ^ 2| ≤ 2 * (1 / 8 : ℝ) * 1 := by gcongr
    _ = 1 / 4 := by norm_num

theorem abs_squareSymbol_shift_sub_le {t x y dx dy : ℝ}
    (ht : |t| ≤ 1 / 8) :
    |squareSymbol t (x + dx) (y + dy) - squareSymbol t x y| ≤
      2 * (|dx| + |dy|) := by
  have hcosx :
      |Real.cos (2 * Real.pi * (x + dx)) -
          Real.cos (2 * Real.pi * x)| ≤ 8 * |dx| := by
    calc
      _ ≤ |2 * Real.pi * (x + dx) - 2 * Real.pi * x| :=
        Real.abs_cos_sub_cos_le _ _
      _ = 2 * Real.pi * |dx| := by
        rw [show 2 * Real.pi * (x + dx) - 2 * Real.pi * x =
          2 * Real.pi * dx by ring, abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
      _ ≤ 8 * |dx| := by
        gcongr
        nlinarith [Real.pi_le_four]
  have hcosy :
      |Real.cos (2 * Real.pi * (y + dy)) -
          Real.cos (2 * Real.pi * y)| ≤ 8 * |dy| := by
    calc
      _ ≤ |2 * Real.pi * (y + dy) - 2 * Real.pi * y| :=
        Real.abs_cos_sub_cos_le _ _
      _ = 2 * Real.pi * |dy| := by
        rw [show 2 * Real.pi * (y + dy) - 2 * Real.pi * y =
          2 * Real.pi * dy by ring, abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
      _ ≤ 8 * |dy| := by
        gcongr
        nlinarith [Real.pi_le_four]
  rw [squareSymbol, squareSymbol]
  have hrewrite :
      (1 + t ^ 2) ^ 2 -
          2 * t * (1 - t ^ 2) *
            (Real.cos (2 * Real.pi * (x + dx)) +
              Real.cos (2 * Real.pi * (y + dy))) -
        ((1 + t ^ 2) ^ 2 -
          2 * t * (1 - t ^ 2) *
            (Real.cos (2 * Real.pi * x) + Real.cos (2 * Real.pi * y))) =
        -(2 * t * (1 - t ^ 2)) *
          ((Real.cos (2 * Real.pi * (x + dx)) -
              Real.cos (2 * Real.pi * x)) +
            (Real.cos (2 * Real.pi * (y + dy)) -
              Real.cos (2 * Real.pi * y))) := by ring
  rw [hrewrite, abs_mul, abs_neg]
  calc
    |2 * t * (1 - t ^ 2)| *
        |(Real.cos (2 * Real.pi * (x + dx)) - Real.cos (2 * Real.pi * x)) +
          (Real.cos (2 * Real.pi * (y + dy)) - Real.cos (2 * Real.pi * y))| ≤
        (1 / 4 : ℝ) * (8 * |dx| + 8 * |dy|) := by
      gcongr
      · exact abs_symbolCoefficient_le ht
      · exact (abs_add_le _ _).trans (add_le_add hcosx hcosy)
    _ = 2 * (|dx| + |dy|) := by ring

theorem abs_log_squareSymbol_shift_sub_le {t x y dx dy : ℝ}
    (ht : |t| ≤ 1 / 8) :
    |Real.log (squareSymbol t (x + dx) (y + dy)) -
        Real.log (squareSymbol t x y)| ≤ 4 * (|dx| + |dy|) := by
  calc
    |Real.log (squareSymbol t (x + dx) (y + dy)) -
        Real.log (squareSymbol t x y)| ≤
        2 * |squareSymbol t (x + dx) (y + dy) - squareSymbol t x y| :=
      abs_log_sub_log_le_of_half_le
        (one_half_le_squareSymbol (x := x) (y := y) ht)
        (one_half_le_squareSymbol (x := x + dx) (y := y + dy) ht)
    _ ≤ 4 * (|dx| + |dy|) := by
      have h := abs_squareSymbol_shift_sub_le
        (x := x) (y := y) (dx := dx) (dy := dy) ht
      linarith

theorem latticePoints_finite (L : ℕ) [NeZero L] :
    Set.Finite (unitBox ∩ (L : ℝ)⁻¹ • integerLattice) := by
  rw [integerLattice, ← coe_pointwise_smul,
    ZSpan.smul _ (inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne L)))]
  exact ZSpan.setFinite_inter _ unitBox_isBounded

theorem abs_shiftedLatticeLogSymbol_sub_le
    (L : ℕ) [NeZero L] (a b : ℝ) {t : ℝ} (ht : |t| ≤ 1 / 8) :
    |shiftedLatticeLogSymbol L a b t - latticeLogSymbol L t| ≤
      ((Nat.card ↑(unitBox ∩ (L : ℝ)⁻¹ • integerLattice) : ℝ) /
        (L : ℝ) ^ 2) * (4 * (|a| + |b|) / L) := by
  letI : Fintype ↑(unitBox ∩ (L : ℝ)⁻¹ • integerLattice) :=
    (latticePoints_finite L).fintype
  rw [shiftedLatticeLogSymbol, latticeLogSymbol, ← sub_div, abs_div,
    abs_of_pos (sq_pos_of_pos (by exact_mod_cast NeZero.pos L : 0 < (L : ℝ))),
    tsum_fintype, tsum_fintype, ← Finset.sum_sub_distrib]
  calc
    |∑ p : ↑(unitBox ∩ (L : ℝ)⁻¹ • integerLattice),
        (Real.log (squareSymbol t (p.1 0 + a / L) (p.1 1 + b / L)) -
          Real.log (squareSymbol t (p.1 0) (p.1 1)))| / (L : ℝ) ^ 2 ≤
        (∑ _p : ↑(unitBox ∩ (L : ℝ)⁻¹ • integerLattice),
          4 * (|a / L| + |b / L|)) / (L : ℝ) ^ 2 := by
      gcongr
      calc
        |∑ p : ↑(unitBox ∩ (L : ℝ)⁻¹ • integerLattice),
            (Real.log (squareSymbol t (p.1 0 + a / L) (p.1 1 + b / L)) -
              Real.log (squareSymbol t (p.1 0) (p.1 1)))| ≤
            ∑ p : ↑(unitBox ∩ (L : ℝ)⁻¹ • integerLattice),
              |Real.log (squareSymbol t (p.1 0 + a / L) (p.1 1 + b / L)) -
                Real.log (squareSymbol t (p.1 0) (p.1 1))| := by
          simpa [Real.norm_eq_abs] using norm_sum_le
            (Finset.univ : Finset ↑(unitBox ∩ (L : ℝ)⁻¹ • integerLattice))
            (fun p =>
              Real.log (squareSymbol t (p.1 0 + a / L) (p.1 1 + b / L)) -
                Real.log (squareSymbol t (p.1 0) (p.1 1)))
        _ ≤ ∑ _p : ↑(unitBox ∩ (L : ℝ)⁻¹ • integerLattice),
              4 * (|a / L| + |b / L|) := by
          apply Finset.sum_le_sum
          intro p _
          exact abs_log_squareSymbol_shift_sub_le ht
    _ = ((Nat.card ↑(unitBox ∩ (L : ℝ)⁻¹ • integerLattice) : ℝ) /
          (L : ℝ) ^ 2) * (4 * (|a| + |b|) / L) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
        Nat.card_eq_fintype_card]
      have hL : 0 < (L : ℝ) := by exact_mod_cast NeZero.pos L
      rw [abs_div, abs_div, abs_of_pos hL]
      ring

theorem volumeReal_unitBox : volume.real unitBox = 1 := by
  rw [measureReal_def, unitBox, MeasureTheory.volume_pi, Measure.pi_pi, Real.volume_Ico,
    sub_zero, ENNReal.ofReal_one, Finset.prod_const_one]
  rfl

theorem tendsto_latticePointRatio :
    Tendsto
      (fun L : ℕ =>
        (Nat.card ↑(unitBox ∩ (L : ℝ)⁻¹ • integerLattice) : ℝ) /
          (L : ℝ) ^ 2)
      atTop (𝓝 1) := by
  simpa only [integerLattice, Fintype.card_fin, volumeReal_unitBox] using
    tendsto_card_div_pow_atTop_volume unitBox unitBox_isBounded
      unitBox_measurable unitBox_frontier_volume

theorem tendsto_shiftedLatticeLogSymbol
    (a b : ℝ) {t : ℝ} (ht : |t| ≤ 1 / 8) :
    Tendsto (fun L : ℕ => shiftedLatticeLogSymbol L a b t) atTop
      (𝓝 (integralLogSymbol t)) := by
  have hsmall : Tendsto (fun L : ℕ => 4 * (|a| + |b|) / (L : ℝ))
      atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds.mul
        (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)))
  have hupper : Tendsto
      (fun L : ℕ =>
        ((Nat.card ↑(unitBox ∩ (L : ℝ)⁻¹ • integerLattice) : ℝ) /
          (L : ℝ) ^ 2) * (4 * (|a| + |b|) / (L : ℝ)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_latticePointRatio.mul hsmall
  have hdiff : Tendsto
      (fun L : ℕ => shiftedLatticeLogSymbol L a b t - latticeLogSymbol L t)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have heventually := hupper.eventually (Metric.ball_mem_nhds 0 hε)
    have hall : ∀ᶠ L : ℕ in atTop,
        dist (shiftedLatticeLogSymbol L a b t - latticeLogSymbol L t) 0 < ε := by
      filter_upwards [heventually, eventually_ge_atTop 1] with L hLbound hLpos
      rw [Real.dist_eq, sub_zero]
      haveI : NeZero L := ⟨Nat.ne_of_gt hLpos⟩
      have hupperNonneg : 0 ≤
          ((Nat.card ↑(unitBox ∩ (L : ℝ)⁻¹ • integerLattice) : ℝ) /
            (L : ℝ) ^ 2) * (4 * (|a| + |b|) / (L : ℝ)) := by positivity
      have hupperLt :
          ((Nat.card ↑(unitBox ∩ (L : ℝ)⁻¹ • integerLattice) : ℝ) /
            (L : ℝ) ^ 2) * (4 * (|a| + |b|) / (L : ℝ)) < ε := by
        simpa [Real.dist_eq, abs_of_nonneg hupperNonneg,
          abs_of_nonneg (add_nonneg (abs_nonneg a) (abs_nonneg b))] using hLbound
      exact (abs_shiftedLatticeLogSymbol_sub_le L a b ht).trans_lt hupperLt
    exact Filter.eventually_atTop.1 hall
  have hadd := hdiff.add (tendsto_latticeLogSymbol ht)
  simpa only [zero_add, sub_add_cancel] using hadd

end Submission.ShiftedSymbolLimit
