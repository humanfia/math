import Submission.Obl.k4_wide_velocity_lists_scalar_preparation.PoolAbstract
import Submission.Obl.k4_wide_velocity_lists_scalar_preparation.FrameMeasure

set_option maxHeartbeats 1000000

namespace Submission.Obl.k4_wide_velocity_lists_scalar_preparation

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace Data.ListFrame

variable {α : Type} [MeasurableSpace α] {cfg : Data α} {k : ℕ} {r v m ε : ℝ}
    (f : ListFrame cfg k r v m ε)

/-- Actual original history regions, at most 27 output options per region,
and a total reference budget K suffice for the exact pooled-frame contract. -/
theorem pool_from_history (h : Valid cfg)
    {n : ℕ} (R : Fin n → Set (α × ℝ)) (hR : ∀ i, MeasurableSet (R i))
    (hdisj : Pairwise (fun i j => Disjoint (R i) (R j)))
    (hcover : ∀ᵐ p ∂f.law, ∃ i, p ∈ R i)
    (options : Fin n → Finset ((Fin 2 → ℤ) × ℤ))
    (hoptions : ∀ i, (options i).card ≤ 27)
    (hopt : ∀ i, ∀ᵐ p ∂f.law, p ∈ R i →
      (scalarCell (f.coeff p.1) p.2 (cfg.N k ^ (-m)),
        ⌊scalarX (f.coeff p.1) p.2 / cfg.N k ^ (-r - v)⌋) ∈ options i)
    (W : Fin n → ℝ≥0∞) (hWsum : ∑ i, W i ≤ ENNReal.ofReal (cfg.K k))
    (hcap : ∀ i a,
      f.law (R i ∩ {p | ⌊cfg.b k p.1 3 / cfg.N k ^ (-m)⌋ = a}) ≤
        W i * cfg.π k {w | ⌊w / cfg.N k ^ (-m)⌋ = a}) :
    ∃ law : Measure (α × ℝ), law ≤ f.law ∧
      ENNReal.ofReal (cfg.N k ^ (-ε) / 2) ≤ law univ ∧
      ∃ terminal : Finset ((Fin 2 → ℤ) × ℤ),
        (terminal.card : ℝ) * (cfg.N k ^ (-m)) ^ 2 ≤
          54 * cfg.K k * cfg.N k ^ (2 * ε) * cfg.N k ^ (cfg.d * v) ∧
        ∀ᵐ p ∂law,
          (scalarCell (f.coeff p.1) p.2 (cfg.N k ^ (-m)),
            ⌊scalarX (f.coeff p.1) p.2 / cfg.N k ^ (-r - v)⌋) ∈ terminal := by
  letI : IsFiniteMeasure f.law := f.finite_law
  letI : IsProbabilityMeasure (cfg.π k) := (h.basic k).2.2.1
  let ξ := cfg.N k ^ (-m)
  let A := cfg.N k ^ (-ε)
  let B := cfg.N k ^ ε
  let V := cfg.N k ^ (cfg.d * v)
  let δreal := A / (54 * cfg.K k)
  let δ := ENNReal.ofReal δreal
  let M := ENNReal.ofReal (B * V / ξ ^ 2)
  let out (p : α × ℝ) := (scalarCell (f.coeff p.1) p.2 ξ,
    ⌊scalarX (f.coeff p.1) p.2 / cfg.N k ^ (-r - v)⌋)
  let vel (p : α × ℝ) := ⌊cfg.b k p.1 3 / ξ⌋
  let palette := (cfg.π k).map (fun w : ℝ => ⌊w / ξ⌋)
  have hN : 0 < cfg.N k := by linarith [h.scale k]
  have hK : 0 < cfg.K k := by linarith [h.loss_lower k]
  have hξ : 0 < ξ := Real.rpow_pos_of_pos hN _
  have hA : 0 < A := Real.rpow_pos_of_pos hN _
  have hB : 0 < B := Real.rpow_pos_of_pos hN _
  have hV : 0 < V := Real.rpow_pos_of_pos hN _
  have hδreal : 0 < δreal := by dsimp [δreal]; positivity
  have hδ0 : δ ≠ 0 := by dsimp [δ]; positivity
  have hδt : δ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hM : M ≠ ⊤ := ENNReal.ofReal_ne_top
  have hb := f.coeff_measurable
  have hY : Measurable (fun p : α × ℝ => scalarY (f.coeff p.1) p.2) := by
    change Measurable (fun p : α × ℝ => f.coeff p.1 0 + p.2 * f.coeff p.1 1)
    fun_prop
  have hX : Measurable (fun p : α × ℝ => scalarX (f.coeff p.1) p.2) := by
    change Measurable (fun p : α × ℝ =>
      f.coeff p.1 2 + p.2 * f.coeff p.1 3 + p.2 ^ 2 * f.coeff p.1 4)
    fun_prop
  have hcell : Measurable (fun p : α × ℝ => scalarCell (f.coeff p.1) p.2 ξ) := by
    apply Measurable.of_eval
    intro i
    fin_cases i
    · exact Int.measurable_floor.comp (measurable_snd.div_const ξ)
    · exact Int.measurable_floor.comp (hY.div_const ξ)
  have hout : Measurable out := hcell.prodMk (Int.measurable_floor.comp (hX.div_const _))
  have hvel : Measurable vel := Int.measurable_floor.comp
    ((((measurable_pi_apply 3).comp (h.basic k).1).comp measurable_fst).div_const ξ)
  have hfloor : Measurable (fun w : ℝ => ⌊w / ξ⌋) :=
    Int.measurable_floor.comp (measurable_id.div_const ξ)
  have hπ : palette univ ≤ 1 := by
    dsimp [palette]
    rw [Measure.map_apply hfloor MeasurableSet.univ, preimage_univ, measure_univ]
  have hpalette (a : ℤ) : palette {a} = cfg.π k {w | ⌊w / ξ⌋ = a} := by
    dsimp only [palette]
    rw [Measure.map_apply hfloor (measurableSet_singleton a)]
    rfl
  have hL (a : ℤ) : ((f.lists a).card : ℝ≥0∞) ≤ M := by
    rw [← ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    apply (le_div_iff₀ (sq_pos_of_pos hξ)).mpr
    exact f.lists_bound a
  obtain ⟨law, hle, hmass, terminal, hcard, hterminal⟩ := pooled_terminal f.law out hout vel hvel
    palette hπ R hR hdisj hcover options hopt W
    (by intro i a; rw [hpalette]; exact hcap i a)
    f.lists M hM hL f.lists_ae δ hδ0 hδt
  have hbudget : ∑ i, ((options i).card : ℝ≥0∞) * W i ≤
      ENNReal.ofReal (27 * cfg.K k) := by
    calc
      _ ≤ ∑ i, (27 : ℝ≥0∞) * W i := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul' (by exact_mod_cast hoptions i) le_rfl
      _ = (27 : ℝ≥0∞) * ∑ i, W i := (Finset.mul_sum _ _ _).symm
      _ ≤ (27 : ℝ≥0∞) * ENNReal.ofReal (cfg.K k) := mul_le_mul' le_rfl hWsum
      _ = _ := by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have hδcost : δ * ∑ i, ((options i).card : ℝ≥0∞) * W i ≤ ENNReal.ofReal (A / 2) := by
    apply le_trans (mul_le_mul' le_rfl hbudget)
    apply le_of_eq
    dsimp only [δ]
    rw [← ENNReal.ofReal_mul hδreal.le]
    congr 1
    dsimp [δreal]
    field_simp <;> ring
  have hhalf : ENNReal.ofReal (A / 2) ≤ law univ := by
    have hh : ENNReal.ofReal A ≤ law univ + ENNReal.ofReal (A / 2) :=
      f.mass_lower.trans (hmass.trans (add_le_add le_rfl hδcost))
    have hsum : ENNReal.ofReal A = ENNReal.ofReal (A / 2) + ENNReal.ofReal (A / 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    rw [hsum] at hh
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hh
  have hneg : A⁻¹ = B := by
    dsimp [A, B]
    rw [← Real.rpow_neg hN.le]
    simp
  have hBsq : B * B = cfg.N k ^ (2 * ε) := by
    dsimp [B]
    rw [← Real.rpow_add hN]
    congr 1
    ring
  have hproduct : δreal⁻¹ * (B * V / ξ ^ 2) * ξ ^ 2 =
      54 * cfg.K k * cfg.N k ^ (2 * ε) * V := by
    dsimp [δreal]
    rw [inv_div, div_eq_mul_inv, hneg, ← hBsq]
    field_simp <;> ring
  have hcard' : ENNReal.ofReal ((terminal.card : ℝ) * ξ ^ 2) ≤
      ENNReal.ofReal (54 * cfg.K k * cfg.N k ^ (2 * ε) * V) := by
    calc
      _ = (terminal.card : ℝ≥0∞) * ENNReal.ofReal (ξ ^ 2) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ (δ⁻¹ * M) * ENNReal.ofReal (ξ ^ 2) := mul_le_mul' hcard le_rfl
      _ = _ := by
        dsimp only [δ, M]
        rw [← ENNReal.ofReal_inv_of_pos hδreal,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), hproduct]
  have hcardReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcard'
  simp only [ENNReal.toReal_ofReal (by positivity : 0 ≤ (terminal.card : ℝ) * ξ ^ 2),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 54 * cfg.K k * cfg.N k ^ (2 * ε) * V)] at hcardReal
  exact ⟨law, hle, hhalf, terminal, hcardReal, hterminal⟩

end Data.ListFrame

end

end Submission.Obl.k4_wide_velocity_lists_scalar_preparation
