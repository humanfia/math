import Submission.Obl.br3_measurable_endpoint_sampling.Sampling
import Submission.Obl.br3_weighted_graph_separation.Graph
import Submission.Obl.br3_weighted_graph_separation.Grid

/-!
Parity sampling of the bounded output strip. Keeping the best of the eight
parity classes makes the selected points themselves separated. Their windows
can therefore be literal amplitude slices, with no phase transfer.
-/

open MeasureTheory Set Metric Finset
open scoped ENNReal

namespace Submission.Obl.br3_measurable_endpoint_sampling

open Submission.Obl.br3_weighted_graph_separation
  (scalarCell pointCell slopeColor pointColor scalarCell_close pointCell_close
    scalarCell_separated pointCell_separated select_color)

abbrev OutputCell := ℤ × (Fin 2 → ℤ)
abbrev OutputColor := ZMod 2 × (Fin 2 → ZMod 2)

noncomputable def outputCell (ρ : ℝ) (q : Output) : OutputCell :=
  (scalarCell ρ q.1, pointCell ρ q.2)

noncomputable def outputColor (k : OutputCell) : OutputColor :=
  ((k.1 : ZMod 2), fun i => (k.2 i : ZMod 2))

def outputStrip (S : ℝ) : Set Output :=
  Icc (0 : ℝ) 1 ×ˢ closedBall (0 : Plane) S

def outputBox (S ρ : ℝ) (k : OutputCell) : Set Output :=
  outputStrip S ∩ {q | outputCell ρ q = k}

theorem measurable_outputCell (ρ : ℝ) : Measurable (outputCell ρ) := by
  have hfloor : Measurable (scalarCell ρ) := by
    unfold scalarCell
    exact Int.measurable_floor.comp (measurable_id.div_const ρ)
  exact (hfloor.comp measurable_fst).prodMk
    (Measurable.of_eval fun i => hfloor.comp
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).measurable.comp measurable_snd))

theorem measurableSet_outputBox (S ρ : ℝ) (k : OutputCell) :
    MeasurableSet (outputBox S ρ k) := by
  exact (isClosed_Icc.prod isClosed_closedBall).measurableSet.inter
    ((measurableSet_singleton k).preimage (measurable_outputCell ρ))

/-- Only finitely many grid cells meet a bounded output strip. -/
theorem finite_output_cells {S ρ : ℝ} (hS : 1 ≤ S) (hρ : 0 < ρ) :
    (outputCell ρ '' outputStrip S).Finite := by
  classical
  let J : Finset ℤ := Icc ⌊-S / ρ⌋ ⌊S / ρ⌋
  let cells : Finset OutputCell := J ×ˢ Fintype.piFinset (fun _ : Fin 2 => J)
  apply cells.finite_toSet.subset
  rintro k ⟨q, hq, rfl⟩
  have ht : q.1 ∈ Icc (0 : ℝ) 1 := hq.1
  have hx : ‖q.2‖ ≤ S := by simpa using hq.2
  have hcell (x : ℝ) (hxl : -S ≤ x) (hxu : x ≤ S) : scalarCell ρ x ∈ J := by
    exact mem_Icc.mpr ⟨Int.floor_mono (div_le_div_of_nonneg_right hxl hρ.le),
      Int.floor_mono (div_le_div_of_nonneg_right hxu hρ.le)⟩
  apply mem_product.mpr
  refine ⟨hcell q.1 (by linarith [ht.1]) (ht.2.trans hS), ?_⟩
  apply Fintype.mem_piFinset.mpr
  intro i
  have hi : |q.2 i| ≤ S :=
    (show |q.2 i| ≤ ‖q.2‖ by simpa using PiLp.norm_apply_le q.2 i).trans hx
  exact hcell (q.2 i) (abs_le.mp hi).1 (abs_le.mp hi).2

/-- Points in one cell are within two mesh widths in the product metric. -/
theorem outputBox_subset_closedBall {S ρ : ℝ} (hρ : 0 < ρ) {k : OutputCell}
    {p : Output} (hp : p ∈ outputBox S ρ k) :
    outputBox S ρ k ⊆ closedBall p (2 * ρ) := by
  intro q hq
  have heq : outputCell ρ q = outputCell ρ p := hq.2.trans hp.2.symm
  have ht := scalarCell_close hρ (congrArg Prod.fst heq)
  have hx := pointCell_close hρ (congrArg Prod.snd heq)
  change max (dist q.1 p.1) (dist q.2 p.2) ≤ 2 * ρ
  rw [Real.dist_eq]
  exact max_le (by linarith) hx.le

/-- The grid-cell enclosing ball has volume sixteen pi times the mesh cubed. -/
theorem volume_outputBall_two {ρ : ℝ} (hρ : 0 ≤ ρ) (q : Output) :
    volume (closedBall q (2 * ρ)) = ENNReal.ofReal (16 * Real.pi * ρ ^ 3) := by
  rw [← closedBall_prod_same]
  change (volume.prod volume) (_ ×ˢ _) = _
  rw [Measure.prod_prod, Real.volume_closedBall, EuclideanSpace.volume_closedBall_fin_two,
    ← ENNReal.ofReal_pow (mul_nonneg (by norm_num) hρ) 2,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 * ρ) ^ 2),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * (2 * ρ))]
  congr 1
  ring

theorem volume_outputBox_le {S ρ : ℝ} (hρ : 0 < ρ) {k : OutputCell}
    {p : Output} (hp : p ∈ outputBox S ρ k) :
    volume (outputBox S ρ k) ≤ ENNReal.ofReal (16 * Real.pi * ρ ^ 3) := by
  exact (measure_mono (outputBox_subset_closedBall hρ hp)).trans_eq
    (volume_outputBall_two hρ.le p)

/-- Equal parity and different cell indices force the frozen separation. -/
theorem outputCell_separated {ρ : ℝ} (hρ : 0 < ρ) {p q : Output}
    (hcolor : outputColor (outputCell ρ p) = outputColor (outputCell ρ q))
    (hne : outputCell ρ p ≠ outputCell ρ q) :
    ρ ≤ |p.1 - q.1| ∨ ρ ≤ ‖p.2 - q.2‖ := by
  by_cases ht : scalarCell ρ p.1 = scalarCell ρ q.1
  · right
    apply (pointCell_separated hρ (congrArg Prod.snd hcolor) ?_).trans_eq
    · exact dist_eq_norm _ _
    · intro hx
      exact hne (Prod.ext ht hx)
  · exact Or.inl (scalarCell_separated hρ (congrArg Prod.fst hcolor) ht)

/-- Finite endpoint sampling with literal sample points. The universal
constant includes the eight parity classes and the near-maximum factor. -/
theorem parity_endpoint_samples {S : ℝ} (hS : 1 ≤ S) {lam : ℝ} (hlam : 0 < lam)
    (g : Output → ℂ) (hg : AEStronglyMeasurable g volume)
    (hbound : ∃ D : ℝ, ∀ q, ‖g q‖ ≤ D)
    (hsupp : ∀ q, g q ≠ 0 → q ∈ outputStrip S) :
    ∃ s : Finset Output,
      (∀ q ∈ s, q.1 ∈ Icc (0 : ℝ) 1 ∧ ‖q.2‖ ≤ S) ∧
      (∀ p ∈ s, ∀ q ∈ s, p ≠ q →
        lam⁻¹ ≤ |p.1 - q.1| ∨ lam⁻¹ ≤ ‖p.2 - q.2‖) ∧
      eLpNorm g 3 volume ^ (3 : ℕ) ≤
        ENNReal.ofReal (1024 * Real.pi * lam ^ (-3 : ℝ)) *
          ENNReal.ofReal (∑ q ∈ s, ‖g q‖ ^ 3) := by
  classical
  let ρ := lam⁻¹
  have hρ : 0 < ρ := inv_pos.mpr hlam
  have hfinite := finite_output_cells hS hρ
  let cells := hfinite.toFinset
  have hnonempty : ∀ k ∈ cells, (outputBox S ρ k).Nonempty := by
    intro k hk
    have : k ∈ outputCell ρ '' outputStrip S := by simpa [cells] using hk
    obtain ⟨q, hq, heq⟩ := this
    exact ⟨q, hq, heq⟩
  have hselect (k : OutputCell) : ∃ p : Output, k ∈ cells →
      p ∈ outputBox S ρ k ∧
        ∀ q ∈ outputBox S ρ k, ‖g q‖ ≤ 2 * ‖g p‖ := by
    by_cases hk : k ∈ cells
    · obtain ⟨D, hD⟩ := hbound
      have hb : BddAbove ((fun q => ‖g q‖) '' outputBox S ρ k) := by
        refine ⟨D, ?_⟩
        rintro z ⟨q, hq, rfl⟩
        exact hD q
      obtain ⟨p, hp, hmax⟩ := exists_nearMax_norm (hnonempty k hk) g hb
      exact ⟨p, fun _ => ⟨hp, hmax⟩⟩
    · exact ⟨0, fun hk' => False.elim (hk hk')⟩
  choose P hP using hselect
  have htest := eLpNorm_cube_le_samples cells (outputBox S ρ) g hg
    (fun k hk => measurableSet_outputBox S ρ k)
    (fun q hq => ⟨outputCell ρ q,
      by simpa [cells] using mem_image_of_mem (outputCell ρ) (hsupp q hq),
      hsupp q hq, rfl⟩)
    (fun k => 2 * ‖g (P k)‖) (fun _ _ => by positivity)
    (fun k hk => (hP k hk).2)
    (v := ENNReal.ofReal (16 * Real.pi * ρ ^ 3))
    (fun k hk => volume_outputBox_le hρ (hP k hk).1)
  obtain ⟨color, hcolor⟩ := select_color cells outputColor (fun k => ‖g (P k)‖ ^ 3)
  have hcard : Fintype.card OutputColor = 8 := by
    norm_num [OutputColor, Fintype.card_prod, Fintype.card_fun]
  rw [hcard] at hcolor
  norm_num only [Nat.cast_ofNat] at hcolor
  let chosen := cells.filter (fun k => outputColor k = color)
  have hchosen (k : OutputCell) (hk : k ∈ chosen) : k ∈ cells := (mem_filter.mp hk).1
  have hsum : (∑ k ∈ cells, (2 * ‖g (P k)‖) ^ 3) ≤
      64 * ∑ k ∈ chosen, ‖g (P k)‖ ^ 3 := by
    calc
      _ = 8 * ∑ k ∈ cells, ‖g (P k)‖ ^ 3 := by
        rw [mul_sum]
        apply sum_congr rfl
        intro k hk
        ring
      _ ≤ 8 * (8 * ∑ k ∈ chosen, ‖g (P k)‖ ^ 3) :=
        mul_le_mul_of_nonneg_left hcolor (by norm_num)
      _ = _ := by ring
  have hinj : Set.InjOn P (↑chosen : Set OutputCell) := by
    intro k hk l hl heq
    calc
      k = outputCell ρ (P k) := (hP k (hchosen k hk)).1.2.symm
      _ = outputCell ρ (P l) := congrArg _ heq
      _ = l := (hP l (hchosen l hl)).1.2
  refine ⟨chosen.image P, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hq
    have h := (hP k (hchosen k hk)).1.1
    simpa only [outputStrip, mem_prod, mem_closedBall, dist_zero_right] using h
  · intro p hp q hq hne
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hp
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hq
    have hkP := (hP k (hchosen k hk)).1.2
    have hlP := (hP l (hchosen l hl)).1.2
    apply outputCell_separated hρ
    · rw [hkP, hlP]
      exact (mem_filter.mp hk).2.trans (mem_filter.mp hl).2.symm
    · rw [hkP, hlP]
      intro hkl
      exact hne (congrArg P hkl)
  · have hle := htest.trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hsum))
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 64), ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 16 * Real.pi * ρ ^ 3)] at hle
    have hsumP : (∑ q ∈ chosen.image P, ‖g q‖ ^ 3) =
        ∑ k ∈ chosen, ‖g (P k)‖ ^ 3 := sum_image hinj
    rw [hsumP]
    have hpow : ρ ^ 3 = lam ^ (-3 : ℝ) := by
      rw [Real.rpow_neg hlam.le, Real.rpow_ofNat, ← inv_pow]
    rw [hpow] at hle
    convert hle using 1 <;> congr 2 <;> ring

end Submission.Obl.br3_measurable_endpoint_sampling
