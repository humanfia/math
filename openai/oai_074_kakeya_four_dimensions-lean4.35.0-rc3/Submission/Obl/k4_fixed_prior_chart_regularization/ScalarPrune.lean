import Submission.Obl.k4_fixed_prior_chart_regularization.Defs

namespace Submission.Obl.k4_fixed_prior_chart_regularization

open MeasureTheory Set
open scoped ENNReal

variable {Ω : Type} [MeasurableSpace Ω]

/-- The old labeled mass of one scalar bin at a fixed time. -/
def scalarBinMass (ν : Measure Ω) (E : Set (Ω × ℝ)) (S : Ω × ℝ → ℝ)
    (w t : ℝ) (j : ℤ) : ℝ≥0∞ := ν {l | (l, t) ∈ E ∧ ⌊S (l, t) / w⌋ = j}

/-- Delete entries in scalar bins lighter than a prescribed floor. -/
def scalarPrune (ν : Measure Ω) (E : Set (Ω × ℝ)) (S : Ω × ℝ → ℝ)
    (w : ℝ) (m : ℝ≥0∞) : Set (Ω × ℝ) :=
  {p | p ∈ E ∧ m ≤ scalarBinMass ν E S w p.2 ⌊S p / w⌋}

theorem scalarPrune_subset (ν : Measure Ω) (E : Set (Ω × ℝ)) (S : Ω × ℝ → ℝ)
    (w : ℝ) (m : ℝ≥0∞) : scalarPrune ν E S w m ⊆ E := fun _ hp => hp.1

/-- Measurability of the instantaneous scalar-bin masses. -/
theorem measurable_scalarBinMass (ν : Measure Ω) [SFinite ν] {E : Set (Ω × ℝ)}
    (hE : MeasurableSet E) {S : Ω × ℝ → ℝ} (hS : Measurable S) (w : ℝ) (j : ℤ) :
    Measurable (fun t => scalarBinMass ν E S w t j) := by
  have hm : MeasurableSet {p : Ω × ℝ | p ∈ E ∧ ⌊S p / w⌋ = j} :=
    hE.inter ((Int.measurable_floor.comp (hS.div_const w)) (measurableSet_singleton j))
  exact measurable_measure_prodMk_right hm

/-- The scalar-bin floor is a measurable restriction of the labels. -/
theorem measurableSet_scalarPrune (ν : Measure Ω) [SFinite ν] {E : Set (Ω × ℝ)}
    (hE : MeasurableSet E) {S : Ω × ℝ → ℝ} (hS : Measurable S)
    (w : ℝ) (m : ℝ≥0∞) : MeasurableSet (scalarPrune ν E S w m) := by
  have heq : scalarPrune ν E S w m = E ∩ ⋃ j : ℤ,
      {p : Ω × ℝ | ⌊S p / w⌋ = j} ∩ {p | m ≤ scalarBinMass ν E S w p.2 j} := by
    ext p
    simp only [scalarPrune, mem_ofPred_eq, mem_inter_iff, mem_iUnion]
    constructor
    · intro hp
      exact ⟨hp.1, ⌊S p / w⌋, rfl, hp.2⟩
    · rintro ⟨hp, j, hj, hm⟩
      exact ⟨hp, hj.symm ▸ hm⟩
  rw [heq]
  refine hE.inter (MeasurableSet.iUnion fun j => ?_)
  exact ((Int.measurable_floor.comp (hS.div_const w)) (measurableSet_singleton j)).inter
    (measurableSet_le measurable_const ((measurable_scalarBinMass ν hE hS w j).comp measurable_snd))

/-- A support count pays for deleting all the light scalar bins at one time. -/
theorem scalarPrune_slice_loss (ν : Measure Ω) (E : Set (Ω × ℝ)) (S : Ω × ℝ → ℝ)
    (w t : ℝ) (m : ℝ≥0∞) (C : Finset ℤ)
    (hC : ∀ l, (l, t) ∈ E → ⌊S (l, t) / w⌋ ∈ C) :
    ν {l | (l, t) ∈ E \ scalarPrune ν E S w m} ≤ (C.card : ℝ≥0∞) * m := by
  classical
  let A : ℤ → Set Ω := fun j =>
    {l | (l, t) ∈ E \ scalarPrune ν E S w m ∧ ⌊S (l, t) / w⌋ = j}
  have hcover : {l | (l, t) ∈ E \ scalarPrune ν E S w m} ⊆ ⋃ j ∈ C, A j := by
    intro l hl
    exact mem_iUnion.mpr ⟨⌊S (l, t) / w⌋,
      mem_iUnion.mpr ⟨hC l hl.1, hl, rfl⟩⟩
  have hA : ∀ j, ν (A j) ≤ m := by
    intro j
    by_cases he : (A j).Nonempty
    · obtain ⟨l, hl, hj⟩ := he
      have hsmall : scalarBinMass ν E S w t j < m := by
        by_contra hh
        apply hl.2
        exact ⟨hl.1, hj.symm ▸ (not_lt.mp hh)⟩
      refine (measure_mono ?_).trans hsmall.le
      intro k hk
      exact ⟨hk.1.1, hk.2⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp he, measure_empty]
      exact zero_le
  calc ν {l | (l, t) ∈ E \ scalarPrune ν E S w m}
      ≤ ν (⋃ j ∈ C, A j) := measure_mono hcover
    _ ≤ ∑ j ∈ C, ν (A j) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ C, m := Finset.sum_le_sum fun j _ => hA j
    _ = (C.card : ℝ≥0∞) * m := by simp

/-- A uniform time-slice bound on a measurable event in unit time bounds its product mass. -/
theorem product_mass_le_of_unit_slices (ν : Measure Ω) [SFinite ν]
    {A : Set (Ω × ℝ)} (hA : MeasurableSet A) (hunit : A ⊆ univ ×ˢ Icc (0 : ℝ) 1)
    (B : ℝ≥0∞) (hslice : ∀ t, ν {l | (l, t) ∈ A} ≤ B) :
    (ν.prod volume) A ≤ B := by
  rw [Measure.prod_apply_symm hA]
  calc (∫⁻ t : ℝ, ν {l | (l, t) ∈ A}) ≤
      ∫⁻ t : ℝ, (Icc (0 : ℝ) 1).indicator (fun _ => B) t := by
        apply lintegral_mono
        intro t
        by_cases ht : t ∈ Icc (0 : ℝ) 1
        · simpa only [Set.indicator_of_mem ht] using hslice t
        · have he : {l | (l, t) ∈ A} = ∅ := by
            ext l
            simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
            intro hl
            exact ht (hunit hl).2
          simp [he, ht]
    _ = B := by rw [lintegral_indicator measurableSet_Icc]; simp

/-- One width of scalar-bin pruning costs at most its count times its floor. -/
theorem scalarPrune_mass_loss (ν : Measure Ω) [SFinite ν] {E : Set (Ω × ℝ)}
    (hE : MeasurableSet E) (hunit : E ⊆ univ ×ˢ Icc (0 : ℝ) 1)
    {S : Ω × ℝ → ℝ} (hS : Measurable S) (w : ℝ) (m B : ℝ≥0∞)
    (hsupport : ∀ t, ∃ C : Finset ℤ,
      (C.card : ℝ≥0∞) * m ≤ B ∧ ∀ l, (l, t) ∈ E → ⌊S (l, t) / w⌋ ∈ C) :
    (ν.prod volume) (E \ scalarPrune ν E S w m) ≤ B := by
  refine product_mass_le_of_unit_slices ν (hE.diff (measurableSet_scalarPrune ν hE hS w m))
    (fun _ hp => hunit hp.1) B ?_
  intro t
  obtain ⟨C, hB, hC⟩ := hsupport t
  exact (scalarPrune_slice_loss ν E S w t m C hC).trans hB

/-- The support exponent cancels the scalar-bin mass floor. -/
theorem scalarPrune_power_loss (ν : Measure Ω) [SFinite ν] {E : Set (Ω × ℝ)}
    (hE : MeasurableSet E) (hunit : E ⊆ univ ×ˢ Icc (0 : ℝ) 1)
    {S : Ω × ℝ → ℝ} (hS : Measurable S) {w d K H : ℝ}
    (hw : 0 < w) (hK : 0 ≤ K) (hH : 0 < H)
    (hsupport : ∀ t, ∃ C : Finset ℤ, (C.card : ℝ) ≤ K * w ^ (-d) ∧
      ∀ l, (l, t) ∈ E → ⌊S (l, t) / w⌋ ∈ C) :
    (ν.prod volume) (E \ scalarPrune ν E S w (ENNReal.ofReal (w ^ d / H))) ≤
      ENNReal.ofReal (K / H) := by
  apply scalarPrune_mass_loss ν hE hunit hS
  intro t
  obtain ⟨C, hC, hcover⟩ := hsupport t
  refine ⟨C, ?_, hcover⟩
  have heq : (K * w ^ (-d)) * (w ^ d / H) = K / H := by
    rw [Real.rpow_neg hw.le]
    field_simp
  calc (C.card : ℝ≥0∞) * ENNReal.ofReal (w ^ d / H)
      = ENNReal.ofReal ((C.card : ℝ) * (w ^ d / H)) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ((K * w ^ (-d)) * (w ^ d / H)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC (by positivity))
    _ = _ := congrArg ENNReal.ofReal heq

/-- Simultaneous scalar-bin floors on a finite width grid. The floors always
refer to the original event, so later deletions preserve them. -/
def scalarPruneGrid (ν : Measure Ω) (E : Set (Ω × ℝ)) (S : Ω × ℝ → ℝ)
    (W : Finset ℝ) (d H : ℝ) : Set (Ω × ℝ) :=
  {p | p ∈ E ∧ ∀ w ∈ W, ENNReal.ofReal (w ^ d / H) ≤
    scalarBinMass ν E S w p.2 ⌊S p / w⌋}

theorem scalarPruneGrid_subset (ν : Measure Ω) (E : Set (Ω × ℝ)) (S : Ω × ℝ → ℝ)
    (W : Finset ℝ) (d H : ℝ) : scalarPruneGrid ν E S W d H ⊆ E := fun _ hp => hp.1

theorem measurableSet_scalarPruneGrid (ν : Measure Ω) [SFinite ν] {E : Set (Ω × ℝ)}
    (hE : MeasurableSet E) {S : Ω × ℝ → ℝ} (hS : Measurable S)
    (W : Finset ℝ) (d H : ℝ) : MeasurableSet (scalarPruneGrid ν E S W d H) := by
  have heq : scalarPruneGrid ν E S W d H = E ∩ ⋂ w ∈ W,
      scalarPrune ν E S w (ENNReal.ofReal (w ^ d / H)) := by
    ext p
    simp only [scalarPruneGrid, scalarPrune, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    aesop
  rw [heq]
  exact hE.inter (MeasurableSet.biInter (Finset.countable_toSet W) fun w _ =>
    measurableSet_scalarPrune ν hE hS w _)

/-- The finite-grid deletions add against the original support budgets. -/
theorem scalarPruneGrid_loss (ν : Measure Ω) [SFinite ν] {E : Set (Ω × ℝ)}
    (hE : MeasurableSet E) (hunit : E ⊆ univ ×ˢ Icc (0 : ℝ) 1)
    {S : Ω × ℝ → ℝ} (hS : Measurable S) (W : Finset ℝ) {d K H : ℝ}
    (hW : ∀ w ∈ W, 0 < w) (hK : 0 ≤ K) (hH : 0 < H)
    (hsupport : ∀ w ∈ W, ∀ t, ∃ C : Finset ℤ, (C.card : ℝ) ≤ K * w ^ (-d) ∧
      ∀ l, (l, t) ∈ E → ⌊S (l, t) / w⌋ ∈ C) :
    (ν.prod volume) (E \ scalarPruneGrid ν E S W d H) ≤
      ENNReal.ofReal ((W.card : ℝ) * (K / H)) := by
  classical
  have hsub : E \ scalarPruneGrid ν E S W d H ⊆ ⋃ w ∈ W,
      E \ scalarPrune ν E S w (ENNReal.ofReal (w ^ d / H)) := by
    intro p hp
    have hn : ¬ ∀ w ∈ W, ENNReal.ofReal (w ^ d / H) ≤
        scalarBinMass ν E S w p.2 ⌊S p / w⌋ := fun hh => hp.2 ⟨hp.1, hh⟩
    push_neg at hn
    obtain ⟨w, hw, hh⟩ := hn
    refine mem_iUnion.mpr ⟨w, mem_iUnion.mpr ⟨hw, hp.1, ?_⟩⟩
    intro hpr
    exact (not_le_of_gt hh) hpr.2
  calc _ ≤ (ν.prod volume) (⋃ w ∈ W,
      E \ scalarPrune ν E S w (ENNReal.ofReal (w ^ d / H))) := measure_mono hsub
    _ ≤ ∑ w ∈ W, (ν.prod volume)
      (E \ scalarPrune ν E S w (ENNReal.ofReal (w ^ d / H))) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _w ∈ W, ENNReal.ofReal (K / H) := Finset.sum_le_sum fun w hw =>
      scalarPrune_power_loss ν hE hunit hS (hW w hw) hK hH (hsupport w hw)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

end Submission.Obl.k4_fixed_prior_chart_regularization
