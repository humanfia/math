import Submission.Obl.k4_fixed_prior_chart_regularization.ScalarCaps
import Submission.Obl.k4_fixed_prior_chart_regularization.ScalarPrune
import Submission.Obl.k4_contact_fine_labels_from_coarse_cover.FrozenCellCaps

namespace Submission.Obl.k4_fixed_prior_chart_regularization

open MeasureTheory Set
open scoped ENNReal

variable {Ω : Type} [MeasurableSpace Ω]

/-- At a tested width, old scalar-bin floors turn the old scalar interval cap
into a local support count for the retained event. -/
theorem local_count_at_floor {ν : Measure Ω} {y : Ω → Fin 2 → ℝ}
    {β γ : Ω → ℝ} {F : ℝ → Fin 2 → ℝ} {E E' : Set (Ω × ℝ)}
    {ζ d K H q r : ℝ} (hK : 1 ≤ K) (hH : 0 < H) (hq : 0 < q)
    (hζq : ζ ≤ q) (hqr : q ≤ r) (hr1 : r ≤ 1)
    (hy : ∀ l i, |y l i| ≤ K) (hF : ∀ t i, |F t i| ≤ K)
    (hE : MeasurableSet E) (hS : Measurable fun p : Ω × ℝ => scalar y β γ F p.1 p.2)
    (hsub : E' ⊆ E) (hcaps : MixedCaps ν y β γ E ζ d K)
    (hsupp : ScalarSupport y β γ F E ζ d K)
    (hfloor : ∀ l t, (l, t) ∈ E' → ENNReal.ofReal (q ^ d / H) ≤
      scalarBinMass ν E (fun p => scalar y β γ F p.1 p.2) q t ⌊scalar y β γ F l t / q⌋)
    (t a : ℝ) : ∃ C : Finset ℤ,
    (C.card : ℝ) ≤ 160 * K ^ 4 * H * (r / q) ^ d ∧
    ∀ l, (l, t) ∈ E' → a ≤ scalar y β γ F l t → scalar y β γ F l t ≤ a + r →
      ⌊scalar y β γ F l t / q⌋ ∈ C := by
  classical
  obtain ⟨J, _, hJ⟩ := hsupp t q hζq (hqr.trans hr1)
  let C := J.filter fun j => ∃ l, (l, t) ∈ E' ∧ a ≤ scalar y β γ F l t ∧
    scalar y β γ F l t ≤ a + r ∧ ⌊scalar y β γ F l t / q⌋ = j
  let cell (j : ℤ) : Set Ω := {l | (l, t) ∈ E ∧ ⌊scalar y β γ F l t / q⌋ = j}
  have hm (j : ℤ) : MeasurableSet (cell j) := by
    have hbase : MeasurableSet {p : Ω × ℝ | p ∈ E ∧ ⌊scalar y β γ F p.1 p.2 / q⌋ = j} :=
      hE.inter ((Int.measurable_floor.comp (hS.div_const q)) (measurableSet_singleton j))
    exact measurable_prodMk_right hbase
  have hdisj : PairwiseDisjoint (↑C : Set ℤ) cell := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro l hi hj
    exact hij (hi.2.symm.trans hj.2)
  have hcover : (⋃ j ∈ C, cell j) ⊆
      {l | (l, t) ∈ E ∧ |scalar y β γ F l t - a| ≤ 2 * r} := by
    intro l hl
    simp only [mem_iUnion] at hl
    obtain ⟨j, hj, hl⟩ := hl
    obtain ⟨l0, hl0, hlo, hhi, hcode⟩ := (Finset.mem_filter.mp hj).2
    have hgap := Submission.Obl.k4_contact_fine_labels_from_coarse_cover.scalar_bin_distance hq
      (hl.2.trans hcode.symm)
    have h0 : |scalar y β γ F l0 t - a| ≤ r := by rw [abs_le]; constructor <;> linarith
    refine ⟨hl.1, ?_⟩
    calc |scalar y β γ F l t - a| ≤
        |scalar y β γ F l t - scalar y β γ F l0 t| + |scalar y β γ F l0 t - a| :=
          abs_sub_le _ _ _
      _ ≤ q + r := add_le_add hgap h0
      _ ≤ 2 * r := by linarith
  have hsum : (C.card : ℝ≥0∞) * ENNReal.ofReal (q ^ d / H) ≤
      ENNReal.ofReal (160 * K ^ 4 * r ^ d) := by
    calc _ = ∑ _j ∈ C, ENNReal.ofReal (q ^ d / H) := by simp
      _ ≤ ∑ j ∈ C, ν (cell j) := by
        apply Finset.sum_le_sum
        intro j hj
        obtain ⟨l, hl, _, _, hcode⟩ := (Finset.mem_filter.mp hj).2
        simpa only [scalarBinMass, hcode] using hfloor l t hl
      _ = ν (⋃ j ∈ C, cell j) := (measure_biUnion_finset hdisj (fun j _ => hm j)).symm
      _ ≤ ν {l | (l, t) ∈ E ∧ |scalar y β γ F l t - a| ≤ 2 * r} := measure_mono hcover
      _ ≤ _ := scalar_band_cap hK (hq.trans_le hqr) (hζq.trans hqr) hr1 hy hF hcaps t a
  have hK0 : 0 ≤ K := by linarith
  have hr0 : 0 < r := hq.trans_le hqr
  have hreal : (C.card : ℝ) * (q ^ d / H) ≤ 160 * K ^ 4 * r ^ d := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hsum
    exact ENNReal.ofReal_le_ofReal_iff (by positivity) |>.mp hsum
  have heq : (160 * K ^ 4 * H * (r / q) ^ d) * (q ^ d / H) = 160 * K ^ 4 * r ^ d := by
    rw [Real.div_rpow (hq.trans_le hqr).le hq.le]
    field_simp
  refine ⟨C, ?_, ?_⟩
  · apply (mul_le_mul_iff_left₀ (by positivity : 0 < q ^ d / H)).mp
    rwa [heq]
  · intro l hl hlo hhi
    exact Finset.mem_filter.mpr ⟨hJ l (hsub hl), l, hl, hlo, hhi, rfl⟩

/-- A list at a finer scalar width gives a list at any coarser width, with
at most four new bins per listed old bin. -/
theorem coarsen_scalar_list (S : Ω → ℝ) (L : Set Ω) {w q : ℝ}
    (hw : 0 < w) (hq : 0 < q) (hwq : w ≤ q) (C : Finset ℤ)
    (hC : ∀ l ∈ L, ⌊S l / w⌋ ∈ C) : ∃ D : Finset ℤ,
    (D.card : ℝ) ≤ 4 * (C.card : ℝ) ∧ ∀ l ∈ L, ⌊S l / q⌋ ∈ D := by
  classical
  choose J hJ hcover using fun j : ℤ =>
    Submission.Obl.k4_critical_switching_state_preparation.scalar_interval_bin_cover
      (w * (j : ℝ)) q (w / q) hq (div_nonneg hw.le hq.le)
  refine ⟨C.biUnion J, ?_, ?_⟩
  · calc ((C.biUnion J).card : ℝ) ≤ ∑ j ∈ C, ((J j).card : ℝ) := by
          exact_mod_cast (Finset.card_biUnion_le : (C.biUnion J).card ≤ ∑ j ∈ C, (J j).card)
      _ ≤ ∑ _j ∈ C, (4 : ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        exact (hJ j).trans (by have := (div_le_one hq).mpr hwq; linarith)
      _ = 4 * (C.card : ℝ) := by simp; ring
  · intro l hl
    apply Finset.mem_biUnion.mpr
    refine ⟨⌊S l / w⌋, hC l hl, ?_⟩
    apply hcover
    simpa only [div_mul_cancel₀ w hq.ne'] using
      Submission.Obl.k4_scalar_coefficient_clustering.floor_scaled_error hw (S l)

/-- A grid with controlled multiplicative gaps gives local scalar counts on
the entire width range after one simultaneous measurable pruning. -/
theorem scalarPruneGrid_localCounts {ν : Measure Ω} {y : Ω → Fin 2 → ℝ}
    {β γ : Ω → ℝ} {F : ℝ → Fin 2 → ℝ} {E : Set (Ω × ℝ)}
    {ζ d K H R : ℝ} (hζ : 0 < ζ) (hd : 0 ≤ d) (hK : 1 ≤ K) (hH : 0 < H)
    (hR : 1 ≤ R) (W : Finset ℝ)
    (hgrid : ∀ q : ℝ, ζ ≤ q → q ≤ 1 → ∃ w ∈ W, ζ ≤ w ∧ w ≤ q ∧ q ≤ R * w)
    (hy : ∀ l i, |y l i| ≤ K) (hF : ∀ t i, |F t i| ≤ K)
    (hE : MeasurableSet E) (hS : Measurable fun p : Ω × ℝ => scalar y β γ F p.1 p.2)
    (hcaps : MixedCaps ν y β γ E ζ d K) (hsupp : ScalarSupport y β γ F E ζ d K) :
    LocalCounts y β γ F (scalarPruneGrid ν E (fun p => scalar y β γ F p.1 p.2) W d H)
      ζ d (640 * K ^ 4 * H * R ^ d) := by
  intro t q r a hq hqr hr1
  have hq0 : 0 < q := hζ.trans_le hq
  have hr0 : 0 < r := hq0.trans_le hqr
  have hK0 : 0 ≤ K := by linarith
  obtain ⟨w, hw, hζw, hwq, hqw⟩ := hgrid q hq (hqr.trans hr1)
  have hw0 : 0 < w := hζ.trans_le hζw
  obtain ⟨C, hCsize, hC⟩ := local_count_at_floor hK hH hw0 hζw (hwq.trans hqr) hr1
    hy hF hE hS (scalarPruneGrid_subset ν E _ W d H) hcaps hsupp
    (fun l t hl => hl.2 w hw) t a
  obtain ⟨D, hDsize, hD⟩ := coarsen_scalar_list (fun l => scalar y β γ F l t)
    {l | (l, t) ∈ scalarPruneGrid ν E (fun p => scalar y β γ F p.1 p.2) W d H ∧
      a ≤ scalar y β γ F l t ∧ scalar y β γ F l t ≤ a + r}
    hw0 hq0 hwq C (fun l hl => hC l hl.1 hl.2.1 hl.2.2)
  have hratio : r / w ≤ R * (r / q) := by
    calc r / w = (r / q) * (q / w) := by field_simp
      _ ≤ (r / q) * R := mul_le_mul_of_nonneg_left
        ((div_le_iff₀ hw0).mpr hqw) (div_nonneg hr0.le hq0.le)
      _ = R * (r / q) := mul_comm _ _
  have hpow : (r / w) ^ d ≤ R ^ d * (r / q) ^ d := by
    calc _ ≤ (R * (r / q)) ^ d := Real.rpow_le_rpow (by positivity) hratio hd
      _ = _ := Real.mul_rpow (by linarith) (by positivity)
  refine ⟨D, ?_, fun l hl hlo hhi => hD l ⟨hl, hlo, hhi⟩⟩
  calc (D.card : ℝ) ≤ 4 * (C.card : ℝ) := hDsize
    _ ≤ 4 * (160 * K ^ 4 * H * (r / w) ^ d) := by gcongr
    _ ≤ 4 * (160 * K ^ 4 * H * (R ^ d * (r / q) ^ d)) := by gcongr
    _ = _ := by ring

end Submission.Obl.k4_fixed_prior_chart_regularization
