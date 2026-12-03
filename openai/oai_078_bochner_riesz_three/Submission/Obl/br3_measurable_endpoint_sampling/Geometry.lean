import Mathlib

/-!
Finite separated covers for endpoint sampling, with the volume of their
three-dimensional output cells. The product metric separates either time
or the spatial coordinate, as required by the endpoint interface.
-/

open Set Metric MeasureTheory
open scoped ENNReal NNReal

namespace Submission.Obl.br3_measurable_endpoint_sampling

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Output := ℝ × Plane

/-- Compact metric sets admit finite covers whose centers are separated by
at least the covering radius. -/
theorem finite_separated_cover {E : Type*} [MetricSpace E] {K : Set E}
    (hK : IsCompact K) {r : ℝ} (hr : 0 < r) :
    ∃ s : Finset E, (↑s : Set E) ⊆ K ∧
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → r ≤ dist x y) ∧
      ∀ x ∈ K, ∃ y ∈ s, dist x y ≤ r := by
  classical
  let ε : ℝ≥0 := ⟨r, hr.le⟩
  have hε : 0 < ε := hr
  obtain ⟨N, hNK, hNfin, hNcover⟩ :=
    Metric.exists_finite_isCover_of_isCompact (ε := ε / 2) (div_ne_zero (ne_of_gt hε) (by norm_num)) hK
  have hpack : Metric.packingNumber ε K ≠ ⊤ := by
    apply ne_of_lt
    calc
      Metric.packingNumber ε K = Metric.packingNumber (2 * (ε / 2)) K := by
        congr 1
        ring
      _ ≤ Metric.externalCoveringNumber (ε / 2) K :=
        Metric.packingNumber_two_mul_le_externalCoveringNumber _ _
      _ ≤ N.encard := hNcover.externalCoveringNumber_le_encard
      _ < ⊤ := hNfin.encard_lt_top
  let S := Metric.maximalSeparatedSet ε K
  have hSfin : S.Finite := by
    apply Set.encard_ne_top_iff.mp
    simpa only [S, Metric.encard_maximalSeparatedSet hpack] using hpack
  have hSK : S ⊆ K := Metric.maximalSeparatedSet_subset
  have hsep : Metric.IsSeparated ε S := Metric.isSeparated_maximalSeparatedSet
  have hcover : Metric.IsCover ε K S := Metric.isCover_maximalSeparatedSet hpack
  refine ⟨hSfin.toFinset, by simpa using hSK, ?_, ?_⟩
  · intro x hx y hy hxy
    have h := hsep (by simpa using hx) (by simpa using hy) hxy
    have hdist : ε < nndist x y := by
      simpa only [edist_nndist, ENNReal.coe_lt_coe] using h
    exact_mod_cast hdist.le
  · intro x hx
    obtain ⟨y, hy, hdist⟩ := hcover hx
    refine ⟨y, by simpa using hy, ?_⟩
    change edist x y ≤ (ε : ℝ≥0∞) at hdist
    have hdist' : nndist x y ≤ ε := by
      simpa only [edist_nndist, ENNReal.coe_le_coe] using hdist
    exact_mod_cast hdist'

/-- A compact strip supplies endpoint anchors with exactly the frozen
coordinate-block separation. -/
theorem endpoint_cover (S : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ s : Finset Output,
      (∀ q ∈ s, q.1 ∈ Icc (0 : ℝ) 1 ∧ ‖q.2‖ ≤ S) ∧
      (∀ q ∈ s, ∀ q' ∈ s, q ≠ q' →
        lam⁻¹ ≤ |q.1 - q'.1| ∨ lam⁻¹ ≤ ‖q.2 - q'.2‖) ∧
      ∀ q : Output, q.1 ∈ Icc (0 : ℝ) 1 → ‖q.2‖ ≤ S →
        ∃ a ∈ s, q ∈ closedBall a lam⁻¹ := by
  obtain ⟨s, hsub, hsep, hcover⟩ := finite_separated_cover
    ((isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).prod
      (isCompact_closedBall (0 : Plane) S)) (inv_pos.mpr hlam)
  refine ⟨s, ?_, ?_, ?_⟩
  · intro q hq
    simpa only [mem_prod, mem_closedBall, dist_zero_right] using hsub hq
  · intro q hq q' hq' hne
    have h := hsep q hq q' hq' hne
    change lam⁻¹ ≤ max (dist q.1 q'.1) (dist q.2 q'.2) at h
    rwa [le_max_iff, Real.dist_eq, dist_eq_norm] at h
  · intro q ht hx
    obtain ⟨a, ha, hdist⟩ := hcover q ⟨ht, by simpa using hx⟩
    exact ⟨a, ha, hdist⟩

/-- Output balls have the three-dimensional scaling required by sampling. -/
theorem volume_output_closedBall {lam : ℝ} (hlam : 0 < lam) (q : Output) :
    volume (closedBall q lam⁻¹) = ENNReal.ofReal (2 * Real.pi * lam ^ (-3 : ℝ)) := by
  rw [← closedBall_prod_same]
  change (volume.prod volume) (_ ×ˢ _) = _
  rw [Measure.prod_prod, Real.volume_closedBall, EuclideanSpace.volume_closedBall_fin_two,
    ← ENNReal.ofReal_pow (inv_nonneg.mpr hlam.le) 2,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ lam⁻¹ ^ 2),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * lam⁻¹)]
  congr 1
  rw [Real.rpow_neg hlam.le, Real.rpow_ofNat, ← inv_pow]
  ring

end Submission.Obl.br3_measurable_endpoint_sampling
