/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib
import Formal.Cl3SecondMoment.D_lattice_geom

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma zero_mem_interior_of_symmConvexBody {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : IsSymmConvexBody K) :
    (0 : Fin d → ℝ) ∈ interior K := by
  obtain ⟨x₀, hx₀⟩ := hK.interior_nonempty
  have hneg : -x₀ ∈ interior K := by
    rw [mem_interior] at hx₀ ⊢
    obtain ⟨U, hUK, hUopen, hx₀U⟩ := hx₀
    refine ⟨(fun x : Fin d → ℝ => -x) ⁻¹' U, ?_, hUopen.preimage continuous_neg, ?_⟩
    · intro y hy
      have : -y ∈ K := hUK hy
      simpa using hK.symm (-y) this
    · simpa using hx₀U
  have h0 : (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • (-x₀) ∈ interior K :=
    hK.convex.interior hx₀ hneg (by norm_num) (by norm_num) (by norm_num)
  simpa [smul_neg] using h0

private lemma exists_balls_of_symmConvexBody {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : IsSymmConvexBody K) :
    ∃ r R : ℝ, 0 < r ∧ 0 < R ∧
      Metric.closedBall (0 : Fin d → ℝ) r ⊆ K ∧ K ⊆ Metric.closedBall (0 : Fin d → ℝ) R := by
  have h0 : (0 : Fin d → ℝ) ∈ interior K := zero_mem_interior_of_symmConvexBody hK
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  obtain ⟨R₀, hR₀⟩ := hK.isCompact.isBounded.subset_closedBall (0 : Fin d → ℝ)
  refine ⟨r₀ / 2, max R₀ 1, by linarith, by positivity, ?_, ?_⟩
  · exact (Metric.closedBall_subset_ball (by linarith)).trans hball
  · exact hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))

private lemma absorbent_of_symmConvexBody {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : IsSymmConvexBody K) :
    Absorbent ℝ K :=
  absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp (zero_mem_interior_of_symmConvexBody hK))

private lemma gaugeNorm_nonneg {d : ℕ} {K : Set (Fin d → ℝ)} (x : Fin d → ℝ) :
    0 ≤ gaugeNorm K x :=
  gauge_nonneg x

private lemma gaugeNorm_zero {d : ℕ} {K : Set (Fin d → ℝ)} :
    gaugeNorm K 0 = 0 :=
  gauge_zero

private lemma gaugeNorm_neg {d : ℕ} {K : Set (Fin d → ℝ)} (hK : IsSymmConvexBody K)
    (x : Fin d → ℝ) :
    gaugeNorm K (-x) = gaugeNorm K x := by
  unfold gaugeNorm gauge
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_smul_set]
  constructor
  · rintro ⟨hr, y, hy, hyx⟩
    refine ⟨hr, -y, hK.symm y hy, ?_⟩
    rw [smul_neg, hyx, neg_neg]
  · rintro ⟨hr, y, hy, hyx⟩
    refine ⟨hr, -y, hK.symm y hy, ?_⟩
    rw [smul_neg, hyx]

private lemma gaugeNorm_smul {d : ℕ} {K : Set (Fin d → ℝ)} (hK : IsSymmConvexBody K)
    (c : ℝ) (x : Fin d → ℝ) :
    gaugeNorm K (c • x) = |c| * gaugeNorm K x := by
  by_cases hc : 0 ≤ c
  · rw [abs_of_nonneg hc]
    exact gauge_smul_of_nonneg hc x
  · push Not at hc
    have hc' : 0 ≤ -c := by linarith
    rw [abs_of_neg hc]
    have h1 : c • x = (-c) • (-x) := by simp [neg_smul, smul_neg]
    rw [h1]
    change gauge K ((-c) • (-x)) = (-c) * gaugeNorm K x
    rw [gauge_smul_of_nonneg hc' (-x)]
    exact congrArg ((-c) * ·) (gaugeNorm_neg hK x)

private lemma gaugeNorm_add_le {d : ℕ} {K : Set (Fin d → ℝ)} (hK : IsSymmConvexBody K)
    (x y : Fin d → ℝ) :
    gaugeNorm K (x + y) ≤ gaugeNorm K x + gaugeNorm K y :=
  gauge_add_le hK.convex (absorbent_of_symmConvexBody hK) x y

private lemma gaugeNorm_le_of_mem_smul {d : ℕ} {K : Set (Fin d → ℝ)}
    {r : ℝ} (hr : 0 < r) {x : Fin d → ℝ} (hx : x ∈ (fun y : Fin d → ℝ => r • y) '' K) :
    gaugeNorm K x ≤ r := by
  unfold gaugeNorm gauge
  apply csInf_le
  · exact ⟨0, fun t ht => le_of_lt ht.1⟩
  · exact ⟨hr, hx⟩

private lemma gauge_set_nonempty {d : ℕ} {K : Set (Fin d → ℝ)}
    {r : ℝ} (hr : 0 < r) (hrK : Metric.closedBall (0 : Fin d → ℝ) r ⊆ K) (x : Fin d → ℝ) :
    { t : ℝ | 0 < t ∧ x ∈ (fun y : Fin d → ℝ => t • y) '' K }.Nonempty := by
  let t : ℝ := (‖x‖ + 1) / r
  have ht : 0 < t := by positivity
  refine ⟨t, ht, t⁻¹ • x, ?_, ?_⟩
  · apply hrK
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ht)]
    have h1 : t⁻¹ * ‖x‖ = r * (‖x‖ / (‖x‖ + 1)) := by
      simp only [t]
      field_simp
    rw [h1]
    have h2 : ‖x‖ / (‖x‖ + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    nlinarith
  · dsimp only
    exact smul_inv_smul₀ (ne_of_gt ht) x

private lemma mem_smul_of_gaugeNorm_lt {d : ℕ} {K : Set (Fin d → ℝ)} (hK : IsSymmConvexBody K)
    {r : ℝ} {x : Fin d → ℝ} (hx : gaugeNorm K x < r) :
    x ∈ (fun y : Fin d → ℝ => r • y) '' K := by
  have hr : 0 < r := lt_of_le_of_lt (gaugeNorm_nonneg x) hx
  obtain ⟨r₀, _, hr₀, _, hr₀K, _⟩ := exists_balls_of_symmConvexBody hK
  have hne := gauge_set_nonempty hr₀ hr₀K x
  have hlt : ∃ t ∈ { t : ℝ | 0 < t ∧ x ∈ (fun y : Fin d → ℝ => t • y) '' K }, t < r := by
    by_contra hcon
    have hge : r ≤ gaugeNorm K x := by
      unfold gaugeNorm gauge
      apply le_csInf hne
      rintro t ⟨ht, y, hyK, hxy⟩
      by_contra htr
      push_neg at htr
      exact hcon ⟨t, ⟨ht, y, hyK, hxy⟩, htr⟩
    linarith
  obtain ⟨t, ⟨ht, y, hyK, rfl⟩, htr⟩ := hlt
  have h0K : (0 : Fin d → ℝ) ∈ K := interior_subset (zero_mem_interior_of_symmConvexBody hK)
  have hcomb : (1 - t / r) • (0 : Fin d → ℝ) + (t / r) • y ∈ K := by
    apply hK.convex h0K hyK
    · have : t / r ≤ 1 := (div_le_one hr).mpr (le_of_lt htr)
      linarith
    · positivity
    · ring
  refine ⟨(t / r) • y, by simpa using hcomb, ?_⟩
  dsimp only
  rw [smul_smul, mul_div_cancel₀ _ (ne_of_gt hr)]

private lemma gaugeNorm_bounds_supNorm {d : ℕ} {K : Set (Fin d → ℝ)}
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hrK : Metric.closedBall (0 : Fin d → ℝ) r ⊆ K)
    (hKR : K ⊆ Metric.closedBall (0 : Fin d → ℝ) R) :
    ∀ x : Fin d → ℝ, (1 / R) * ‖x‖ ≤ gaugeNorm K x ∧ gaugeNorm K x ≤ (1 / r) * ‖x‖ := by
  intro x
  constructor
  · have hne := gauge_set_nonempty hr hrK x
    unfold gaugeNorm gauge
    apply le_csInf hne
    rintro t ⟨ht, y, hyK, rfl⟩
    have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hKR hyK
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    rw [one_div_mul_eq_div, div_le_iff₀ hR]
    nlinarith
  · by_cases hx : x = 0
    · subst hx
      simp [gaugeNorm_zero]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have ht : 0 < ‖x‖ / r := div_pos hnx hr
      have hmem : (r / ‖x‖) • x ∈ K := by
        apply hrK
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos hr hnx), div_mul_cancel₀ _ (ne_of_gt hnx)]
      have hsmul : x ∈ (fun y : Fin d → ℝ => (‖x‖ / r) • y) '' K := by
        refine ⟨(r / ‖x‖) • x, hmem, ?_⟩
        dsimp only
        rw [smul_smul, div_mul_div_cancel₀ (ne_of_gt hr), div_self (ne_of_gt hnx), one_smul]
      have := gaugeNorm_le_of_mem_smul ht hsmul
      linarith [show (1 / r) * ‖x‖ = ‖x‖ / r by ring]

private lemma supNorm_equiv_euclid {d : ℕ} (x : Fin d → ℝ) :
    ‖x‖ ≤ Real.sqrt (∑ i : Fin d, (x i) ^ 2) ∧
    Real.sqrt (∑ i : Fin d, (x i) ^ 2) ≤ Real.sqrt (d : ℝ) * ‖x‖ := by
  constructor
  · rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  · have hsum : ∑ i : Fin d, (x i) ^ 2 ≤ (d : ℝ) * ‖x‖ ^ 2 := by
      calc ∑ i : Fin d, (x i) ^ 2
          ≤ ∑ _i : Fin d, ‖x‖ ^ 2 := by
            apply Finset.sum_le_sum
            intro i _
            have hi : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
            rw [← sq_abs (x i)]
            exact pow_le_pow_left₀ (abs_nonneg _) hi 2
        _ = (d : ℝ) * ‖x‖ ^ 2 := by simp
    calc Real.sqrt (∑ i : Fin d, (x i) ^ 2)
        ≤ Real.sqrt ((d : ℝ) * ‖x‖ ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt (d : ℝ) * Real.sqrt (‖x‖ ^ 2) := Real.sqrt_mul (Nat.cast_nonneg d) _
      _ = Real.sqrt (d : ℝ) * ‖x‖ := by rw [Real.sqrt_sq (norm_nonneg x)]

private lemma tendsto_nat_add_one_div_add_two :
    Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1) / ((n : ℝ) + 2)) Filter.atTop (nhds (1 : ℝ)) := by
  have h1 : (fun n : ℕ => ((n : ℝ) + 1) / ((n : ℝ) + 2)) =
      (fun n : ℕ => (1 : ℝ) - 1 / (((n + 1 : ℕ) : ℝ) + 1)) := by
    ext n
    push_cast
    field_simp
    ring
  rw [h1]
  have h2 : Filter.Tendsto (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ) + 1)) Filter.atTop (nhds (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)
  have h3 := (tendsto_const_nhds (x := (1 : ℝ))).sub h2
  rwa [sub_zero] at h3

private lemma eq_setOf_gaugeNorm_le_one {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : IsSymmConvexBody K) :
    K = { x : Fin d → ℝ | gaugeNorm K x ≤ 1 } := by
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hx
    exact gaugeNorm_le_of_mem_smul zero_lt_one ⟨x, hx, one_smul ℝ x⟩
  · intro hx
    have hseq : ∀ n : ℕ, (((n : ℝ) + 1) / ((n : ℝ) + 2)) • x ∈ K := by
      intro n
      have hpos : 0 < ((n : ℝ) + 1) / ((n : ℝ) + 2) := by positivity
      have hlt1 : ((n : ℝ) + 1) / ((n : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      have hgn : gaugeNorm K ((((n : ℝ) + 1) / ((n : ℝ) + 2)) • x) < 1 := by
        rw [gaugeNorm_smul hK, abs_of_pos hpos]
        calc (((n : ℝ) + 1) / ((n : ℝ) + 2)) * gaugeNorm K x
            ≤ (((n : ℝ) + 1) / ((n : ℝ) + 2)) * 1 := by gcongr
          _ < 1 := by linarith
      obtain ⟨y, hyK, hy⟩ := mem_smul_of_gaugeNorm_lt hK hgn
      dsimp only at hy
      rw [one_smul] at hy
      exact hy ▸ hyK
    have htend : Filter.Tendsto (fun n : ℕ => (((n : ℝ) + 1) / ((n : ℝ) + 2)) • x)
        Filter.atTop (nhds x) := by
      simpa [one_smul] using tendsto_nat_add_one_div_add_two.smul_const x
    exact hK.isCompact.isClosed.mem_of_tendsto htend (Filter.Eventually.of_forall hseq)

private lemma mem_smul_iff_gaugeNorm_le {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : IsSymmConvexBody K) {r : ℝ} (hr : 0 < r) (x : Fin d → ℝ) :
    x ∈ (fun y : Fin d → ℝ => r • y) '' K ↔ gaugeNorm K x ≤ r := by
  constructor
  · exact gaugeNorm_le_of_mem_smul hr
  · intro hx
    have hmem : r⁻¹ • x ∈ K := by
      rw [eq_setOf_gaugeNorm_le_one hK, Set.mem_ofPred_eq, gaugeNorm_smul hK,
        abs_of_pos (inv_pos.mpr hr)]
      calc r⁻¹ * gaugeNorm K x ≤ r⁻¹ * r := by gcongr
        _ = 1 := inv_mul_cancel₀ (ne_of_gt hr)
    exact ⟨r⁻¹ • x, hmem, smul_inv_smul₀ (ne_of_gt hr) x⟩

private lemma continuous_gaugeNorm {d : ℕ} {K : Set (Fin d → ℝ)} (hK : IsSymmConvexBody K) :
    Continuous (gaugeNorm K) := by
  obtain ⟨r, R, hr, hR, hrK, hKR⟩ := exists_balls_of_symmConvexBody hK
  have hbd := gaugeNorm_bounds_supNorm hr hR hrK hKR
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨r * ε, mul_pos hr hε, fun y hy => ?_⟩
  rw [Real.dist_eq]
  have h1 : gaugeNorm K y - gaugeNorm K x ≤ gaugeNorm K (y - x) := by
    have := gaugeNorm_add_le hK x (y - x)
    rw [add_sub_cancel] at this
    linarith
  have h2 : gaugeNorm K x - gaugeNorm K y ≤ gaugeNorm K (x - y) := by
    have := gaugeNorm_add_le hK y (x - y)
    rw [add_sub_cancel] at this
    linarith
  have h3 : gaugeNorm K (y - x) ≤ (1 / r) * dist y x := by
    simpa [dist_eq_norm] using (hbd (y - x)).2
  have h4 : gaugeNorm K (x - y) ≤ (1 / r) * dist y x := by
    rw [dist_comm]
    simpa [dist_eq_norm] using (hbd (x - y)).2
  have habs : |gaugeNorm K y - gaugeNorm K x| ≤ (1 / r) * dist y x := by
    rw [abs_le]
    constructor <;> linarith
  calc |gaugeNorm K y - gaugeNorm K x|
      ≤ (1 / r) * dist y x := habs
    _ < (1 / r) * (r * ε) := by gcongr
    _ = ε := by field_simp

private lemma setOf_gaugeNorm_lt_one_eq_interior {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : IsSymmConvexBody K) :
    { x : Fin d → ℝ | gaugeNorm K x < 1 } = interior K := by
  apply Set.Subset.antisymm
  · apply interior_maximal
    · intro x hx
      rw [eq_setOf_gaugeNorm_le_one hK]
      exact le_of_lt (show gaugeNorm K x < 1 from hx)
    · exact isOpen_lt (continuous_gaugeNorm hK) continuous_const
  · intro x hx
    have hcont : Continuous (fun t : ℝ => t • x) := continuous_id.smul continuous_const
    have hopen : IsOpen ((fun t : ℝ => t • x) ⁻¹' interior K) := isOpen_interior.preimage hcont
    have h1mem : (1 : ℝ) ∈ (fun t : ℝ => t • x) ⁻¹' interior K := by simpa using hx
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen 1 h1mem
    have ht_mem : (1 + δ / 2) • x ∈ interior K := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq]
      simp [abs_of_pos (half_pos hδ), hδ]
    have htK : (1 + δ / 2) • x ∈ K := interior_subset ht_mem
    rw [eq_setOf_gaugeNorm_le_one hK, Set.mem_ofPred_eq, gaugeNorm_smul hK,
      abs_of_pos (by linarith)] at htK
    have hpos : 0 < 1 + δ / 2 := by linarith
    have hlt : gaugeNorm K x ≤ 1 / (1 + δ / 2) := by
      rw [le_div_iff₀ hpos]
      linarith
    have hlt2 : 1 / (1 + δ / 2) < 1 := by
      rw [div_lt_one hpos]
      linarith
    exact lt_of_le_of_lt hlt hlt2

open scoped Pointwise in
private lemma volume_gaugeNorm_lt_one_eq_volume {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : IsSymmConvexBody K) :
    MeasureTheory.volume { x : Fin d → ℝ | gaugeNorm K x < 1 } = MeasureTheory.volume K ∧
    0 < MeasureTheory.volume K ∧ MeasureTheory.volume K < ⊤ := by
  have hlt_top : MeasureTheory.volume K < ⊤ := hK.isCompact.measure_lt_top
  have hpos_int : 0 < MeasureTheory.volume (interior K) :=
    isOpen_interior.measure_pos MeasureTheory.volume hK.interior_nonempty
  have hpos : 0 < MeasureTheory.volume K :=
    lt_of_lt_of_le hpos_int (MeasureTheory.measure_mono interior_subset)
  have hle : MeasureTheory.volume { x : Fin d → ℝ | gaugeNorm K x < 1 } ≤ MeasureTheory.volume K := by
    rw [setOf_gaugeNorm_lt_one_eq_interior hK]
    exact MeasureTheory.measure_mono interior_subset
  have hge : MeasureTheory.volume K ≤ MeasureTheory.volume { x : Fin d → ℝ | gaugeNorm K x < 1 } := by
    have hstep : ∀ n : ℕ,
        ENNReal.ofReal ((((n : ℝ) + 1) / ((n : ℝ) + 2)) ^ d) * MeasureTheory.volume K ≤
        MeasureTheory.volume { x : Fin d → ℝ | gaugeNorm K x < 1 } := by
      intro n
      set t : ℝ := ((n : ℝ) + 1) / ((n : ℝ) + 2)
      have ht_pos : 0 < t := by positivity
      have ht_lt : t < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      have hsub : t • K ⊆ { x : Fin d → ℝ | gaugeNorm K x < 1 } := by
        rintro _ ⟨x, hxK, rfl⟩
        rw [Set.mem_ofPred_eq, gaugeNorm_smul hK, abs_of_pos ht_pos]
        have hx1 : gaugeNorm K x ≤ 1 := by
          rw [eq_setOf_gaugeNorm_le_one hK] at hxK
          exact hxK
        calc t * gaugeNorm K x ≤ t * 1 := by gcongr
          _ < 1 := by linarith
      have hvol_smul : MeasureTheory.volume (t • K) =
          ENNReal.ofReal |t ^ Module.finrank ℝ (Fin d → ℝ)| * MeasureTheory.volume K :=
        MeasureTheory.Measure.addHaar_smul MeasureTheory.volume t K
      rw [Module.finrank_fin_fun ℝ, abs_of_pos (pow_pos ht_pos d)] at hvol_smul
      calc ENNReal.ofReal (t ^ d) * MeasureTheory.volume K
          = MeasureTheory.volume (t • K) := hvol_smul.symm
        _ ≤ MeasureTheory.volume { x : Fin d → ℝ | gaugeNorm K x < 1 } :=
            MeasureTheory.measure_mono hsub
    have htend_pow : Filter.Tendsto (fun n : ℕ => (((n : ℝ) + 1) / ((n : ℝ) + 2)) ^ d)
        Filter.atTop (nhds (1 : ℝ)) := by
      simpa using tendsto_nat_add_one_div_add_two.pow d
    have htend_enn : Filter.Tendsto
        (fun n : ℕ => ENNReal.ofReal ((((n : ℝ) + 1) / ((n : ℝ) + 2)) ^ d) * MeasureTheory.volume K)
        Filter.atTop (nhds (MeasureTheory.volume K)) := by
      have h1 : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal ((((n : ℝ) + 1) / ((n : ℝ) + 2)) ^ d))
          Filter.atTop (nhds (ENNReal.ofReal 1)) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_pow
      rw [ENNReal.ofReal_one] at h1
      simpa using ENNReal.Tendsto.mul_const h1 (Or.inr (ne_of_lt hlt_top))
    exact le_of_tendsto htend_enn (Filter.Eventually.of_forall hstep)
  exact ⟨le_antisymm hle hge, hpos, hlt_top⟩

private lemma exists_pos_dist_of_discrete {d : ℕ}
    (L : Submodule ℤ (Fin d → ℝ)) [DiscreteTopology L] :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ L, ∀ y ∈ L, dist x y < δ → x = y := by
  have hopen0 : IsOpen ({(0 : L)} : Set L) := isOpen_discrete _
  rw [isOpen_induced_iff] at hopen0
  obtain ⟨U, hUopen, hU0⟩ := hopen0
  have h0U : (0 : Fin d → ℝ) ∈ U := by
    have : (0 : L) ∈ ((↑) : L → (Fin d → ℝ)) ⁻¹' U := by
      rw [hU0]; exact Set.mem_singleton _
    exact this
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hUopen 0 h0U
  refine ⟨δ, hδ, fun x hx y hy hxy => ?_⟩
  have hdiff : x - y ∈ L := L.sub_mem hx hy
  have hmemU : x - y ∈ U := by
    apply hball
    simpa [Metric.mem_ball, dist_eq_norm] using hxy
  have hmem0 : (⟨x - y, hdiff⟩ : L) ∈ ({(0 : L)} : Set L) := by
    rw [← hU0]; exact hmemU
  have : x - y = 0 := congrArg Subtype.val (Set.mem_singleton_iff.mp hmem0)
  exact sub_eq_zero.mp this

private lemma discrete_submodule_inter_compact_finite {d : ℕ}
    (L : Submodule ℤ (Fin d → ℝ)) [DiscreteTopology L]
    {C : Set (Fin d → ℝ)} (hC : IsCompact C) :
    ((L : Set (Fin d → ℝ)) ∩ C).Finite := by
  obtain ⟨δ, hδ, hsep⟩ := exists_pos_dist_of_discrete L
  have htb := hC.totallyBounded
  obtain ⟨t, ht_fin, hcover⟩ := Metric.totallyBounded_iff.mp htb (δ / 2) (half_pos hδ)
  have hsub : (L : Set (Fin d → ℝ)) ∩ C ⊆ ⋃ z ∈ t, ((L : Set (Fin d → ℝ)) ∩ Metric.ball z (δ / 2)) := by
    intro x ⟨hxL, hxC⟩
    have hxU := hcover hxC
    rw [Set.mem_iUnion₂] at hxU ⊢
    obtain ⟨z, hzt, hxz⟩ := hxU
    exact ⟨z, hzt, hxL, hxz⟩
  apply Set.Finite.subset _ hsub
  apply ht_fin.biUnion
  intro z _
  apply Set.Subsingleton.finite
  intro x ⟨hxL, hxB⟩ y ⟨hyL, hyB⟩
  apply hsep x hxL y hyL
  calc dist x y ≤ dist x z + dist z y := dist_triangle x z y
    _ = dist x z + dist y z := by rw [dist_comm z y]
    _ < δ / 2 + δ / 2 := add_lt_add (Metric.mem_ball.mp hxB) (Metric.mem_ball.mp hyB)
    _ = δ := add_halves δ

private lemma exists_greedy_min_family {d : ℕ}
    (Λ : Submodule ℤ (Fin d → ℝ)) (K : Set (Fin d → ℝ))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] (hK : IsSymmConvexBody K) :
    ∀ k : ℕ, k ≤ d →
      ∃ b : Fin k → (Fin d → ℝ),
        LinearIndependent ℝ b ∧
        (∀ i : Fin k, b i ∈ Λ) ∧
        (∀ i : Fin k, ∀ x ∈ Λ,
          x ∉ Submodule.span ℝ (Set.range (fun j : Fin (i : ℕ) => b ⟨j.1, lt_trans j.2 i.2⟩)) →
          gaugeNorm K (b i) ≤ gaugeNorm K x) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨Fin.elim0, linearIndependent_empty_type, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ k ih =>
    intro hk
    obtain ⟨b, hb_li, hb_mem, hb_min⟩ := ih (Nat.le_of_succ_le hk)
    let V : Submodule ℝ (Fin d → ℝ) := Submodule.span ℝ (Set.range b)
    have hfinV : Module.finrank ℝ V = k := by
      rw [finrank_span_eq_card hb_li, Fintype.card_fin]
    have hV_ne_top : V ≠ ⊤ := by
      intro htop
      have h1 : Module.finrank ℝ V = d := by
        rw [htop, finrank_top, Module.finrank_fin_fun ℝ]
      omega
    have hex_out : ∃ v₀ ∈ Λ, v₀ ∉ V := by
      by_contra h
      push Not at h
      have htop : (⊤ : Submodule ℝ (Fin d → ℝ)) ≤ V := by
        rw [← IsZLattice.span_top (K := ℝ) (L := Λ)]
        exact Submodule.span_le.mpr (fun x hx => h x hx)
      exact hV_ne_top (top_le_iff.mp htop)
    obtain ⟨v₀, hv₀_mem, hv₀_notV⟩ := hex_out
    let M : ℝ := gaugeNorm K v₀ + 1
    have hM_pos : 0 < M := by linarith [gaugeNorm_nonneg (K := K) v₀]
    let C : Set (Fin d → ℝ) := (fun y : Fin d → ℝ => M • y) '' K
    have hC_compact : IsCompact C := hK.isCompact.image (continuous_const_smul M)
    have hS_fin : ((Λ : Set (Fin d → ℝ)) ∩ C).Finite :=
      discrete_submodule_inter_compact_finite Λ hC_compact
    let T : Set (Fin d → ℝ) := ((Λ : Set (Fin d → ℝ)) ∩ C) \ (V : Set (Fin d → ℝ))
    have hT_fin : T.Finite := hS_fin.subset Set.sdiff_subset
    have hT_nonempty : T.Nonempty := by
      refine ⟨v₀, ⟨hv₀_mem, ?_⟩, hv₀_notV⟩
      rw [mem_smul_iff_gaugeNorm_le hK hM_pos]
      linarith
    obtain ⟨v, hvT_fs, hv_min⟩ :=
      Finset.exists_min_image (Set.Finite.toFinset hT_fin) (gaugeNorm K)
        (by
          obtain ⟨x, hx⟩ := hT_nonempty
          exact ⟨x, (Set.Finite.mem_toFinset hT_fin).mpr hx⟩)
    have hvT : v ∈ T := (Set.Finite.mem_toFinset hT_fin).mp hvT_fs
    have hv_mem : v ∈ Λ := hvT.1.1
    have hv_C : v ∈ C := hvT.1.2
    have hv_notV : v ∉ V := hvT.2
    have hv_le_M : gaugeNorm K v ≤ M := (mem_smul_iff_gaugeNorm_le hK hM_pos v).mp hv_C
    have hv_min_all : ∀ x ∈ Λ, x ∉ V → gaugeNorm K v ≤ gaugeNorm K x := by
      intro x hxΛ hxV
      by_cases hxM : gaugeNorm K x ≤ M
      · apply hv_min x
        rw [Set.Finite.mem_toFinset]
        exact ⟨⟨hxΛ, (mem_smul_iff_gaugeNorm_le hK hM_pos x).mpr hxM⟩, hxV⟩
      · push Not at hxM
        exact le_trans hv_le_M (le_of_lt hxM)
    let b' : Fin (k + 1) → (Fin d → ℝ) := Fin.snoc b v
    refine ⟨b', ?_, ?_, ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro g hg
      rw [Fin.sum_univ_castSucc] at hg
      have hlast : g (Fin.last k) = 0 := by
        by_contra hne
        have hv_eq : v = (-(g (Fin.last k))⁻¹) • ∑ i : Fin k, g i.castSucc • b i := by
          have h1 : g (Fin.last k) • v = -(∑ i : Fin k, g i.castSucc • b i) := by
            have : ∑ i : Fin k, g i.castSucc • b' i.castSucc + g (Fin.last k) • b' (Fin.last k) = 0 := hg
            simp only [b', Fin.snoc_castSucc, Fin.snoc_last] at this
            exact eq_neg_of_add_eq_zero_right this
          calc v = (g (Fin.last k))⁻¹ • (g (Fin.last k) • v) := (inv_smul_smul₀ hne v).symm
            _ = (g (Fin.last k))⁻¹ • -(∑ i : Fin k, g i.castSucc • b i) := by rw [h1]
            _ = (-(g (Fin.last k))⁻¹) • ∑ i : Fin k, g i.castSucc • b i := by simp [smul_neg, neg_smul]
        apply hv_notV
        rw [hv_eq]
        apply Submodule.smul_mem
        apply Submodule.sum_mem
        intro i _
        apply Submodule.smul_mem
        exact Submodule.subset_span ⟨i, rfl⟩
      have hsum0 : ∑ i : Fin k, g i.castSucc • b i = 0 := by
        simp only [b', Fin.snoc_castSucc, Fin.snoc_last, hlast, zero_smul, add_zero] at hg
        exact hg
      have hprev : ∀ i : Fin k, g i.castSucc = 0 :=
        Fintype.linearIndependent_iff.mp hb_li (fun i => g i.castSucc) hsum0
      intro i
      refine Fin.lastCases hlast hprev i
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa [b'] using hv_mem
      · intro j
        simpa [b'] using hb_mem j
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · intro x hxΛ hxnot
        have hrange : Set.range (fun j : Fin ((Fin.last k : Fin (k + 1)) : ℕ) =>
            b' ⟨j.1, lt_trans j.2 (Fin.last k).2⟩) = Set.range b := by
          ext y
          simp only [Set.mem_range]
          constructor
          · rintro ⟨j, rfl⟩
            let j' : Fin k := ⟨j.1, j.2⟩
            refine ⟨j', ?_⟩
            have hidx : (⟨j.1, lt_trans j.2 (Fin.last k).2⟩ : Fin (k + 1)) = j'.castSucc := rfl
            rw [hidx]
            simp only [b', Fin.snoc_castSucc]
          · rintro ⟨j, rfl⟩
            let j' : Fin ((Fin.last k : Fin (k + 1)) : ℕ) := ⟨j.1, j.2⟩
            refine ⟨j', ?_⟩
            have hidx : (⟨j'.1, lt_trans j'.2 (Fin.last k).2⟩ : Fin (k + 1)) = j.castSucc := rfl
            rw [hidx]
            simp only [b', Fin.snoc_castSucc]
        rw [hrange] at hxnot
        simpa [b'] using hv_min_all x hxΛ hxnot
      · intro i₀ x hxΛ hxnot
        have hrange : Set.range (fun j : Fin ((i₀.castSucc : Fin (k + 1)) : ℕ) =>
            b' ⟨j.1, lt_trans j.2 i₀.castSucc.2⟩) =
            Set.range (fun j : Fin (i₀ : ℕ) => b ⟨j.1, lt_trans j.2 i₀.2⟩) := by
          ext y
          simp only [Set.mem_range]
          constructor
          · rintro ⟨j, rfl⟩
            let j' : Fin (i₀ : ℕ) := ⟨j.1, j.2⟩
            refine ⟨j', ?_⟩
            have hidx : (⟨j.1, lt_trans j.2 i₀.castSucc.2⟩ : Fin (k + 1)) =
                (⟨j'.1, lt_trans j'.2 i₀.2⟩ : Fin k).castSucc := rfl
            rw [hidx]
            simp only [b', Fin.snoc_castSucc]
          · rintro ⟨j, rfl⟩
            let j' : Fin ((i₀.castSucc : Fin (k + 1)) : ℕ) := ⟨j.1, j.2⟩
            refine ⟨j', ?_⟩
            have hidx : (⟨j'.1, lt_trans j'.2 i₀.castSucc.2⟩ : Fin (k + 1)) =
                (⟨j.1, lt_trans j.2 i₀.2⟩ : Fin k).castSucc := rfl
            rw [hidx]
            simp only [b', Fin.snoc_castSucc]
        rw [hrange] at hxnot
        simpa [b'] using hb_min i₀ x hxΛ hxnot

private lemma zsmul_eq_real_smul {d : ℕ} (k : ℤ) (x : Fin d → ℝ) :
    k • x = (k : ℝ) • x := by
  ext i
  simp only [Pi.smul_apply, zsmul_eq_mul, smul_eq_mul]

private lemma nsmul_eq_real_smul {d : ℕ} (n : ℕ) (x : Fin d → ℝ) :
    ((n : ℤ) • x : Fin d → ℝ) = (n : ℝ) • x := by
  rw [zsmul_eq_real_smul, Int.cast_natCast]

open scoped Pointwise in
private lemma exists_zbasis_of_isZLattice {d : ℕ}
    (Λ : Submodule ℤ (Fin d → ℝ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    ∃ b : Module.Basis (Fin d) ℝ (Fin d → ℝ),
      (∀ i : Fin d, b i ∈ Λ) ∧
      (∀ x ∈ Λ, ∃ c : Fin d → ℤ, x = ∑ i : Fin d, (c i : ℝ) • b i) := by
  have : Module.Free ℤ Λ := ZLattice.module_free ℝ Λ
  have : Module.Finite ℤ Λ := ZLattice.module_finite ℝ Λ
  let b0 := Module.Free.chooseBasis ℤ Λ
  let ι := Module.Free.ChooseBasisIndex ℤ Λ
  let : Fintype ι := Fintype.ofFinite ι
  let v : ι → (Fin d → ℝ) := fun i => (b0 i : Fin d → ℝ)
  have hspan_v : Submodule.span ℝ (Set.range v) = ⊤ := by
    rw [eq_top_iff, ← IsZLattice.span_top (K := ℝ) (L := Λ)]
    apply Submodule.span_le.mpr
    intro x hx
    have hsum : (⟨x, hx⟩ : Λ) = ∑ i : ι, (b0.repr ⟨x, hx⟩ i) • b0 i := (b0.sum_repr ⟨x, hx⟩).symm
    have hval := congrArg Subtype.val hsum
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, zsmul_eq_real_smul] at hval
    rw [hval]
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  have hcard_ge : d ≤ Fintype.card ι := by
    let e0 : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    let v0 : Fin (Fintype.card ι) → (Fin d → ℝ) := fun i => v (e0.symm i)
    let L0 : (Fin (Fintype.card ι) → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
      { toFun := fun c => ∑ i : Fin (Fintype.card ι), c i • v0 i
        map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r c => by simp [Finset.smul_sum, smul_smul] }
    have hL0_surj : Function.Surjective L0 := by
      intro y
      have hy : y ∈ Submodule.span ℝ (Set.range v0) := by
        have hrange : Set.range v0 = Set.range v := by
          ext x
          simp only [Set.mem_range, v0]
          exact ⟨fun ⟨i, hi⟩ => ⟨e0.symm i, hi⟩, fun ⟨i, hi⟩ => ⟨e0 i, by simpa using hi⟩⟩
        rw [hrange, hspan_v]
        trivial
      rw [Submodule.mem_span_range_iff_exists_fun] at hy
      exact hy
    have hL0_range : LinearMap.range L0 = ⊤ := LinearMap.range_eq_top.mpr hL0_surj
    have h1 := LinearMap.finrank_range_add_finrank_ker L0
    have h2 : Module.finrank ℝ (LinearMap.range L0) = d := by
      rw [hL0_range, finrank_top, Module.finrank_fin_fun ℝ]
    have h3 : Module.finrank ℝ (Fin (Fintype.card ι) → ℝ) = Fintype.card ι :=
      Module.finrank_fin_fun ℝ
    rw [h2, h3] at h1
    omega
  have hcard_le : Fintype.card ι ≤ d := by
    by_contra hgt
    push Not at hgt
    obtain ⟨δ, hδ, hsep⟩ := exists_pos_dist_of_discrete Λ
    let M : ℝ := ∑ i : ι, ‖v i‖
    have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun i _ => norm_nonneg _
    let B : Set (Fin d → ℝ) := Metric.ball (0 : Fin d → ℝ) (δ / 2)
    have hB_pos : 0 < MeasureTheory.volume B :=
      Metric.isOpen_ball.measure_pos MeasureTheory.volume ⟨0, Metric.mem_ball_self (half_pos hδ)⟩
    have hB_lt_top : MeasureTheory.volume B < ⊤ :=
      lt_of_le_of_lt (MeasureTheory.measure_mono Metric.ball_subset_closedBall)
        (isCompact_closedBall (0 : Fin d → ℝ) (δ / 2)).measure_lt_top
    let A : ℝ := 2 * M / δ + 1
    obtain ⟨N, hN⟩ := exists_nat_gt (A ^ d)
    let φ : (ι → Fin (N + 1)) → (Fin d → ℝ) := fun c => ∑ i : ι, ((c i : ℕ) : ℝ) • v i
    have hφ_mem : ∀ c : ι → Fin (N + 1), φ c ∈ Λ := by
      intro c
      apply Λ.sum_mem
      intro i _
      have : ((c i : ℕ) : ℝ) • v i = ((c i : ℕ) : ℤ) • (b0 i : Fin d → ℝ) :=
        (nsmul_eq_real_smul (c i : ℕ) (b0 i : Fin d → ℝ)).symm
      rw [this]
      exact Λ.smul_mem ((c i : ℕ) : ℤ) (b0 i).2
    have hφ_inj : Function.Injective φ := by
      intro c₁ c₂ hEq
      have hΛ : (∑ i : ι, ((c₁ i : ℕ) : ℤ) • b0 i : Λ) = ∑ i : ι, ((c₂ i : ℕ) : ℤ) • b0 i := by
        apply Subtype.ext
        have h1 : ((∑ i : ι, ((c₁ i : ℕ) : ℤ) • b0 i : Λ) : Fin d → ℝ) = φ c₁ := by
          simp only [φ, v, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, nsmul_eq_real_smul]
        have h2 : ((∑ i : ι, ((c₂ i : ℕ) : ℤ) • b0 i : Λ) : Fin d → ℝ) = φ c₂ := by
          simp only [φ, v, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, nsmul_eq_real_smul]
        rw [h1, h2, hEq]
      have hsub : ∑ i : ι, (((c₁ i : ℕ) : ℤ) - ((c₂ i : ℕ) : ℤ)) • b0 i = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib, hΛ, sub_self]
      have h0 := Fintype.linearIndependent_iff.mp b0.linearIndependent _ hsub
      funext i
      apply Fin.ext
      have hi := h0 i
      omega
    have hφ_norm : ∀ c : ι → Fin (N + 1), ‖φ c‖ ≤ (N : ℝ) * M := by
      intro c
      calc ‖∑ i : ι, ((c i : ℕ) : ℝ) • v i‖
          ≤ ∑ i : ι, ‖((c i : ℕ) : ℝ) • v i‖ := norm_sum_le _ _
        _ = ∑ i : ι, ((c i : ℕ) : ℝ) * ‖v i‖ := by
              congr 1; ext i; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        _ ≤ ∑ i : ι, (N : ℝ) * ‖v i‖ := by
              apply Finset.sum_le_sum
              intro i _
              gcongr
              exact_mod_cast Nat.le_of_lt_succ (c i).2
        _ = (N : ℝ) * M := by rw [← Finset.mul_sum]
    let S_N : Finset (Fin d → ℝ) := Finset.univ.image φ
    have hS_card : S_N.card = (N + 1) ^ Fintype.card ι := by
      rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin]
    have hdisj : (S_N : Set (Fin d → ℝ)).PairwiseDisjoint (fun x => Metric.ball x (δ / 2)) := by
      intro x hx y hy hxy
      rw [Function.onFun, Set.disjoint_left]
      intro z hzx hzy
      apply hxy
      have hxΛ : x ∈ Λ := by
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨c, _, rfl⟩
        exact hφ_mem c
      have hyΛ : y ∈ Λ := by
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨c, _, rfl⟩
        exact hφ_mem c
      apply hsep x hxΛ y hyΛ
      calc dist x y ≤ dist x z + dist z y := dist_triangle x z y
        _ = dist z x + dist z y := by rw [dist_comm x z]
        _ < δ / 2 + δ / 2 := add_lt_add (Metric.mem_ball.mp hzx) (Metric.mem_ball.mp hzy)
        _ = δ := add_halves δ
    have hball_vol : ∀ x : Fin d → ℝ,
        MeasureTheory.volume (Metric.ball x (δ / 2)) = MeasureTheory.volume B := by
      intro x
      have heq : Metric.ball x (δ / 2) = (fun y : Fin d → ℝ => (-x) + y) ⁻¹' B := by
        ext y
        simp only [B, Set.mem_preimage, Metric.mem_ball, dist_eq_norm, sub_zero]
        rw [add_comm, ← sub_eq_add_neg]
      rw [heq]
      exact MeasureTheory.measure_preimage_add MeasureTheory.volume (-x) B
    let t : ℝ := ((N : ℝ) * M + δ / 2) / (δ / 2)
    have ht_pos : 0 < t := by positivity
    have hunion_sub : (⋃ x ∈ S_N, Metric.ball x (δ / 2)) ⊆ t • B := by
      intro z hz
      rw [Set.mem_iUnion₂] at hz
      obtain ⟨x, hxS, hzx⟩ := hz
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hxS
      have hnormz : ‖z‖ < (N : ℝ) * M + δ / 2 := by
        calc ‖z‖ = dist z 0 := (dist_zero_right z).symm
          _ ≤ dist z (φ c) + dist (φ c) 0 := dist_triangle z (φ c) 0
          _ < δ / 2 + ‖φ c‖ := by rw [dist_zero_right]; linarith [Metric.mem_ball.mp hzx]
          _ ≤ δ / 2 + (N : ℝ) * M := by linarith [hφ_norm c]
          _ = (N : ℝ) * M + δ / 2 := add_comm _ _
      refine ⟨t⁻¹ • z, ?_, smul_inv_smul₀ (ne_of_gt ht_pos) z⟩
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr ht_pos)]
      have h1 : t * (δ / 2) = (N : ℝ) * M + δ / 2 := div_mul_cancel₀ _ (ne_of_gt (half_pos hδ))
      calc t⁻¹ * ‖z‖ < t⁻¹ * (t * (δ / 2)) := by gcongr; linarith
        _ = δ / 2 := inv_mul_cancel_left₀ (ne_of_gt ht_pos) (δ / 2)
    have hvol_ineq : (S_N.card : ENNReal) * MeasureTheory.volume B ≤
        ENNReal.ofReal (t ^ d) * MeasureTheory.volume B := by
      have hvol_smul : MeasureTheory.volume (t • B) =
          ENNReal.ofReal |t ^ Module.finrank ℝ (Fin d → ℝ)| * MeasureTheory.volume B :=
        MeasureTheory.Measure.addHaar_smul MeasureTheory.volume t B
      rw [Module.finrank_fin_fun ℝ, abs_of_pos (pow_pos ht_pos d)] at hvol_smul
      calc (S_N.card : ENNReal) * MeasureTheory.volume B
          = ∑ x ∈ S_N, MeasureTheory.volume (Metric.ball x (δ / 2)) := by
              simp [hball_vol]
        _ = MeasureTheory.volume (⋃ x ∈ S_N, Metric.ball x (δ / 2)) :=
              (MeasureTheory.measure_biUnion_finset hdisj (fun _ _ => Metric.isOpen_ball.measurableSet)).symm
        _ ≤ MeasureTheory.volume (t • B) := MeasureTheory.measure_mono hunion_sub
        _ = ENNReal.ofReal (t ^ d) * MeasureTheory.volume B := hvol_smul
    have hcard_real : ((N : ℝ) + 1) ^ Fintype.card ι ≤ t ^ d := by
      let vB : ℝ := (MeasureTheory.volume B).toReal
      have hvB_pos : 0 < vB := ENNReal.toReal_pos (ne_of_gt hB_pos) (ne_of_lt hB_lt_top)
      have hvB_eq : MeasureTheory.volume B = ENNReal.ofReal vB :=
        (ENNReal.ofReal_toReal (ne_of_lt hB_lt_top)).symm
      rw [hvB_eq, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_mul (pow_nonneg (le_of_lt ht_pos) d),
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg (pow_nonneg (le_of_lt ht_pos) d) (le_of_lt hvB_pos))]
        at hvol_ineq
      have hcard_le_t : (S_N.card : ℝ) ≤ t ^ d := by nlinarith
      rw [hS_card] at hcard_le_t
      simpa using hcard_le_t
    have ht_le : t ≤ A * ((N : ℝ) + 1) := by
      have hteq : t = (2 * M / δ) * (N : ℝ) + 1 := by
        simp only [t]
        field_simp
      have hdiff : A * ((N : ℝ) + 1) - t = 2 * M / δ + (N : ℝ) := by
        rw [hteq]
        simp only [A]
        ring
      have hnonneg : 0 ≤ 2 * M / δ + (N : ℝ) := by positivity
      linarith
    have hpow_lt : t ^ d < ((N : ℝ) + 1) ^ Fintype.card ι := by
      calc t ^ d ≤ (A * ((N : ℝ) + 1)) ^ d := pow_le_pow_left₀ (le_of_lt ht_pos) ht_le d
        _ = A ^ d * ((N : ℝ) + 1) ^ d := mul_pow A ((N : ℝ) + 1) d
        _ < ((N : ℝ) + 1) * ((N : ℝ) + 1) ^ d := by
              have hltN : A ^ d < (N : ℝ) + 1 := by linarith
              have hposN : 0 < ((N : ℝ) + 1) ^ d := by positivity
              exact mul_lt_mul_of_pos_right hltN hposN
        _ = ((N : ℝ) + 1) ^ (d + 1) := by rw [pow_succ']
        _ ≤ ((N : ℝ) + 1) ^ Fintype.card ι := pow_le_pow_right₀ (by linarith) hgt
    linarith
  have hcard : Fintype.card ι = d := le_antisymm hcard_le hcard_ge
  let eIdx : ι ≃ Fin d := Fintype.equivFinOfCardEq hcard
  let bℤ : Module.Basis (Fin d) ℤ Λ := b0.reindex eIdx
  let v' : Fin d → (Fin d → ℝ) := fun i => (bℤ i : Fin d → ℝ)
  have hspan_v' : Submodule.span ℝ (Set.range v') = ⊤ := by
    have hrange : Set.range v' = Set.range v := by
      ext x
      simp only [Set.mem_range, v', v, bℤ, Module.Basis.reindex_apply]
      exact ⟨fun ⟨i, hi⟩ => ⟨eIdx.symm i, hi⟩, fun ⟨i, hi⟩ => ⟨eIdx i, by simpa using hi⟩⟩
    rw [hrange, hspan_v]
  let L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun c => ∑ i : Fin d, c i • v' i
      map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by simp [Finset.smul_sum, smul_smul] }
  have hL_surj : Function.Surjective L := by
    intro y
    have hy : y ∈ Submodule.span ℝ (Set.range v') := by rw [hspan_v']; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hy
    exact hy
  have hL_inj : Function.Injective L := LinearMap.injective_iff_surjective.mpr hL_surj
  have hv'_li : LinearIndependent ℝ v' := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hc0 : L c = L 0 := by
      simpa [L] using hc
    exact congrFun (hL_inj hc0) i
  let bℝ : Module.Basis (Fin d) ℝ (Fin d → ℝ) := Module.Basis.mk hv'_li (by rw [hspan_v'])
  have hb_eq : ∀ i : Fin d, bℝ i = (bℤ i : Fin d → ℝ) := fun i => Module.Basis.mk_apply hv'_li _ i
  refine ⟨bℝ, fun i => by rw [hb_eq]; exact (bℤ i).2, ?_⟩
  intro x hx
  refine ⟨fun i => bℤ.repr ⟨x, hx⟩ i, ?_⟩
  have hsum : (⟨x, hx⟩ : Λ) = ∑ i : Fin d, (bℤ.repr ⟨x, hx⟩ i) • bℤ i := (bℤ.sum_repr ⟨x, hx⟩).symm
  have hval := congrArg Subtype.val hsum
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, zsmul_eq_real_smul] at hval
  simp only [hb_eq]
  exact hval

private lemma dualLattice_isZLattice_and_discrete {d : ℕ}
    (Λ : Submodule ℤ (Fin d → ℝ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    DiscreteTopology (dualLattice Λ) ∧
    (∀ [DiscreteTopology (dualLattice Λ)], IsZLattice ℝ (dualLattice Λ)) ∧
    ∃ f : Module.Basis (Fin d) ℝ (Fin d → ℝ), ∀ i : Fin d, f i ∈ dualLattice Λ := by
  obtain ⟨b, hb_mem, hb_repr⟩ := exists_zbasis_of_isZLattice Λ
  let E : Matrix (Fin d) (Fin d) ℝ := (Pi.basisFun ℝ (Fin d)).toMatrix b
  let F : Matrix (Fin d) (Fin d) ℝ := b.toMatrix (Pi.basisFun ℝ (Fin d))
  have hFE : F * E = 1 := b.toMatrix_mul_toMatrix_flip (Pi.basisFun ℝ (Fin d))
  have hEF : E * F = 1 := (Pi.basisFun ℝ (Fin d)).toMatrix_mul_toMatrix_flip b
  have hE_apply : ∀ k j : Fin d, E k j = b j k := by
    intro k j
    simp [E, Module.Basis.toMatrix_apply]
  let fVec : Fin d → (Fin d → ℝ) := fun i k => F i k
  have hdot : ∀ i j : Fin d, dotProduct (fVec i) (b j) = if i = j then 1 else 0 := by
    intro i j
    calc dotProduct (fVec i) (b j)
        = ∑ k : Fin d, F i k * E k j := by simp [dotProduct, fVec, hE_apply]
      _ = (F * E) i j := Matrix.mul_apply.symm
      _ = (1 : Matrix (Fin d) (Fin d) ℝ) i j := by rw [hFE]
      _ = if i = j then 1 else 0 := Matrix.one_apply
  have hrecon : ∀ y : Fin d → ℝ, ∑ i : Fin d, (dotProduct y (b i)) • fVec i = y := by
    intro y
    ext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct, fVec]
    calc ∑ i : Fin d, (∑ l : Fin d, y l * b i l) * F i k
        = ∑ i : Fin d, ∑ l : Fin d, y l * (E l i * F i k) := by
            congr 1; ext i; rw [Finset.sum_mul]; congr 1; ext l; rw [hE_apply]; ring
      _ = ∑ l : Fin d, y l * ∑ i : Fin d, E l i * F i k := by
            rw [Finset.sum_comm]; congr 1; ext l; rw [Finset.mul_sum]
      _ = ∑ l : Fin d, y l * (E * F) l k := rfl
      _ = ∑ l : Fin d, y l * (1 : Matrix (Fin d) (Fin d) ℝ) l k := by rw [hEF]
      _ = y k := by simp [Matrix.one_apply]
  have hf_mem : ∀ i : Fin d, fVec i ∈ dualLattice Λ := by
    intro i x hx
    obtain ⟨c, rfl⟩ := hb_repr x hx
    refine ⟨c i, ?_⟩
    calc dotProduct (fVec i) (∑ j : Fin d, (c j : ℝ) • b j)
        = ∑ j : Fin d, (c j : ℝ) * dotProduct (fVec i) (b j) := by
            simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            congr 1; ext j; congr 1; ext k; ring
      _ = ∑ j : Fin d, (c j : ℝ) * (if i = j then 1 else 0) := by
            congr 1; ext j; rw [hdot]
      _ = (c i : ℝ) := by simp
  have hf_li : LinearIndependent ℝ fVec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h0 := congrArg (fun v => dotProduct v (b j)) hc
    rw [zero_dotProduct] at h0
    have h1 : dotProduct (∑ i : Fin d, c i • fVec i) (b j) = c j := by
      calc dotProduct (∑ i : Fin d, c i • fVec i) (b j)
          = ∑ i : Fin d, c i * dotProduct (fVec i) (b j) := by
              simp [dotProduct, Finset.sum_mul, Finset.mul_sum, mul_assoc]
              rw [Finset.sum_comm]
        _ = ∑ i : Fin d, c i * (if i = j then 1 else 0) := by
              congr 1; ext i; rw [hdot]
        _ = c j := by simp
    linarith
  have hf_span : Submodule.span ℝ (Set.range fVec) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    rw [← hrecon y]
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let fBasis : Module.Basis (Fin d) ℝ (Fin d → ℝ) := Module.Basis.mk hf_li (by rw [hf_span])
  have hfBasis_apply : ∀ i, fBasis i = fVec i := fun i => Module.Basis.mk_apply hf_li _ i
  have hdisc : DiscreteTopology (dualLattice Λ) := by
    let ψ : (Fin d → ℝ) → (Fin d → ℝ) := fun y i => dotProduct y (b i)
    have hψ_cont : Continuous ψ := by
      rw [continuous_pi_iff]
      intro i
      try exact continuous_finsetSum (fun k _ => (continuous_apply k).mul continuous_const)
      try exact continuous_finsetSum _ (fun k _ => (continuous_apply k).mul continuous_const)
      try exact continuous_finsetSum _ _ (fun k _ => (continuous_apply k).mul continuous_const)
      try fun_prop
    have hU_open : IsOpen (ψ ⁻¹' Metric.ball (0 : Fin d → ℝ) 1) :=
      Metric.isOpen_ball.preimage hψ_cont
    have hopen0 : IsOpen ({(0 : dualLattice Λ)} : Set (dualLattice Λ)) := by
      rw [isOpen_induced_iff]
      refine ⟨ψ ⁻¹' Metric.ball (0 : Fin d → ℝ) 1, hU_open, ?_⟩
      ext ⟨y, hy⟩
      simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, Set.mem_singleton_iff,
        Subtype.ext_iff, ZeroMemClass.coe_zero]
      constructor
      · intro hlt
        rw [← hrecon y]
        apply Finset.sum_eq_zero
        intro i _
        obtain ⟨k, hk⟩ := hy (b i) (hb_mem i)
        have hlt_i : |(k : ℝ)| < 1 := by
          have h1 : ‖ψ y i‖ < 1 := lt_of_le_of_lt (norm_le_pi_norm (ψ y) i) hlt
          simpa [ψ, hk, Real.norm_eq_abs] using h1
        have hk0 : k = 0 := by
          rw [abs_lt] at hlt_i
          have h2 : (-1 : ℤ) < k := by exact_mod_cast hlt_i.1
          have h3 : k < (1 : ℤ) := by exact_mod_cast hlt_i.2
          omega
        simp [hk, hk0]
      · intro hy0
        subst hy0
        have : ψ 0 = 0 := by ext i; simp [ψ]
        rw [this, norm_zero]
        exact zero_lt_one
    rw [discreteTopology_iff_isOpen_singleton]
    intro a
    have heq : ({a} : Set (dualLattice Λ)) = (fun x : dualLattice Λ => x - a) ⁻¹' {(0 : dualLattice Λ)} := by
      ext x
      simp [sub_eq_zero]
    rw [heq]
    exact hopen0.preimage (continuous_id.sub continuous_const)
  have hspan_dual : Submodule.span ℝ (dualLattice Λ : Set (Fin d → ℝ)) = ⊤ := by
    rw [eq_top_iff, ← hf_span]
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact hf_mem i
  refine ⟨hdisc, ?_, fBasis, fun i => by rw [hfBasis_apply]; exact hf_mem i⟩
  intro _
  exact ⟨hspan_dual⟩

theorem exists_basis_attaining_succMinima
    {d : ℕ} (Λ : Submodule ℤ (Fin d → ℝ)) (K : Set (Fin d → ℝ))
    (hd : 1 ≤ d) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (hK : IsSymmConvexBody K) :
    ((0 : Fin d → ℝ) ∈ interior K ∧
      ((∀ x : Fin d → ℝ, 0 ≤ gaugeNorm K x) ∧
       (∀ x : Fin d → ℝ, gaugeNorm K x = 0 ↔ x = 0) ∧
       (∀ (c : ℝ) (x : Fin d → ℝ), gaugeNorm K (c • x) = |c| * gaugeNorm K x) ∧
       (∀ x y : Fin d → ℝ, gaugeNorm K (x + y) ≤ gaugeNorm K x + gaugeNorm K y)) ∧
      (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : Fin d → ℝ,
        c * Real.sqrt (∑ i : Fin d, (x i) ^ 2) ≤ gaugeNorm K x ∧
        gaugeNorm K x ≤ C * Real.sqrt (∑ i : Fin d, (x i) ^ 2)) ∧
      K = { x : Fin d → ℝ | gaugeNorm K x ≤ 1 } ∧
      { x : Fin d → ℝ | gaugeNorm K x < 1 } = interior K ∧
      MeasureTheory.volume { x : Fin d → ℝ | gaugeNorm K x < 1 } = MeasureTheory.volume K ∧
      0 < MeasureTheory.volume K ∧ MeasureTheory.volume K < ⊤) ∧
    (0 < succMinima Λ K 1 ∧
      (∀ i j : ℕ, 1 ≤ i → i ≤ j → j ≤ d → succMinima Λ K i ≤ succMinima Λ K j) ∧
      ∃ b : Fin d → (Fin d → ℝ),
        LinearIndependent ℝ b ∧
        (∀ i : Fin d, b i ∈ Λ) ∧
        (∀ i : Fin d, gaugeNorm K (b i) = succMinima Λ K ((i : ℕ) + 1))) ∧
    (DiscreteTopology (dualLattice Λ) ∧
      (∀ [DiscreteTopology (dualLattice Λ)], IsZLattice ℝ (dualLattice Λ)) ∧
      0 < dualFirstMin Λ K ∧
      ∃ y : Fin d → ℝ, y ∈ dualLattice Λ ∧ y ≠ 0 ∧ dualNorm K y = dualFirstMin Λ K) := by
  obtain ⟨r, R, hr, hR, hrK, hKR⟩ := exists_balls_of_symmConvexBody hK
  have hbd := gaugeNorm_bounds_supNorm hr hR hrK hKR
  have hgn_zero_iff : ∀ x : Fin d → ℝ, gaugeNorm K x = 0 ↔ x = 0 := by
    intro x
    constructor
    · intro hx
      have h1 : (1 / R) * ‖x‖ ≤ 0 := by linarith [(hbd x).1]
      have h2 : ‖x‖ ≤ 0 := by nlinarith [one_div_pos.mpr hR]
      exact norm_eq_zero.mp (le_antisymm h2 (norm_nonneg x))
    · intro hx
      subst hx
      exact gaugeNorm_zero
  -- Part 1
  have hpart1 :
      (0 : Fin d → ℝ) ∈ interior K ∧
      ((∀ x : Fin d → ℝ, 0 ≤ gaugeNorm K x) ∧
       (∀ x : Fin d → ℝ, gaugeNorm K x = 0 ↔ x = 0) ∧
       (∀ (c : ℝ) (x : Fin d → ℝ), gaugeNorm K (c • x) = |c| * gaugeNorm K x) ∧
       (∀ x y : Fin d → ℝ, gaugeNorm K (x + y) ≤ gaugeNorm K x + gaugeNorm K y)) ∧
      (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : Fin d → ℝ,
        c * Real.sqrt (∑ i : Fin d, (x i) ^ 2) ≤ gaugeNorm K x ∧
        gaugeNorm K x ≤ C * Real.sqrt (∑ i : Fin d, (x i) ^ 2)) ∧
      K = { x : Fin d → ℝ | gaugeNorm K x ≤ 1 } ∧
      { x : Fin d → ℝ | gaugeNorm K x < 1 } = interior K ∧
      MeasureTheory.volume { x : Fin d → ℝ | gaugeNorm K x < 1 } = MeasureTheory.volume K ∧
      0 < MeasureTheory.volume K ∧ MeasureTheory.volume K < ⊤ := by
    have hvol := volume_gaugeNorm_lt_one_eq_volume hK
    refine ⟨zero_mem_interior_of_symmConvexBody hK,
      ⟨gaugeNorm_nonneg, hgn_zero_iff, gaugeNorm_smul hK, gaugeNorm_add_le hK⟩,
      ?_, eq_setOf_gaugeNorm_le_one hK, setOf_gaugeNorm_lt_one_eq_interior hK,
      hvol.1, hvol.2.1, hvol.2.2⟩
    have hsd : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd)
    refine ⟨1 / (R * Real.sqrt (d : ℝ)), 1 / r, by positivity, by positivity, fun x => ?_⟩
    have heu := supNorm_equiv_euclid x
    constructor
    · calc 1 / (R * Real.sqrt (d : ℝ)) * Real.sqrt (∑ i : Fin d, (x i) ^ 2)
          ≤ 1 / (R * Real.sqrt (d : ℝ)) * (Real.sqrt (d : ℝ) * ‖x‖) := by gcongr; exact heu.2
        _ = (1 / R) * ‖x‖ := by field_simp
        _ ≤ gaugeNorm K x := (hbd x).1
    · calc gaugeNorm K x
          ≤ (1 / r) * ‖x‖ := (hbd x).2
        _ ≤ (1 / r) * Real.sqrt (∑ i : Fin d, (x i) ^ 2) := by gcongr; exact heu.1
  -- Part 2
  have hpart2 :
      0 < succMinima Λ K 1 ∧
      (∀ i j : ℕ, 1 ≤ i → i ≤ j → j ≤ d → succMinima Λ K i ≤ succMinima Λ K j) ∧
      ∃ b : Fin d → (Fin d → ℝ),
        LinearIndependent ℝ b ∧
        (∀ i : Fin d, b i ∈ Λ) ∧
        (∀ i : Fin d, gaugeNorm K (b i) = succMinima Λ K ((i : ℕ) + 1)) := by
    obtain ⟨b, hb_li, hb_mem, hb_min⟩ := exists_greedy_min_family Λ K hK d le_rfl
    have hb_mono : ∀ i j : Fin d, i ≤ j → gaugeNorm K (b i) ≤ gaugeNorm K (b j) := by
      intro i j hij
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · apply hb_min i (b j) (hb_mem j)
        intro hmem
        rw [Submodule.mem_span_range_iff_exists_fun] at hmem
        obtain ⟨c, hc⟩ := hmem
        let f : Fin d → ℝ := fun t => if h : t.1 < i.1 then c ⟨t.1, h⟩ else 0
        let g : Fin d → ℝ := fun t => f t - if t = j then 1 else 0
        have hsum_f : ∑ t : Fin d, f t • b t = ∑ s : Fin i.1, c s • b ⟨s.1, lt_trans s.2 i.2⟩ := by
          rw [← Finset.sum_subset
            (Finset.subset_univ (Finset.univ.image (fun s : Fin i.1 => (⟨s.1, lt_trans s.2 i.2⟩ : Fin d))))]
          · rw [Finset.sum_image]
            · apply Finset.sum_congr rfl
              intro s _
              simp only [f, dif_pos s.2]
            · intro s₁ _ s₂ _ h
              exact Fin.ext (congrArg (Fin.val : Fin d → ℕ) h)
          · intro t _ ht
            have hnot : ¬ t.1 < i.1 := by
              intro hlt_ti
              apply ht
              exact Finset.mem_image.mpr ⟨⟨t.1, hlt_ti⟩, Finset.mem_univ _, Fin.ext rfl⟩
            simp only [f, dif_neg hnot, zero_smul]
        have hsum_j : ∑ t : Fin d, (if t = j then (1 : ℝ) else 0) • b t = b j := by
          simp [ite_smul]
        have hsum : ∑ t : Fin d, g t • b t = 0 := by
          simp only [g, sub_smul, Finset.sum_sub_distrib, hsum_f, hsum_j, hc, sub_self]
        have hg0 := Fintype.linearIndependent_iff.mp hb_li g hsum j
        have hjnot : ¬ j.1 < i.1 := not_lt.mpr (Fin.le_def.mp (le_of_lt hlt))
        have hfj : f j = 0 := dif_neg hjnot
        have hgj : g j = -1 := by
          change f j - (if j = j then 1 else 0) = -1
          rw [hfj, if_pos rfl]
          norm_num
        rw [hgj] at hg0
        norm_num at hg0
    have hb_eq_succ : ∀ i : Fin d, gaugeNorm K (b i) = succMinima Λ K ((i : ℕ) + 1) := by
      intro i
      set r_i : ℝ := gaugeNorm K (b i)
      have hbi_ne : b i ≠ 0 := hb_li.ne_zero i
      have hri_pos : 0 < r_i := lt_of_le_of_ne (gaugeNorm_nonneg (b i)) (Ne.symm (mt (hgn_zero_iff (b i)).mp hbi_ne))
      let A : Set ℝ := { t : ℝ | 0 < t ∧ (i : ℕ) + 1 ≤ Module.finrank ℝ
        (Submodule.span ℝ ((Λ : Set (Fin d → ℝ)) ∩ ((fun x : Fin d → ℝ => t • x) '' K))) }
      have hri_mem : r_i ∈ A := by
        refine ⟨hri_pos, ?_⟩
        let b_sub : Fin ((i : ℕ) + 1) → (Fin d → ℝ) := fun s => b ⟨s.1, Nat.lt_of_lt_of_le s.2 i.2⟩
        have hb_sub_li : LinearIndependent ℝ b_sub := by
          have hinj : Function.Injective (fun s : Fin ((i : ℕ) + 1) => (⟨s.1, Nat.lt_of_lt_of_le s.2 i.2⟩ : Fin d)) := by
            intro s₁ s₂ h
            exact Fin.ext (congrArg (Fin.val : Fin d → ℕ) h)
          exact hb_li.comp _ hinj
        have hsub : Submodule.span ℝ (Set.range b_sub) ≤
            Submodule.span ℝ ((Λ : Set (Fin d → ℝ)) ∩ ((fun x : Fin d → ℝ => r_i • x) '' K)) := by
          apply Submodule.span_mono
          rintro _ ⟨s, rfl⟩
          refine ⟨hb_mem _, ?_⟩
          rw [mem_smul_iff_gaugeNorm_le hK hri_pos]
          exact hb_mono ⟨s.1, Nat.lt_of_lt_of_le s.2 i.2⟩ i (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp s.2))
        calc (i : ℕ) + 1 = Fintype.card (Fin ((i : ℕ) + 1)) := (Fintype.card_fin _).symm
          _ = Module.finrank ℝ (Submodule.span ℝ (Set.range b_sub)) := (finrank_span_eq_card hb_sub_li).symm
          _ ≤ Module.finrank ℝ (Submodule.span ℝ ((Λ : Set (Fin d → ℝ)) ∩ ((fun x : Fin d → ℝ => r_i • x) '' K))) :=
              Submodule.finrank_mono hsub
      have hri_lb : ∀ t ∈ A, r_i ≤ t := by
        rintro t ⟨ht_pos, ht_rank⟩
        let V_i : Submodule ℝ (Fin d → ℝ) :=
          Submodule.span ℝ (Set.range (fun j : Fin (i : ℕ) => b ⟨j.1, lt_trans j.2 i.2⟩))
        have hli_i : LinearIndependent ℝ (fun j : Fin (i : ℕ) => b ⟨j.1, lt_trans j.2 i.2⟩) := by
          have hinj : Function.Injective (fun j : Fin (i : ℕ) => (⟨j.1, lt_trans j.2 i.2⟩ : Fin d)) := by
            intro s₁ s₂ h; exact Fin.ext (congrArg (Fin.val : Fin d → ℕ) h)
          exact hb_li.comp _ hinj
        have hfin_Vi : Module.finrank ℝ V_i = (i : ℕ) := by
          rw [finrank_span_eq_card hli_i, Fintype.card_fin]
        have hex : ∃ x ∈ (Λ : Set (Fin d → ℝ)) ∩ ((fun y : Fin d → ℝ => t • y) '' K), x ∉ V_i := by
          by_contra h
          push Not at h
          have hle : Submodule.span ℝ ((Λ : Set (Fin d → ℝ)) ∩ ((fun y : Fin d → ℝ => t • y) '' K)) ≤ V_i :=
            Submodule.span_le.mpr h
          have := Submodule.finrank_mono hle
          omega
        obtain ⟨x, ⟨hxΛ, hxK⟩, hxnot⟩ := hex
        exact le_trans (hb_min i x hxΛ hxnot) ((mem_smul_iff_gaugeNorm_le hK ht_pos x).mp hxK)
      exact (IsLeast.csInf_eq ⟨hri_mem, hri_lb⟩).symm
    refine ⟨?_, ?_, b, hb_li, hb_mem, hb_eq_succ⟩
    · have h0 : gaugeNorm K (b ⟨0, hd⟩) = succMinima Λ K 1 := hb_eq_succ ⟨0, hd⟩
      rw [← h0]
      exact lt_of_le_of_ne (gaugeNorm_nonneg _) (Ne.symm (mt (hgn_zero_iff _).mp (hb_li.ne_zero ⟨0, hd⟩)))
    · intro i j hi hij hjd
      have hi' : i - 1 < d := by omega
      have hj' : j - 1 < d := by omega
      have h1 : (⟨i - 1, hi'⟩ : Fin d).1 + 1 = i := by simp; omega
      have h2 : (⟨j - 1, hj'⟩ : Fin d).1 + 1 = j := by simp; omega
      rw [← h1, ← h2, ← hb_eq_succ ⟨i - 1, hi'⟩, ← hb_eq_succ ⟨j - 1, hj'⟩]
      exact hb_mono ⟨i - 1, hi'⟩ ⟨j - 1, hj'⟩ (Fin.mk_le_mk.mpr (by omega))
  -- Part 3
  have hpart3 :
      DiscreteTopology (dualLattice Λ) ∧
      (∀ [DiscreteTopology (dualLattice Λ)], IsZLattice ℝ (dualLattice Λ)) ∧
      0 < dualFirstMin Λ K ∧
      ∃ y : Fin d → ℝ, y ∈ dualLattice Λ ∧ y ≠ 0 ∧ dualNorm K y = dualFirstMin Λ K := by
    obtain ⟨hdisc_dual, hzl_dual, fBasis, hf_mem⟩ := dualLattice_isZLattice_and_discrete Λ
    have : DiscreteTopology (dualLattice Λ) := hdisc_dual
    have hdualNorm_lower : ∀ y : Fin d → ℝ, r * ‖y‖ ≤ dualNorm K y := by
      intro y
      have hdot_cont : Continuous (fun x : Fin d → ℝ => dotProduct y x) := by
        try exact continuous_finsetSum (fun k _ => continuous_const.mul (continuous_apply k))
        try exact continuous_finsetSum _ (fun k _ => continuous_const.mul (continuous_apply k))
        try exact continuous_finsetSum _ _ (fun k _ => continuous_const.mul (continuous_apply k))
        try fun_prop
      have hcont : Continuous (fun x : Fin d → ℝ => |dotProduct y x|) :=
        continuous_abs.comp hdot_cont
      have hbdd : BddAbove ((fun x : Fin d → ℝ => |dotProduct y x|) '' K) :=
        (hK.isCompact.image hcont).bddAbove
      have hle_i : ∀ i : Fin d, r * |y i| ≤ dualNorm K y := by
        intro i
        let x : Fin d → ℝ := Pi.single i r
        have hxK : x ∈ K := by
          apply hrK
          rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_of_lt hr)]
          intro j
          by_cases hji : j = i
          · subst hji; simp [x, abs_of_pos hr]
          · simp [x, Pi.single_eq_of_ne hji, le_of_lt hr]
        have hdot : |dotProduct y x| = r * |y i| := by
          have : dotProduct y x = y i * r := by
            simp [dotProduct, x, Pi.single_apply]
          rw [this, abs_mul, abs_of_pos hr, mul_comm]
        rw [← hdot]
        exact le_csSup hbdd ⟨x, hxK, rfl⟩
      have hny : ‖y‖ ≤ dualNorm K y / r := by
        rw [pi_norm_le_iff_of_nonneg (div_nonneg (le_trans (mul_nonneg (le_of_lt hr) (abs_nonneg (y ⟨0, hd⟩))) (hle_i ⟨0, hd⟩)) (le_of_lt hr))]
        intro i
        rw [Real.norm_eq_abs, le_div_iff₀ hr, mul_comm]
        exact hle_i i
      rw [mul_comm]
      exact (le_div_iff₀ hr).mp hny
    let y₀ : Fin d → ℝ := fBasis ⟨0, hd⟩
    have hy₀_mem : y₀ ∈ dualLattice Λ := hf_mem ⟨0, hd⟩
    have hy₀_ne : y₀ ≠ 0 := fBasis.ne_zero ⟨0, hd⟩
    let M' : ℝ := dualNorm K y₀
    let S' : Set (Fin d → ℝ) :=
      { y : Fin d → ℝ | y ∈ dualLattice Λ ∧ y ≠ 0 ∧ dualNorm K y ≤ M' }
    have hS'_sub : S' ⊆ (dualLattice Λ : Set (Fin d → ℝ)) ∩ Metric.closedBall (0 : Fin d → ℝ) (M' / r) := by
      intro y ⟨hyL, _, hyM⟩
      refine ⟨hyL, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hr, mul_comm]
      exact le_trans (hdualNorm_lower y) hyM
    have hS'_fin : S'.Finite :=
      (discrete_submodule_inter_compact_finite (dualLattice Λ) (isCompact_closedBall 0 (M' / r))).subset hS'_sub
    obtain ⟨y, hyS'_fs, hy_min⟩ :=
      Finset.exists_min_image (Set.Finite.toFinset hS'_fin) (dualNorm K)
        ⟨y₀, (Set.Finite.mem_toFinset hS'_fin).mpr ⟨hy₀_mem, hy₀_ne, le_rfl⟩⟩
    have hyS' : y ∈ S' := (Set.Finite.mem_toFinset hS'_fin).mp hyS'_fs
    have hy_mem : y ∈ dualLattice Λ := hyS'.1
    have hy_ne : y ≠ 0 := hyS'.2.1
    have hy_le : ∀ z ∈ (dualLattice Λ : Set (Fin d → ℝ)) \ {0}, dualNorm K y ≤ dualNorm K z := by
      intro z ⟨hzL, hzne⟩
      have hzne' : z ≠ 0 := Set.mem_singleton_iff.not.mp hzne
      by_cases hzM : dualNorm K z ≤ M'
      · apply hy_min z
        rw [Set.Finite.mem_toFinset]
        exact ⟨hzL, hzne', hzM⟩
      · push Not at hzM
        exact le_trans hyS'.2.2 (le_of_lt hzM)
    have hfirst_eq : dualNorm K y = dualFirstMin Λ K := by
      unfold dualFirstMin
      symm
      apply IsLeast.csInf_eq
      refine ⟨⟨y, ⟨hy_mem, Set.mem_singleton_iff.not.mpr hy_ne⟩, rfl⟩, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      exact hy_le z hz
    have hfirst_pos : 0 < dualFirstMin Λ K := by
      rw [← hfirst_eq]
      exact lt_of_lt_of_le (mul_pos hr (norm_pos_iff.mpr hy_ne)) (hdualNorm_lower y)
    exact ⟨hdisc_dual, hzl_dual, hfirst_pos, y, hy_mem, hy_ne, hfirst_eq⟩
  exact ⟨hpart1, hpart2, hpart3⟩

end Cl3SecondMoment
end
