-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Sobolev/Nirenberg/TestFunction/NormBounds.lean, DifferentialGeometry/Analysis/Elliptic/WithBoundary/DirichletLocalSobolevNorm.lean, DifferentialGeometry/Analysis/Elliptic/WithBoundary/DirichletNirenbergTest.lean, DifferentialGeometry/Analysis/Elliptic/WithBoundary/DirichletNirenbergOperator.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Sobolev.Tools.DiffQuotLocal
import Submission.DG.Analysis.Sobolev.Nirenberg.TestFunction.Sobolev
import Submission.DG.Analysis.Sobolev.Euclidean.IteratedSobolevSpace.IteratedSobolevQuant
import Submission.DG.Analysis.Elliptic.WithBoundary.DirichletLocalSobolev
import Submission.DG.Analysis.Sobolev.Euclidean.Multiplication.MultiplyQuantK
import Submission.DG.Analysis.Elliptic.WithBoundary.DirichletWeakChartPullback

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Nirenberg/TestFunction/NormBounds.lean ======
section


noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

open DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction
open DifferentialGeometry.Analysis.Sobolev.NirenbergCrossBoundsNonSmooth

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem eLpNorm_translate_two_eq (k : Fin d) (h : ℝ) (u : E → ℝ) :
    eLpNorm (translate k h u) 2 volume = eLpNorm u 2 volume := by
  let τ : E ≃ₜ E := Homeomorph.addRight (h • EuclideanSpace.single k 1)
  have hMP : MeasurePreserving τ volume volume := by
    change MeasurePreserving (fun x : E => x + h • EuclideanSpace.single k 1) volume volume
    exact measurePreserving_add_right volume _
  change eLpNorm (u ∘ τ) 2 volume = eLpNorm u 2 volume
  calc
    eLpNorm (u ∘ τ) 2 volume = eLpNorm u 2 (Measure.map τ volume) :=
      (τ.measurableEmbedding.eLpNorm_map_measure (g := u) (p := 2)).symm
    _ = eLpNorm u 2 volume := by rw [hMP.map_eq]

private theorem eLpNorm_diffQuot_le_inv
    (k : Fin d) (h : ℝ) {u : E → ℝ} :
    eLpNorm (diffQuot k h u) 2 volume ≤
      ENNReal.ofReal (2 * |h⁻¹|) * eLpNorm u 2 volume := by
  by_cases hh : h = 0
  · simp [hh]
  have heq : diffQuot k h u = h⁻¹ • (translate k h u - u) := by
    funext x
    simp only [diffQuot_apply_of_ne k hh, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      translate, div_eq_mul_inv, mul_comm]
  have hnorm := eLpNorm_translate_two_eq k h u
  rw [heq, eLpNorm_const_smul, Real.enorm_eq_ofReal_abs]
  calc
    ENNReal.ofReal |h⁻¹| * eLpNorm (translate k h u - u) 2 volume ≤
        ENNReal.ofReal |h⁻¹| * (eLpNorm u 2 volume + eLpNorm u 2 volume) :=
      mul_le_mul' le_rfl (by
        simpa only [hnorm] using
          eLpNorm_sub_le (f := translate k h u) (g := u) (μ := volume)
            (by norm_num : (1 : ℝ≥0∞) ≤ 2))
    _ = ENNReal.ofReal (2 * |h⁻¹|) * eLpNorm u 2 volume := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ← two_mul]
      ring

theorem memWkp_diffQuot_one_two
    {u : E → ℝ} (hu : MemWkp 1 2 u univ) (k : Fin d) (h : ℝ) :
    MemWkp 1 2 (diffQuot k h u) univ := by
  have huLp : MemLp u 2 volume := by simpa only [Measure.restrict_univ] using hu.memLp
  apply MemWkp.one_iff_memW1p.mpr
  refine ⟨?_, fun j => ?_⟩
  · simpa only [Measure.restrict_univ] using memLp_diffQuot_two k h huLp
  let g := chosenWeakPartialOrZero 2 j u univ
  have hgLp : MemLp g 2 volume := by
    simpa only [Measure.restrict_univ] using chosenWeakPartialOrZero_memLp_of_mem hu.memW1p j
  refine ⟨diffQuot k h g, ?_, ?_⟩
  · simpa only [Measure.restrict_univ] using memLp_diffQuot_two k h hgLp
  · exact hasWeakPartialDeriv_diffQuot k j h
      (hu.memLp.locallyIntegrable (by norm_num))
      ((chosenWeakPartialOrZero_memLp_of_mem hu.memW1p j).locallyIntegrable (by norm_num))
      (chosenWeakPartialOrZero_isWeakPartial_of_mem hu.memW1p j)

theorem chosenWeakPartialOrZero_diffQuot_ae
    {u : E → ℝ} (hu : MemWkp 1 2 u univ) (k j : Fin d) (h : ℝ) :
    chosenWeakPartialOrZero 2 j (diffQuot k h u) univ =ᵐ[volume]
      diffQuot k h (chosenWeakPartialOrZero 2 j u univ) := by
  have hq := memWkp_diffQuot_one_two hu k h
  have hg := chosenWeakPartialOrZero_memLp_of_mem hu.memW1p j
  have hgLp : MemLp (chosenWeakPartialOrZero 2 j u univ) 2 volume := by
    simpa only [Measure.restrict_univ] using hg
  have hqg : MemLp (diffQuot k h (chosenWeakPartialOrZero 2 j u univ)) 2
      (volume.restrict univ) := by
    simpa only [Measure.restrict_univ] using memLp_diffQuot_two k h hgLp
  have heq := DeGiorgi.HasWeakPartialDeriv.ae_eq isOpen_univ
    (chosenWeakPartialOrZero_isWeakPartial_of_mem hq.memW1p j)
    (hasWeakPartialDeriv_diffQuot k j h
      (hu.memLp.locallyIntegrable (by norm_num)) (hg.locallyIntegrable (by norm_num))
      (chosenWeakPartialOrZero_isWeakPartial_of_mem hu.memW1p j))
    ((chosenWeakPartialOrZero_memLp_of_mem hq.memW1p j).locallyIntegrable (by norm_num))
    (hqg.locallyIntegrable (by norm_num))
  simpa only [Measure.restrict_univ] using heq

theorem wkpNorm_diffQuot_one_two_le
    {u : E → ℝ} (hu : MemWkp 1 2 u univ) (k : Fin d) (h : ℝ) :
    iteratedWeakSobolevNorm 1 2 (diffQuot k h u) univ ≤
      ENNReal.ofReal (2 * |h⁻¹|) * iteratedWeakSobolevNorm 1 2 u univ := by
  classical
  rw [wkpNorm_succ_eq_eLpNorm_add_sum_partial 0, wkpNorm_succ_eq_eLpNorm_add_sum_partial 0]
  simp only [wkpNorm_zero, Measure.restrict_univ, mul_add, Finset.mul_sum]
  apply add_le_add
  · exact eLpNorm_diffQuot_le_inv k h
  · apply Finset.sum_le_sum
    intro j _
    rw [eLpNorm_congr_ae (chosenWeakPartialOrZero_diffQuot_ae hu k j h)]
    exact eLpNorm_diffQuot_le_inv k h

theorem exists_wkpNorm_nirenbergTestFunction_le
    {η : E → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    : ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : Fin d) (h : ℝ) {u : E → ℝ}, MemWkp 1 2 u univ →
      iteratedWeakSobolevNorm 1 2 (nirenbergTestFunction k h η u) univ ≤
        ENNReal.ofReal (C * |h⁻¹| ^ 2) * iteratedWeakSobolevNorm 1 2 u univ := by
  have hηsq : ContDiff ℝ (⊤ : ℕ∞) (fun x => (η x) ^ 2) := hη.pow 2
  have hηsqc : HasCompactSupport (fun x => (η x) ^ 2) := by
    exact hηc.comp_left (g := fun y : ℝ => y ^ 2) (by simp)
  obtain ⟨B, hB, hBd⟩ := exists_uniform_iteratedFDeriv_bound_of_smooth_compactSupport hηsq hηsqc 1
  obtain ⟨K, hK, hKb⟩ := wkpNorm_smul_smooth_bounded_le_one 1 le_rfl
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num : (2 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞))
    isOpen_univ hηsq hB (fun j hj x _ => hBd x j hj)
  refine ⟨4 * K, by positivity, ?_⟩
  intro k h u hu
  have hq := memWkp_diffQuot_one_two hu k h
  have hmul : MemWkp 1 2 (fun x => (η x)^2 * diffQuot k h u x) univ :=
    hq.smul_smooth_bounded 1 (by norm_num) isOpen_univ hηsq
      (fun j hj x _ => hBd x j hj)
  unfold nirenbergTestFunction
  calc
    iteratedWeakSobolevNorm 1 2
        (diffQuot k (-h) (fun x => (η x)^2 * diffQuot k h u x)) univ ≤
        ENNReal.ofReal (2 * |(-h)⁻¹|) * iteratedWeakSobolevNorm 1 2
          (fun x => (η x)^2 * diffQuot k h u x) univ :=
      wkpNorm_diffQuot_one_two_le hmul k (-h)
    _ ≤ ENNReal.ofReal (2 * |(-h)⁻¹|) * (ENNReal.ofReal K *
        (ENNReal.ofReal (2 * |h⁻¹|) * iteratedWeakSobolevNorm 1 2 u univ)) :=
      mul_le_mul' le_rfl ((hKb hq).trans (mul_le_mul' le_rfl
        (wkpNorm_diffQuot_one_two_le hu k h)))
    _ = ENNReal.ofReal ((4 * K) * |h⁻¹| ^ 2) *
        iteratedWeakSobolevNorm 1 2 u univ := by
      rw [inv_neg, abs_neg]
      have hfactor : ENNReal.ofReal ((2 * |h⁻¹|) * K * (2 * |h⁻¹|)) =
          ENNReal.ofReal (2 * |h⁻¹|) * ENNReal.ofReal K * ENNReal.ofReal (2 * |h⁻¹|) := by
        rw [ENNReal.ofReal_mul (mul_nonneg (by positivity) hK.le),
          ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * |h⁻¹|)]
      rw [show (4 * K) * |h⁻¹| ^ 2 = (2 * |h⁻¹|) * K * (2 * |h⁻¹|) by ring, hfactor]
      simp only [mul_assoc]

theorem exists_wkpNorm_nirenbergTestFunction_le_local
    {Ω : Set E} (hΩ : IsOpen Ω) {η : E → ℝ}
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    {r : ℝ} (hηs : Metric.cthickening r (tsupport η) ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : Fin d) (h : ℝ), |h| ≤ r →
      ∀ {u : E → ℝ}, MemWkp 1 2 u Ω →
      iteratedWeakSobolevNorm 1 2 (nirenbergTestFunction k h η u) univ ≤
        ENNReal.ofReal (C * |h⁻¹| ^ 2) * iteratedWeakSobolevNorm 1 2 u Ω := by
  obtain ⟨δ, χ, _, _, hχ, hχc, _, hχone, hχs⟩ :=
    exists_smooth_cutoff_with_neighborhood (hηc.cthickening (r := r)) hΩ hηs
  obtain ⟨B, hB, hBd⟩ := exists_uniform_iteratedFDeriv_bound_of_smooth_compactSupport hχ hχc 1
  obtain ⟨K, hK, hKb⟩ := wkpNorm_smul_smooth_bounded_le_one 1 le_rfl
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num : (2 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞))
    hΩ hχ hB (fun j hj x _ => hBd x j hj)
  obtain ⟨L, hL, hLb⟩ := exists_wkpNorm_nirenbergTestFunction_le hη hηc
  refine ⟨L * K, mul_nonneg hL hK.le, ?_⟩
  intro k h hh u hu
  have hv : MemWkp 1 2 (fun x => χ x * u x) Ω :=
    hu.smul_smooth_bounded 1 (by norm_num) hΩ hχ (fun j hj x _ => hBd x j hj)
  have hvs : tsupport (fun x => χ x * u x) ⊆ Ω :=
    (tsupport_smul_subset_left χ u).trans hχs
  have hvc : HasCompactSupport (fun x => χ x * u x) := hχc.mul_right
  have hvu := hv.extend_zero (by norm_num) hΩ isOpen_univ (subset_univ _) hvs hvc
  have heq : nirenbergTestFunction k h η u =
      nirenbergTestFunction k h η (fun x => χ x * u x) := by
    apply nirenbergTestFunction_congr_of_eqOn_cthickening
    intro x hx
    have hxr := Metric.cthickening_mono hh (tsupport η) hx
    simp only [hχone x (Metric.self_subset_cthickening _ hxr), one_mul]
  rw [heq]
  calc
    iteratedWeakSobolevNorm 1 2 (nirenbergTestFunction k h η (fun x => χ x * u x)) univ ≤
        ENNReal.ofReal (L * |h⁻¹| ^ 2) * iteratedWeakSobolevNorm 1 2 (fun x => χ x * u x) univ :=
      hLb k h hvu
    _ = ENNReal.ofReal (L * |h⁻¹| ^ 2) * iteratedWeakSobolevNorm 1 2 (fun x => χ x * u x) Ω := by
      rw [wkpNorm_extend_zero (by norm_num) hΩ isOpen_univ (subset_univ _) hv hvs hvc]
    _ ≤ ENNReal.ofReal (L * |h⁻¹| ^ 2) * (ENNReal.ofReal K * iteratedWeakSobolevNorm 1 2 u Ω) :=
      mul_le_mul' le_rfl (hKb hu)
    _ = ENNReal.ofReal ((L * K) * |h⁻¹| ^ 2) * iteratedWeakSobolevNorm 1 2 u Ω := by
      rw [show (L * K) * |h⁻¹| ^ 2 = (L * |h⁻¹| ^ 2) * K by ring,
        ENNReal.ofReal_mul (mul_nonneg hL (sq_nonneg _))]
      simp only [mul_assoc]

end DifferentialGeometry.Analysis.Sobolev.Euclidean


namespace DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem diffQuot_congr_ae (k : Fin d) (h : ℝ) {u v : E → ℝ}
    (huv : u =ᵐ[volume] v) : diffQuot k h u =ᵐ[volume] diffQuot k h v := by
  have hs : (fun x : E => u (x + h • EuclideanSpace.single k 1)) =ᵐ[volume]
      (fun x : E => v (x + h • EuclideanSpace.single k 1)) :=
    (measurePreserving_add_right volume (h • EuclideanSpace.single k (1 : ℝ))).quasiMeasurePreserving.ae_eq_comp huv
  filter_upwards [huv, hs] with x hx hsx
  simp only [diffQuot, hx, hsx]

theorem nirenbergTestFunction_congr_ae (k : Fin d) (h : ℝ) (η : E → ℝ) {u v : E → ℝ}
    (huv : u =ᵐ[volume] v) :
    nirenbergTestFunction k h η u =ᵐ[volume] nirenbergTestFunction k h η v := by
  apply diffQuot_congr_ae
  filter_upwards [diffQuot_congr_ae k h huv] with x hx
  rw [hx]

theorem nirenbergTestFunction_congr_ae_local
    {Ω : Set E} (hΩ : MeasurableSet Ω) (k : Fin d) (h : ℝ) (η : E → ℝ)
    (hηs : Metric.cthickening |h| (tsupport η) ⊆ Ω) {u v : E → ℝ}
    (huv : u =ᵐ[volume.restrict Ω] v) :
    nirenbergTestFunction k h η u =ᵐ[volume] nirenbergTestFunction k h η v := by
  classical
  have hind : Ω.indicator u =ᵐ[volume] Ω.indicator v := by
    rw [Filter.EventuallyEq, ae_restrict_iff' hΩ] at huv
    filter_upwards [huv] with x hx
    by_cases hxΩ : x ∈ Ω
    · simp only [indicator_of_mem hxΩ, hx hxΩ]
    · simp only [indicator_of_notMem hxΩ]
  have heq (w : E → ℝ) : nirenbergTestFunction k h η w =
      nirenbergTestFunction k h η (Ω.indicator w) := by
    apply nirenbergTestFunction_congr_of_eqOn_cthickening
    intro x hx
    simp only [indicator_of_mem (hηs hx)]
  rw [heq u, heq v]
  exact nirenbergTestFunction_congr_ae k h η hind

theorem nirenbergTestFunction_add (k : Fin d) (h : ℝ) (η u v : E → ℝ) :
    nirenbergTestFunction k h η (u + v) =
      nirenbergTestFunction k h η u + nirenbergTestFunction k h η v := by
  unfold nirenbergTestFunction
  rw [diffQuot_add]
  have heq : (fun x => (η x)^2 * (diffQuot k h u + diffQuot k h v) x) =
      (fun x => (η x)^2 * diffQuot k h u x) +
        (fun x => (η x)^2 * diffQuot k h v x) := by
    funext x
    simp only [Pi.add_apply, mul_add]
  rw [heq, diffQuot_add]

theorem nirenbergTestFunction_smul (k : Fin d) (h c : ℝ) (η u : E → ℝ) :
    nirenbergTestFunction k h η (c • u) = c • nirenbergTestFunction k h η u := by
  unfold nirenbergTestFunction
  rw [diffQuot_smul]
  have heq : (fun x => (η x)^2 * (c • diffQuot k h u) x) =
      c • (fun x => (η x)^2 * diffQuot k h u x) := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [heq, diffQuot_smul]

end DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction

namespace DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction

open Metric

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem integral_cutoff_sq_diffQuot_le_eLpNorm_weakPartial_sq
    {Ω Ω' Ω'' : Set E} (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω') (hΩ'' : IsOpen Ω'')
    (hΩ'c : IsCompact (closure Ω')) (hΩ'Ω : closure Ω' ⊆ Ω)
    (hΩ''c : IsCompact (closure Ω''))
    {u g η : E → ℝ} (hu : MemLp u 2 (volume.restrict Ω))
    (hg : MemLp g 2 (volume.restrict Ω))
    (hη : Continuous η) (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ Ω'')
    {A : ℝ} (hA : 0 ≤ A) (hηbound : ∀ x, |η x| ≤ A)
    (k : Fin d) (hweak : DeGiorgi.HasWeakPartialDeriv k g u Ω)
    {r : ℝ} (hr : 0 < r) (hroom : cthickening r (closure Ω'') ⊆ Ω')
    {h : ℝ} (hh : |h| ≤ r) :
    (∫ x, η x ^ 2 * (diffQuot k h u x) ^ 2) ≤
      A ^ 2 * (eLpNorm g 2 (volume.restrict Ω')).toReal ^ 2 := by
  have hηroom : cthickening |h| (tsupport η) ⊆ Ω :=
    (cthickening_mono hh _).trans ((cthickening_subset_of_subset r
      (hηs.trans subset_closure)).trans (hroom.trans (subset_closure.trans hΩ'Ω)))
  have hηq := memLp_cutoff_mul_diffQuot_local hΩ.measurableSet hu hη hηc k h hηroom
  have hdq := eLpNorm_diffQuot_le_eLpNorm_weakPartial_local hΩ hΩ' hΩ'' hΩ'c hΩ'Ω
    hΩ''c hu hg k hweak hr hroom hh
  have hnorm : eLpNorm (fun x => η x * diffQuot k h u x) 2 volume ≤
      ENNReal.ofReal A * eLpNorm g 2 (volume.restrict Ω') := by
    calc
      _ ≤ eLpNorm (fun x => A * Ω''.indicator (diffQuot k h u) x) 2 volume := by
        apply eLpNorm_mono_ae hηq.aestronglyMeasurable
        filter_upwards [] with x
        by_cases hx : x ∈ Ω''
        · simp only [indicator_of_mem hx, norm_mul, Real.norm_eq_abs, abs_of_nonneg hA]
          exact mul_le_mul_of_nonneg_right (hηbound x) (abs_nonneg _)
        · have hzero : η x = 0 := image_eq_zero_of_notMem_tsupport (fun ht => hx (hηs ht))
          simp only [hzero, zero_mul, norm_zero, norm_nonneg]
      _ = ENNReal.ofReal A * eLpNorm (diffQuot k h u) 2 (volume.restrict Ω'') := by
        change eLpNorm (A • Ω''.indicator (diffQuot k h u)) 2 volume = _
        rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_nonneg hA,
          eLpNorm_indicator_eq_eLpNorm_restrict hΩ''.measurableSet.nullMeasurableSet]
      _ ≤ _ := mul_le_mul' le_rfl hdq
  have hg' : MemLp g 2 (volume.restrict Ω') :=
    hg.mono_measure (Measure.restrict_mono (subset_closure.trans hΩ'Ω) le_rfl)
  have hnormReal : (eLpNorm (fun x => η x * diffQuot k h u x) 2 volume).toReal ≤
      A * (eLpNorm g 2 (volume.restrict Ω')).toReal := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg'.eLpNorm_ne_top) hnorm
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hA] using h
  have hid : (∫ x, η x ^ 2 * (diffQuot k h u x) ^ 2) =
      (eLpNorm (fun x => η x * diffQuot k h u x) 2 volume).toReal ^ 2 := by
    let v := hηq.toLp (fun x => η x * diffQuot k h u x)
    rw [← Lp.norm_toLp _ hηq, ← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hηq.coeFn_toLp] with x hx
    simp only [Real.inner_apply, hx]
    ring
  rw [hid, ← mul_pow]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg hnormReal 2

end DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Nirenberg/TestFunction/NormBounds.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/WithBoundary/DirichletLocalSobolevNorm.lean ======
section


noncomputable section

open Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet

open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Integral.Measure

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN))

private local instance : MeasurableSpace M := borel _
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace EuStd :=
  WithLp.measurableSpace 2 ((i : Fin (Module.finrank ℝ EuN)) → ℝ)

private theorem ofReal_add_sum_mul {ι : Type*} [Fintype ι]
    (a : ℝ) (b : ι → ℝ) (c : ℝ) (ha : 0 ≤ a) (hb : ∀ i, 0 ≤ b i) (hc : 0 ≤ c) :
    ENNReal.ofReal (a * c) + ∑ i, ENNReal.ofReal (b i * c) =
      ENNReal.ofReal ((a + ∑ i, b i) * c) := by
  classical
  rw [add_mul, Finset.sum_mul, ENNReal.ofReal_add (mul_nonneg ha hc)
    (Finset.sum_nonneg fun i _ => mul_nonneg (hb i) hc),
    ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hb i) hc)]

theorem exists_wkpNorm_chartInverse_H1ComplDirichletToLp_le
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : H1ComplDirichlet q,
      iteratedWeakSobolevNorm 1 2 (fun z => H1ComplDirichletToLp q u
        ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) Ω ≤
        ENNReal.ofReal (C * ‖u‖) := by
  let R := (chartRestrictionLp q α hΩ.measurableSet hΩc
    (hΩs.trans (image_mono interior_subset)) 2).comp (H1ComplDirichletToLp q)
  let D := dirichletLocalWeakPartialLp q α hΩ hΩc hΩs
  refine ⟨‖R‖ + ∑ i, ‖D i‖, add_nonneg (norm_nonneg R)
    (Finset.sum_nonneg fun i _ => norm_nonneg (D i)), ?_⟩
  intro u
  let v : EuStd → ℝ := fun z => H1ComplDirichletToLp q u
    ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))
  have hv : MemWkp 1 2 v Ω := memWkp_chartInverse_H1ComplDirichletToLp q α hΩ hΩc hΩs u
  have heq : (R u : EuStd → ℝ) =ᵐ[volume.restrict Ω] v :=
    chartRestrictionLp_coeFn q α hΩ.measurableSet hΩc
      (hΩs.trans (image_mono interior_subset)) 2 (H1ComplDirichletToLp q u)
  have hD (i : Fin (Module.finrank ℝ EuN)) : chosenWeakPartialOrZero 2 i v Ω =ᵐ[volume.restrict Ω]
      (D i u : EuStd → ℝ) :=
    DeGiorgi.HasWeakPartialDeriv.ae_eq hΩ
      (chosenWeakPartialOrZero_isWeakPartial_of_mem hv.memW1p i)
      (hasWeakPartialDeriv_dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i u)
      ((chosenWeakPartialOrZero_memLp_of_mem hv.memW1p i).locallyIntegrable (by norm_num))
      ((Lp.memLp _).locallyIntegrable (by norm_num))
  have hzero : eLpNorm v 2 (volume.restrict Ω) ≤ ENNReal.ofReal (‖R‖ * ‖u‖) := by
    rw [← eLpNorm_congr_ae heq, ← Lp.enorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (R.le_opNorm u)
  have hpart (i : Fin (Module.finrank ℝ EuN)) :
      eLpNorm (chosenWeakPartialOrZero 2 i v Ω) 2 (volume.restrict Ω) ≤
        ENNReal.ofReal (‖D i‖ * ‖u‖) := by
    rw [eLpNorm_congr_ae (hD i), ← Lp.enorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((D i).le_opNorm u)
  change iteratedWeakSobolevNorm 1 2 v Ω ≤ _
  rw [wkpNorm_succ_eq_eLpNorm_add_sum_partial 0 2 Ω v]
  simp only [wkpNorm_zero]
  calc
    _ ≤ ENNReal.ofReal (‖R‖ * ‖u‖) + ∑ i, ENNReal.ofReal (‖D i‖ * ‖u‖) :=
      add_le_add hzero (Finset.sum_le_sum fun i _ => hpart i)
    _ = ENNReal.ofReal ((‖R‖ + ∑ i, ‖D i‖) * ‖u‖) := by
      exact ofReal_add_sum_mul ‖R‖ (fun i => ‖D i‖) ‖u‖
        (norm_nonneg R) (fun i => norm_nonneg (D i)) (norm_nonneg u)

end DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/WithBoundary/DirichletLocalSobolevNorm.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/WithBoundary/DirichletNirenbergTest.lean ======
section


noncomputable section

open Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet

open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction
open DifferentialGeometry.Integral.Measure

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN))

private local instance : MeasurableSpace M := borel _
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace EuStd :=
  WithLp.measurableSpace 2 ((i : Fin (Module.finrank ℝ EuN)) → ℝ)

theorem exists_h1ComplDirichlet_nirenbergTestFunction
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (u : H1ComplDirichlet q) {η : EuStd → ℝ}
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (k : Fin (Module.finrank ℝ EuN)) (h : ℝ)
    (hηs : Metric.cthickening |h| (tsupport η) ⊆ Ω) :
    let f := nirenbergTestFunction k h η (fun z => H1ComplDirichletToLp q u
      ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)))
    ∃ w : H1ComplDirichlet q,
      (H1ComplDirichletToLp q w : M → ℝ) =ᵐ[riemannianVolumeMeasure (I := I_hs) (M := M) q]
        chartPullback I_hs α f ∧
      ∀ i, (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i w : EuStd → ℝ)
        =ᵐ[volume.restrict Ω] chosenWeakPartialOrZero 2 i f Ω := by
  let v : EuStd → ℝ := fun z => H1ComplDirichletToLp q u
    ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))
  let f := nirenbergTestFunction k h η v
  have hv : MemWkp 1 2 v Ω := memWkp_chartInverse_H1ComplDirichletToLp q α hΩ hΩc hΩs u
  have hf : MemWkp 1 2 f Ω :=
    (memWkp_nirenbergTestFunction_of_memWkp_local hΩ hv hη hηc k h hηs).mono_set
      (by norm_num) hΩ (subset_univ _)
  have hfs : tsupport f ⊆ Ω :=
    (nirenbergTestFunction_tsupport_subset_cthickening k h η v).trans hηs
  refine ⟨h1ComplDirichletChartPullback q α hΩ hΩc hΩs hf hfs,
    h1ComplDirichletChartPullback_coeFn q α hΩ hΩc hΩs hf hfs, ?_⟩
  intro i
  exact dirichletLocalWeakPartialLp_h1ComplDirichletChartPullback_eq_ae q α hΩ hΩc hΩs hf hfs i
    ((chosenWeakPartialOrZero_memLp_of_mem hf.memW1p i).locallyIntegrable (by norm_num))
    (chosenWeakPartialOrZero_isWeakPartial_of_mem hf.memW1p i)

end DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/WithBoundary/DirichletNirenbergTest.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/WithBoundary/DirichletNirenbergOperator.lean ======
section


noncomputable section

open Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet

open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Integral.Measure

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN))

private local instance : MeasurableSpace M := borel _
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace EuStd :=
  WithLp.measurableSpace 2 ((i : Fin (Module.finrank ℝ EuN)) → ℝ)

open DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction
open DifferentialGeometry.Analysis.Sobolev.Chart

private def nirenbergTest
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    {η : EuStd → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (k : Fin (Module.finrank ℝ EuN)) (h : ℝ)
    (hηs : Metric.cthickening |h| (tsupport η) ⊆ Ω)
    (u : H1ComplDirichlet q) : H1ComplDirichlet q :=
  (exists_h1ComplDirichlet_nirenbergTestFunction (n := n) (M := M) q α hΩ hΩc hΩs u hη hηc k h hηs).choose

private theorem nirenbergTest_coeFn
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
  (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
  (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
  {η : EuStd → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
  (k : Fin (Module.finrank ℝ EuN)) (h : ℝ)
  (hηs : Metric.cthickening |h| (tsupport η) ⊆ Ω)
     (u : H1ComplDirichlet (n := n) (M := M) q) :
    (H1ComplDirichletToLp q (nirenbergTest q α hΩ hΩc hΩs hη hηc k h hηs u) : M → ℝ)
      =ᵐ[riemannianVolumeMeasure (I := I_hs) (M := M) q]
        chartPullback I_hs α (nirenbergTestFunction k h η (fun z => H1ComplDirichletToLp q u
          ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)))) :=
  (exists_h1ComplDirichlet_nirenbergTestFunction (n := n) (M := M) q α hΩ hΩc hΩs u hη hηc k h hηs).choose_spec.1

private theorem nirenbergTest_add
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
  (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
  (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
  {η : EuStd → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
  (k : Fin (Module.finrank ℝ EuN)) (h : ℝ)
  (hηs : Metric.cthickening |h| (tsupport η) ⊆ Ω)
     (u v : H1ComplDirichlet (n := n) (M := M) q) :
    nirenbergTest q α hΩ hΩc hΩs hη hηc k h hηs (u + v) =
      nirenbergTest q α hΩ hΩc hΩs hη hηc k h hηs u +
        nirenbergTest q α hΩ hΩc hΩs hη hηc k h hηs v := by
  apply H1ComplDirichletToLp_injective q
  apply Lp.ext
  have hval : (fun z => H1ComplDirichletToLp q (u + v)
        ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) =ᵐ[volume.restrict Ω]
      ((fun z => H1ComplDirichletToLp q u ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) +
        (fun z => H1ComplDirichletToLp q v ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)))) := by
    have heq := Lp.coeFn_add (H1ComplDirichletToLp q u) (H1ComplDirichletToLp q v)
    rw [← map_add] at heq
    exact ae_chartInverse_of_ae q α hΩ.measurableSet hΩc
      (hΩs.trans (image_mono interior_subset)) heq
  have htest := chartPullback_ae_eq_of_ae_eq q α
    (nirenbergTestFunction_congr_ae_local hΩ.measurableSet k h η hηs hval)
  rw [map_add]
  filter_upwards [nirenbergTest_coeFn q α hΩ hΩc hΩs hη hηc k h hηs (u + v),
    nirenbergTest_coeFn q α hΩ hΩc hΩs hη hηc k h hηs u,
    nirenbergTest_coeFn q α hΩ hΩc hΩs hη hηc k h hηs v,
    Lp.coeFn_add (H1ComplDirichletToLp q (nirenbergTest q α hΩ hΩc hΩs hη hηc k h hηs u))
      (H1ComplDirichletToLp q (nirenbergTest q α hΩ hΩc hΩs hη hηc k h hηs v)), htest]
      with x hx hu hv hsum htest
  rw [hx, htest, nirenbergTestFunction_add, hsum, Pi.add_apply, hu, hv]
  simp only [chartPullback]
  split_ifs <;> simp

private theorem nirenbergTest_smul
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
  (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
  (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
  {η : EuStd → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
  (k : Fin (Module.finrank ℝ EuN)) (h : ℝ)
  (hηs : Metric.cthickening |h| (tsupport η) ⊆ Ω)
     (c : ℝ) (u : H1ComplDirichlet (n := n) (M := M) q) :
    nirenbergTest q α hΩ hΩc hΩs hη hηc k h hηs (c • u) =
      c • nirenbergTest q α hΩ hΩc hΩs hη hηc k h hηs u := by
  apply H1ComplDirichletToLp_injective q
  apply Lp.ext
  have hval : (fun z => H1ComplDirichletToLp q (c • u)
        ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) =ᵐ[volume.restrict Ω]
      c • (fun z => H1ComplDirichletToLp q u ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) := by
    have heq := Lp.coeFn_smul c (H1ComplDirichletToLp q u)
    rw [← map_smul] at heq
    exact ae_chartInverse_of_ae q α hΩ.measurableSet hΩc
      (hΩs.trans (image_mono interior_subset)) heq
  have htest := chartPullback_ae_eq_of_ae_eq q α
    (nirenbergTestFunction_congr_ae_local hΩ.measurableSet k h η hηs hval)
  rw [map_smul]
  filter_upwards [nirenbergTest_coeFn q α hΩ hΩc hΩs hη hηc k h hηs (c • u),
    nirenbergTest_coeFn q α hΩ hΩc hΩs hη hηc k h hηs u,
    Lp.coeFn_smul c (H1ComplDirichletToLp q (nirenbergTest q α hΩ hΩc hΩs hη hηc k h hηs u)), htest]
      with x hx hu hsum htest
  rw [hx, htest, nirenbergTestFunction_smul, hsum, Pi.smul_apply, hu]
  simp only [chartPullback]
  split_ifs <;> simp

private def nirenbergTestLinear
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
  (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
  (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
  {η : EuStd → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
  (k : Fin (Module.finrank ℝ EuN)) (h : ℝ)
  (hηs : Metric.cthickening |h| (tsupport η) ⊆ Ω)
     : H1ComplDirichlet (n := n) (M := M) q →ₗ[ℝ] H1ComplDirichlet (n := n) (M := M) q where
  toFun := nirenbergTest q α hΩ hΩc hΩs hη hηc k h hηs
  map_add' := nirenbergTest_add q α hΩ hΩc hΩs hη hηc k h hηs
  map_smul' := nirenbergTest_smul q α hΩ hΩc hΩs hη hηc k h hηs


private theorem exists_norm_nirenbergTest_le
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    {η : EuStd → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    {r : ℝ} (hηs : Metric.cthickening r (tsupport η) ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : Fin (Module.finrank ℝ EuN)) (h : ℝ) (hh : |h| ≤ r)
      (u : H1ComplDirichlet q),
      ‖nirenbergTest q α hΩ hΩc hΩs hη hηc k h ((Metric.cthickening_mono hh _).trans hηs) u‖ ≤
        C * |h⁻¹| ^ 2 * ‖u‖ := by
  obtain ⟨A, hA, hAb⟩ := exists_norm_h1ComplDirichletChartPullback_le_wkpNorm q α hΩ hΩc hΩs
  obtain ⟨B, hB, hBb⟩ := exists_wkpNorm_chartInverse_H1ComplDirichletToLp_le q α hΩ hΩc hΩs
  obtain ⟨D, hD, hDb⟩ := exists_wkpNorm_nirenbergTestFunction_le_local hΩ hη hηc hηs
  refine ⟨A * D * B, by positivity, ?_⟩
  intro k h hh u
  let v : EuStd → ℝ := fun z => H1ComplDirichletToLp q u
    ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))
  let f := nirenbergTestFunction k h η v
  have hv : MemWkp 1 2 v Ω := memWkp_chartInverse_H1ComplDirichletToLp q α hΩ hΩc hΩs u
  have hroom := (Metric.cthickening_mono hh (tsupport η)).trans hηs
  have hf : MemWkp 1 2 f Ω :=
    (memWkp_nirenbergTestFunction_of_memWkp_local hΩ hv hη hηc k h hroom).mono_set
      (by norm_num) hΩ (subset_univ _)
  have hfs : tsupport f ⊆ Ω :=
    (nirenbergTestFunction_tsupport_subset_cthickening k h η v).trans hroom
  have heq : nirenbergTest q α hΩ hΩc hΩs hη hηc k h hroom u =
      h1ComplDirichletChartPullback q α hΩ hΩc hΩs hf hfs := by
    apply eq_h1ComplDirichletChartPullback_of_coeFn
    exact nirenbergTest_coeFn q α hΩ hΩc hΩs hη hηc k h hroom u
  rw [heq]
  have hn : iteratedWeakSobolevNorm 1 2 f Ω ≤ ENNReal.ofReal (D * |h⁻¹| ^ 2 * (B * ‖u‖)) := by
    calc
      _ ≤ iteratedWeakSobolevNorm 1 2 f univ :=
        wkpNorm_mono_set (by norm_num) hΩ (subset_univ _)
          (memWkp_nirenbergTestFunction_of_memWkp_local hΩ hv hη hηc k h hroom)
      _ ≤ ENNReal.ofReal (D * |h⁻¹| ^ 2) * iteratedWeakSobolevNorm 1 2 v Ω := hDb k h hh hv
      _ ≤ ENNReal.ofReal (D * |h⁻¹| ^ 2) * ENNReal.ofReal (B * ‖u‖) := mul_le_mul' le_rfl (hBb u)
      _ = _ := (ENNReal.ofReal_mul (mul_nonneg hD (sq_nonneg _))).symm
  have hr := ENNReal.toReal_le_of_le_ofReal (mul_nonneg (mul_nonneg hD (sq_nonneg _))
    (mul_nonneg hB (norm_nonneg u))) hn
  exact (hAb f hf hfs).trans ((mul_le_mul_of_nonneg_left hr hA).trans_eq (by ring))

def dirichletNirenbergTest
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    {η : EuStd → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (k : Fin (Module.finrank ℝ EuN)) (h : ℝ)
    (hηs : Metric.cthickening |h| (tsupport η) ⊆ Ω) :
    H1ComplDirichlet q →L[ℝ] H1ComplDirichlet q :=
  (nirenbergTestLinear q α hΩ hΩc hΩs hη hηc k h hηs).mkContinuous
    ((exists_norm_nirenbergTest_le q α hΩ hΩc hΩs hη hηc hηs).choose * |h⁻¹| ^ 2)
    (fun u => (exists_norm_nirenbergTest_le q α hΩ hΩc hΩs hη hηc hηs).choose_spec.2 k h le_rfl u)


theorem dirichletNirenbergTest_coeFn
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    {η : EuStd → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (k : Fin (Module.finrank ℝ EuN)) (h : ℝ)
    (hηs : Metric.cthickening |h| (tsupport η) ⊆ Ω) (u : H1ComplDirichlet q) :
    (H1ComplDirichletToLp q (dirichletNirenbergTest q α hΩ hΩc hΩs hη hηc k h hηs u) : M → ℝ)
      =ᵐ[riemannianVolumeMeasure (I := I_hs) (M := M) q]
        chartPullback I_hs α (nirenbergTestFunction k h η (fun z => H1ComplDirichletToLp q u
          ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)))) :=
  nirenbergTest_coeFn q α hΩ hΩc hΩs hη hηc k h hηs u

theorem dirichletNirenbergTest_chartInverse_coeFn
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (v : H1ComplDirichlet q) {η : EuStd → ℝ}
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (k : Fin (Module.finrank ℝ EuN)) (h : ℝ) (hroom : Metric.cthickening |h| (tsupport η) ⊆ Ω) :
    let x := fun z => (extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)
    (fun z => H1ComplDirichletToLp q
      (dirichletNirenbergTest q α hΩ hΩc hΩs hη hηc k h hroom v) (x z)) =ᵐ[volume.restrict Ω]
        nirenbergTestFunction k h η (fun z => H1ComplDirichletToLp q v (x z)) := by
  intro x
  have hraw := ae_chartInverse_of_ae q α hΩ.measurableSet hΩc
    (hΩs.trans (image_mono interior_subset))
    (dirichletNirenbergTest_coeFn q α hΩ hΩc hΩs hη hηc k h hroom v)
  filter_upwards [hraw, ae_restrict_mem hΩ.measurableSet] with z hz hzΩ
  change H1ComplDirichletToLp q
    (dirichletNirenbergTest q α hΩ hΩc hΩs hη hηc k h hroom v) (x z) = _ at hz
  rw [hz]
  have hzt : (toEuclidean (E := EuN)).symm z ∈ (extChartAt I_hs α).target := by
    obtain ⟨y, hy, hyz⟩ := hΩs (subset_closure hzΩ)
    rw [← hyz, (toEuclidean (E := EuN)).symm_apply_apply]
    exact interior_subset hy
  have hxs := (extChartAt I_hs α).map_target hzt
  rw [extChartAt_source] at hxs
  dsimp only [x]
  rw [chartPullback_apply_of_mem α _ hxs, (extChartAt I_hs α).right_inv hzt,
    (toEuclidean (E := EuN)).apply_symm_apply]

theorem dirichletLocalWeakPartialLp_dirichletNirenbergTest_coeFn
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    {η : EuStd → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (k i : Fin (Module.finrank ℝ EuN)) (h : ℝ)
    (hηs : Metric.cthickening |h| (tsupport η) ⊆ Ω) (u : H1ComplDirichlet q) :
    (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i
      (dirichletNirenbergTest q α hΩ hΩc hΩs hη hηc k h hηs u) : EuStd → ℝ)
      =ᵐ[volume.restrict Ω] chosenWeakPartialOrZero 2 i
        (nirenbergTestFunction k h η (fun z => H1ComplDirichletToLp q u
          ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)))) Ω :=
  (exists_h1ComplDirichlet_nirenbergTestFunction q α hΩ hΩc hΩs u hη hηc k h hηs).choose_spec.2 i

theorem exists_norm_dirichletNirenbergTest_le
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    {η : EuStd → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    {r : ℝ} (hηs : Metric.cthickening r (tsupport η) ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : Fin (Module.finrank ℝ EuN)) (h : ℝ) (hh : |h| ≤ r),
      ‖dirichletNirenbergTest (n := n) (M := M) q α hΩ hΩc hΩs hη hηc k h
        ((Metric.cthickening_mono hh _).trans hηs)‖ ≤ C * |h⁻¹| ^ 2 := by
  obtain ⟨C, hC, hb⟩ := exists_norm_nirenbergTest_le q α hΩ hΩc hΩs hη hηc hηs
  refine ⟨C, hC, fun k h hh => ?_⟩
  exact (dirichletNirenbergTest (n := n) (M := M) q α hΩ hΩc hΩs hη hηc k h
    ((Metric.cthickening_mono hh _).trans hηs)).opNorm_le_bound
      (mul_nonneg hC (sq_nonneg _)) (hb k h hh)

theorem dirichletNirenbergTest_zero_h
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    {η : EuStd → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (k : Fin (Module.finrank ℝ EuN)) (hηs : Metric.cthickening |(0 : ℝ)| (tsupport η) ⊆ Ω) :
    dirichletNirenbergTest q α hΩ hΩc hΩs hη hηc k 0 hηs = 0 := by
  ext u
  apply H1ComplDirichletToLp_injective q
  apply Lp.ext
  simp only [zero_apply, map_zero]
  filter_upwards [dirichletNirenbergTest_coeFn q α hΩ hΩc hΩs hη hηc k 0 hηs u,
    Lp.coeFn_zero ℝ 2 (riemannianVolumeMeasure (I := I_hs) (M := M) q)] with x hx hz
  rw [hx, hz, nirenbergTestFunction_zero_h]
  simp only [chartPullback]
  split_ifs <;> rfl


theorem dirichletNirenbergTest_compLpL_coeFn
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    {η : EuStd → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (k : Fin (Module.finrank ℝ EuN)) (h : ℝ)
    (hηs : Metric.cthickening |h| (tsupport η) ⊆ Ω)
    {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) (u : Lp (H1ComplDirichlet q) 2 μ) :
    ∀ᵐ t ∂μ,
      (H1ComplDirichletToLp q
        ((dirichletNirenbergTest q α hΩ hΩc hΩs hη hηc k h hηs).compLpL 2 μ u t) : M → ℝ)
        =ᵐ[riemannianVolumeMeasure (I := I_hs) (M := M) q]
          chartPullback I_hs α (nirenbergTestFunction k h η (fun z => H1ComplDirichletToLp q (u t)
            ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)))) := by
  filter_upwards [(dirichletNirenbergTest q α hΩ hΩc hΩs hη hηc k h hηs).coeFn_compLpL u] with t ht
  rw [ht]
  exact dirichletNirenbergTest_coeFn q α hΩ hΩc hΩs hη hηc k h hηs (u t)

end DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/WithBoundary/DirichletNirenbergOperator.lean ======
