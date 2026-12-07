import Submission.SieveSelbergLogConvolution

open scoped BigOperators Topology

namespace Submission.SieveSelbergTransformErrorMass

open Filter Finset
open Submission.SieveExpansion
open Submission.SieveIndependentMain
open Submission.SieveSelbergLogConvolution
open Submission.SieveSelbergDiagonal
open Submission.SieveSelbergNormalization
open Submission.SieveSelbergSmoothMass
open Submission.SieveSelbergSupport
open Submission.SieveSelbergTransformEnvelope
open Submission.SieveSelbergTransformExpansion

noncomputable def varyingTransformErrorMass
    (level wModulus : ℕ) : ℝ :=
  ∑ divisor ∈ wCoprimeSquarefreeDivisorSupport level wModulus,
    (divisor : ℝ)⁻¹ *
      |coprimeMoebiusLogTransform ((level : ℝ) / divisor)
            (level / divisor) (wModulus * divisor) -
        ((wModulus : ℝ) / Nat.totient wModulus) *
          factoredReciprocalPartialSum (level / divisor)
            divisor.primeFactors|

lemma varyingTransformErrorMass_nonnegative
    (level wModulus : ℕ) :
    0 ≤ varyingTransformErrorMass level wModulus := by
  unfold varyingTransformErrorMass
  apply Finset.sum_nonneg
  intro divisor hDivisor
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg divisor)) (abs_nonneg _)

lemma varyingTransformError_le_smoothEnvelope
    {level wModulus divisor : ℕ}
    (hDivisor : divisor ∈
      wCoprimeSquarefreeDivisorSupport level wModulus) :
    |coprimeMoebiusLogTransform ((level : ℝ) / divisor)
          (level / divisor) (wModulus * divisor) -
      ((wModulus : ℝ) / Nat.totient wModulus) *
        factoredReciprocalPartialSum (level / divisor)
          divisor.primeFactors| ≤
      ∑ factor ∈ (Icc 1 (level / divisor)).filter
          (fun factor => factor ∈ Nat.factoredNumbers divisor.primeFactors),
        (factor : ℝ)⁻¹ *
          fixedModulusTransformErrorEnvelope wModulus
            (level / (divisor * factor)) := by
  have hData := mem_wCoprimeSquarefreeDivisorSupport.mp hDivisor
  have hDivisorPositive := (mem_divisorSupport.mp hData.1).1
  have hBase :=
    abs_coprimeMoebiusLogTransform_mul_squarefree_sub_smoothMain_le
      hData.2.2 hData.2.1 ((level : ℝ) / divisor) (level / divisor)
  refine hBase.trans ?_
  apply Finset.sum_le_sum
  intro factor hFactor
  have hFactorData := Finset.mem_filter.mp hFactor
  have hFactorInterval := Finset.mem_Icc.mp hFactorData.1
  have hProductPositive := Nat.mul_pos hDivisorPositive hFactorInterval.1
  have hProductLevel : divisor * factor ≤ level := by
    have hFactorBound :=
      (Nat.le_div_iff_mul_le hDivisorPositive).mp hFactorInterval.2
    simpa [Nat.mul_comm] using hFactorBound
  have hEnvelope := abs_floorScaledTransform_sub_limit_le_envelope
    (modulus := wModulus) hProductPositive hProductLevel
  have hScale :
      ((level : ℝ) / divisor) / factor =
        (level : ℝ) / (divisor * factor) :=
    by simpa only [Nat.cast_mul] using
      (real_div_nat_mul (level : ℝ) divisor factor).symm
  have hBound : (level / divisor) / factor =
      level / (divisor * factor) := Nat.div_div_eq_div_mul level divisor factor
  rw [hScale, hBound]
  exact mul_le_mul_of_nonneg_left (by
    simpa only [Nat.cast_mul] using hEnvelope)
    (inv_nonneg.mpr (Nat.cast_nonneg factor))

theorem varyingTransformErrorMass_le_logConvolution
    (level wModulus : ℕ) :
    varyingTransformErrorMass level wModulus ≤
      reciprocalHarmonicConvolution
        (fixedModulusTransformErrorEnvelope wModulus) level := by
  let outerSupport :=
    wCoprimeSquarefreeDivisorSupport level wModulus
  let innerSupport := fun divisor : ℕ =>
    (Icc 1 (level / divisor)).filter
      (fun factor => factor ∈ Nat.factoredNumbers divisor.primeFactors)
  let pairSupport := outerSupport.sigma innerSupport
  have hFirst :
      varyingTransformErrorMass level wModulus ≤
        ∑ divisor ∈ outerSupport,
          (divisor : ℝ)⁻¹ *
            ∑ factor ∈ innerSupport divisor,
              (factor : ℝ)⁻¹ *
                fixedModulusTransformErrorEnvelope wModulus
                  (level / (divisor * factor)) := by
    unfold varyingTransformErrorMass outerSupport innerSupport
    apply Finset.sum_le_sum
    intro divisor hDivisor
    exact mul_le_mul_of_nonneg_left
      (varyingTransformError_le_smoothEnvelope hDivisor)
      (inv_nonneg.mpr (Nat.cast_nonneg divisor))
  refine hFirst.trans ?_
  have hSigma :
      (∑ divisor ∈ outerSupport,
          (divisor : ℝ)⁻¹ *
            ∑ factor ∈ innerSupport divisor,
              (factor : ℝ)⁻¹ *
                fixedModulusTransformErrorEnvelope wModulus
                  (level / (divisor * factor))) =
        ∑ entry ∈ pairSupport,
          (entry.1 * entry.2 : ℝ)⁻¹ *
            fixedModulusTransformErrorEnvelope wModulus
              (level / (entry.1 * entry.2)) := by
    calc
      _ = ∑ divisor ∈ outerSupport,
          ∑ factor ∈ innerSupport divisor,
            (divisor : ℝ)⁻¹ *
              ((factor : ℝ)⁻¹ *
                fixedModulusTransformErrorEnvelope wModulus
                  (level / (divisor * factor))) := by
        apply Finset.sum_congr rfl
        intro divisor hDivisor
        rw [Finset.mul_sum]
      _ = ∑ entry ∈ pairSupport,
          (entry.1 * entry.2 : ℝ)⁻¹ *
            fixedModulusTransformErrorEnvelope wModulus
              (level / (entry.1 * entry.2)) := by
        rw [Finset.sum_sigma']
        apply Finset.sum_congr rfl
        intro entry hEntry
        rw [mul_inv]
        ring
  rw [hSigma]
  let productEmbedding : {entry // entry ∈ pairSupport} ↪ ℕ :=
    ⟨fun entry => entry.1.1 * entry.1.2,
      fun left right hProduct => by
        have hLeftMembership := Finset.mem_sigma.mp left.property
        have hRightMembership := Finset.mem_sigma.mp right.property
        have hLeftOuter :=
          mem_wCoprimeSquarefreeDivisorSupport.mp hLeftMembership.1
        have hRightOuter :=
          mem_wCoprimeSquarefreeDivisorSupport.mp hRightMembership.1
        have hLeftInner := Finset.mem_filter.mp hLeftMembership.2
        have hRightInner := Finset.mem_filter.mp hRightMembership.2
        have hLeftDivisorPositive : 0 < left.1.1 :=
          (mem_divisorSupport.mp hLeftOuter.1).1
        have hRightDivisorPositive : 0 < right.1.1 :=
          (mem_divisorSupport.mp hRightOuter.1).1
        have hLeftFactorPositive : 0 < left.1.2 :=
          (Finset.mem_Icc.mp hLeftInner.1).1
        have hRightFactorPositive : 0 < right.1.2 :=
          (Finset.mem_Icc.mp hRightInner.1).1
        have hLeftPrimeFactors :
            (left.1.1 * left.1.2).primeFactors = left.1.1.primeFactors := by
          rw [Nat.primeFactors_mul hLeftDivisorPositive.ne'
            hLeftFactorPositive.ne']
          exact Finset.union_eq_left.mpr
            (Nat.primeFactors_subset_of_mem_factoredNumbers hLeftInner.2)
        have hRightPrimeFactors :
            (right.1.1 * right.1.2).primeFactors =
              right.1.1.primeFactors := by
          rw [Nat.primeFactors_mul hRightDivisorPositive.ne'
            hRightFactorPositive.ne']
          exact Finset.union_eq_left.mpr
            (Nat.primeFactors_subset_of_mem_factoredNumbers hRightInner.2)
        have hDivisorPrimeFactors :
            left.1.1.primeFactors = right.1.1.primeFactors := by
          change left.1.1 * left.1.2 = right.1.1 * right.1.2 at hProduct
          calc
            left.1.1.primeFactors =
                (left.1.1 * left.1.2).primeFactors := hLeftPrimeFactors.symm
            _ = (right.1.1 * right.1.2).primeFactors :=
              congrArg Nat.primeFactors hProduct
            _ = right.1.1.primeFactors := hRightPrimeFactors
        have hDivisor : left.1.1 = right.1.1 := by
          rw [← Nat.prod_primeFactors_of_squarefree hLeftOuter.2.1,
            hDivisorPrimeFactors,
            Nat.prod_primeFactors_of_squarefree hRightOuter.2.1]
        have hFactor : left.1.2 = right.1.2 := by
          change left.1.1 * left.1.2 = right.1.1 * right.1.2 at hProduct
          rw [← hDivisor] at hProduct
          exact Nat.mul_left_cancel hLeftDivisorPositive hProduct
        apply Subtype.ext
        exact Sigma.ext hDivisor (heq_of_eq hFactor)⟩
  have hProductEmbeddingToFun :
      productEmbedding.toFun = fun entry => entry.1.1 * entry.1.2 := rfl
  let productSupport : Finset ℕ := pairSupport.attach.map productEmbedding
  have hProductSupportSubset : productSupport ⊆ Icc 1 level := by
    intro product hProduct
    change product ∈ pairSupport.attach.map productEmbedding at hProduct
    rw [Finset.mem_map] at hProduct
    obtain ⟨entry, hEntry, rfl⟩ := hProduct
    have hMembership := Finset.mem_sigma.mp entry.property
    have hOuter := mem_wCoprimeSquarefreeDivisorSupport.mp hMembership.1
    have hInner := Finset.mem_filter.mp hMembership.2
    have hDivisorPositive := (mem_divisorSupport.mp hOuter.1).1
    have hFactorInterval := Finset.mem_Icc.mp hInner.1
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hDivisorPositive hFactorInterval.1,
      (by
        have hBound :=
          (Nat.le_div_iff_mul_le hDivisorPositive).mp hFactorInterval.2
        change entry.1.1 * entry.1.2 ≤ level
        simpa only [Nat.mul_comm] using hBound)⟩
  have hMap :
      (∑ entry ∈ pairSupport,
          (entry.1 * entry.2 : ℝ)⁻¹ *
            fixedModulusTransformErrorEnvelope wModulus
              (level / (entry.1 * entry.2))) =
        ∑ product ∈ productSupport,
          (product : ℝ)⁻¹ *
            fixedModulusTransformErrorEnvelope wModulus
              (level / product) := by
    change (∑ entry ∈ pairSupport,
        (entry.1 * entry.2 : ℝ)⁻¹ *
          fixedModulusTransformErrorEnvelope wModulus
            (level / (entry.1 * entry.2))) =
      ∑ product ∈ pairSupport.attach.map productEmbedding,
        (product : ℝ)⁻¹ *
          fixedModulusTransformErrorEnvelope wModulus
            (level / product)
    rw [Finset.sum_map]
    calc
      _ = ∑ entry ∈ pairSupport.attach,
          (entry.1.1 * entry.1.2 : ℝ)⁻¹ *
            fixedModulusTransformErrorEnvelope wModulus
              (level / (entry.1.1 * entry.1.2)) :=
        (Finset.sum_attach pairSupport
          (fun entry =>
            (entry.1 * entry.2 : ℝ)⁻¹ *
              fixedModulusTransformErrorEnvelope wModulus
                (level / (entry.1 * entry.2)))).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro entry hEntry
        change _ = (productEmbedding.toFun entry : ℝ)⁻¹ *
          fixedModulusTransformErrorEnvelope wModulus
            (level / productEmbedding.toFun entry)
        rw [congrFun hProductEmbeddingToFun entry]
        simp only [Nat.cast_mul]
  rw [hMap]
  unfold reciprocalHarmonicConvolution
  apply Finset.sum_le_sum_of_subset_of_nonneg hProductSupportSubset
  intro product hProduct hNotProduct
  have hInterval := Finset.mem_Icc.mp hProduct
  have hQuotientPositive : 0 < level / product :=
    (Nat.le_div_iff_mul_le hInterval.1).mpr (by simpa using hInterval.2)
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg product))
    (fixedModulusTransformErrorEnvelope_nonnegative_of_pos
      wModulus hQuotientPositive)

theorem tendsto_varyingTransformErrorMass_div_log
    (wModulus : ℕ) [NeZero wModulus] :
    Tendsto
      (fun level : ℕ =>
        varyingTransformErrorMass level wModulus / Real.log level)
      atTop (𝓝 0) := by
  have hConvolution := tendsto_reciprocalHarmonicConvolution_div_log
    (error := fixedModulusTransformErrorEnvelope wModulus)
    (fun bound => by
      rcases bound with _ | bound
      · simp [fixedModulusTransformErrorEnvelope]
      · exact fixedModulusTransformErrorEnvelope_nonnegative_of_pos
          wModulus (Nat.succ_pos bound))
    (tendsto_fixedModulusTransformErrorEnvelope wModulus)
  apply squeeze_zero'
  · filter_upwards
      [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_gt_atTop 0)] with level hLog
    exact div_nonneg (varyingTransformErrorMass_nonnegative level wModulus) hLog.le
  · filter_upwards
      [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_gt_atTop 0)] with level hLog
    exact div_le_div_of_nonneg_right
      (varyingTransformErrorMass_le_logConvolution level wModulus) hLog.le
  · exact hConvolution

end Submission.SieveSelbergTransformErrorMass
