import Submission.ElevenExceptionalFinite

namespace Submission.SquarefreeElevenHigh

open NumberField
open scoped ZMod
open AddChar ZMod

def zeroEvenCheckEleven (S : Finset (ZMod 11)) : Bool :=
  !PeriodFinite.negationStableBool 11 S ||
    !(decide (S.card = 6)) || decide ((0 : ZMod 11) ∉ S)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem zeroEvenCertificateEleven :
    (PeriodFinite.candidateSets 11 5).all zeroEvenCheckEleven = true := by
  decide

lemma zero_not_mem_of_negationStable_card_six
    (S : Finset (ZMod 11)) (hneg : PeriodEnergy.NegationStable S)
    (hcard : S.card = 6) : (0 : ZMod 11) ∉ S := by
  have hchecked : zeroEvenCheckEleven S = true :=
    PeriodEnergy.List.mem_of_all_eq_true zeroEvenCertificateEleven
      (PeriodFinite.mem_candidateSets PeriodFinite.positive_cover_eleven.1
        PeriodFinite.positive_cover_eleven.2 S hneg)
  have hnegBool : PeriodFinite.negationStableBool 11 S = true := by
    apply PeriodEnergy.List.all_eq_true_of_forall
    intro r _
    simp only [decide_eq_true_eq]
    exact hneg r
  simp [zeroEvenCheckEleven, hnegBool, hcard] at hchecked
  exact hchecked

noncomputable def pairEval (z : ℂ) (x : ℤ × ℤ) : ℂ :=
  (x.1 : ℂ) + (x.2 : ℂ) * z

@[simp] lemma pairEval_zero (z : ℂ) : pairEval z (0, 0) = 0 := by
  simp [pairEval]

lemma pairEval_add (z : ℂ) (x y : ℤ × ℤ) :
    pairEval z (x + y) = pairEval z x + pairEval z y := by
  simp only [pairEval, Prod.fst_add, Prod.snd_add, Int.cast_add]
  ring

lemma pairEval_sum {I : Type*} [DecidableEq I]
    (z : ℂ) (S : Finset I) (f : I → ℤ × ℤ) :
    pairEval z (∑ x ∈ S, f x) = ∑ x ∈ S, pairEval z (f x) := by
  induction S using Finset.induction_on with
  | empty => simp [pairEval]
  | @insert a S ha ih => simp [ha, pairEval_add, ih]

lemma pairEval_fintype_sum {I : Type*} [Fintype I] [DecidableEq I]
    (z : ℂ) (f : I → ℤ × ℤ) :
    pairEval z (∑ x : I, f x) = ∑ x : I, pairEval z (f x) := by
  simpa using pairEval_sum z Finset.univ f

lemma pairEval_mul (z : ℂ) (hz : z ^ 2 = z - 1) (x y : ℤ × ℤ) :
    pairEval z (pairMul x y) = pairEval z x * pairEval z y := by
  simp only [pairEval, pairMul, Int.cast_sub, Int.cast_add, Int.cast_mul]
  ring_nf
  rw [hz]
  ring

lemma pairEval_normSq_cast (z : ℂ) (hz : z ^ 2 = z - 1)
    (hzstar : star z = 1 - z) (x : ℤ × ℤ) :
    ((Complex.normSq (pairEval z x) : ℝ) : ℂ) = (pairNorm x : ℤ) := by
  rw [Complex.normSq_eq_conj_mul_self]
  simp only [pairEval, map_add, map_mul, map_intCast, pairNorm,
    Int.cast_add, Int.cast_mul, Int.cast_pow]
  change (starRingEnd ℂ) z = 1 - z at hzstar
  rw [hzstar]
  ring_nf
  rw [hz]
  ring

lemma pairEval_normSq (z : ℂ) (hz : z ^ 2 = z - 1)
    (hzstar : star z = 1 - z) (x : ℤ × ℤ) :
    Complex.normSq (pairEval z x) = pairNorm x := by
  exact_mod_cast pairEval_normSq_cast z hz hzstar x

@[simp] lemma exceptionalConvolutionCount_zero
    (S : Finset (ZMod 11)) (r : ZMod 11) :
    exceptionalConvolutionCount S 0 r = if r = 0 then (1, 0) else (0, 0) := by
  rw [exceptionalConvolutionCount, exceptionalConvolutionCounts,
    List.getD_eq_getElem _ (0, 0) (by simpa using r.val_lt)]
  simp only [List.getElem_ofFn]
  simp only [ZMod.val_eq_zero]

@[simp] lemma exceptionalConvolutionCount_succ
    (S : Finset (ZMod 11)) (k : ℕ) (r : ZMod 11) :
    exceptionalConvolutionCount S (k + 1) r =
      ∑ s : ZMod 11, pairMul (exceptionalKernel S s)
        (exceptionalConvolutionCount S k (r - s)) := by
  rw [exceptionalConvolutionCount, exceptionalConvolutionCounts,
    List.getD_eq_getElem _ (0, 0) (by simpa using r.val_lt)]
  simp only [List.getElem_ofFn]
  apply Fintype.sum_congr
  intro s
  rw [exceptionalConvolutionCount]
  congr 3
  rw [ZMod.natCast_zmod_val]

lemma pairEval_exceptionalKernel
    (z : ℂ) (S : Finset (ZMod 11)) (hzero : (0 : ZMod 11) ∉ S)
    (r : ZMod 11) :
    pairEval z (exceptionalKernel S r) =
      (if r ∈ S then 1 else 0) + if r = 0 then z else 0 := by
  by_cases hr0 : r = 0
  · subst r
    simp [exceptionalKernel, hzero, pairEval]
  · by_cases hrS : r ∈ S <;> simp [exceptionalKernel, hr0, hrS, pairEval]

lemma fourier_exceptionalKernel
    {z ω : ℂ} (hω : IsPrimitiveRoot ω 11)
    (S : Finset (ZMod 11)) (hzero : (0 : ZMod 11) ∉ S)
    (q : ZMod 11) :
    (∑ r : ZMod 11,
        AddChar.zmodChar 11 hω.pow_eq_one (-(r * q)) *
          pairEval z (exceptionalKernel S r)) =
      PeriodEnergy.periodValue hω S q + z := by
  classical
  simp_rw [pairEval_exceptionalKernel z S hzero, mul_add]
  rw [Finset.sum_add_distrib]
  simp [PeriodEnergy.periodValue]

lemma fourier_exceptionalConvolutionCount
    {z ω : ℂ} (hω : IsPrimitiveRoot ω 11)
    (hz : z ^ 2 = z - 1) (S : Finset (ZMod 11))
    (hzero : (0 : ZMod 11) ∉ S) (q : ZMod 11) (k : ℕ) :
    (∑ r : ZMod 11,
        AddChar.zmodChar 11 hω.pow_eq_one (-(r * q)) *
          pairEval z (exceptionalConvolutionCount S k r)) =
      (PeriodEnergy.periodValue hω S q + z) ^ k := by
  classical
  let χ : AddChar (ZMod 11) ℂ :=
    AddChar.zmodChar 11 hω.pow_eq_one
  induction k with
  | zero =>
      change (∑ r : ZMod 11, χ (-(r * q)) *
        pairEval z (exceptionalConvolutionCount S 0 r)) = 1
      calc
        (∑ r : ZMod 11, χ (-(r * q)) *
            pairEval z (exceptionalConvolutionCount S 0 r)) =
            χ (-((0 : ZMod 11) * q)) * pairEval z (1, 0) := by
              apply Fintype.sum_eq_single 0
              intro r hr
              rw [exceptionalConvolutionCount_zero]
              simp [hr, pairEval]
        _ = 1 := by simp [pairEval]
  | succ k ih =>
      have hshift (s : ZMod 11) :
          (∑ r : ZMod 11, χ (-(r * q)) *
              pairEval z (exceptionalConvolutionCount S k (r - s))) =
            χ (-(s * q)) *
              ∑ r : ZMod 11, χ (-(r * q)) *
                pairEval z (exceptionalConvolutionCount S k r) := by
        rw [← Equiv.sum_comp (Equiv.addRight s)]
        rw [Finset.mul_sum]
        apply Fintype.sum_congr
        intro r
        change χ (-((r + s) * q)) *
            pairEval z (exceptionalConvolutionCount S k (r + s - s)) = _
        rw [show r + s - s = r by abel]
        rw [show -((r + s) * q) = -(s * q) + -(r * q) by ring]
        rw [map_add_eq_mul]
        ring
      rw [pow_succ, ← ih]
      simp only [exceptionalConvolutionCount_succ]
      simp_rw [pairEval_fintype_sum, pairEval_mul z hz]
      calc
        (∑ r : ZMod 11, χ (-(r * q)) *
            ∑ s : ZMod 11,
              pairEval z (exceptionalKernel S s) *
                pairEval z (exceptionalConvolutionCount S k (r - s))) =
            ∑ r : ZMod 11, ∑ s : ZMod 11,
              χ (-(r * q)) *
                (pairEval z (exceptionalKernel S s) *
                  pairEval z (exceptionalConvolutionCount S k (r - s))) := by
                    apply Fintype.sum_congr
                    intro r
                    rw [Finset.mul_sum]
        _ = ∑ s : ZMod 11, ∑ r : ZMod 11,
              χ (-(r * q)) *
                (pairEval z (exceptionalKernel S s) *
                  pairEval z (exceptionalConvolutionCount S k (r - s))) := by
                    rw [Finset.sum_comm]
        _ = ∑ s : ZMod 11, pairEval z (exceptionalKernel S s) *
              (∑ r : ZMod 11, χ (-(r * q)) *
                pairEval z (exceptionalConvolutionCount S k (r - s))) := by
                    apply Fintype.sum_congr
                    intro s
                    rw [Finset.mul_sum]
                    apply Fintype.sum_congr
                    intro r
                    ring
        _ = ∑ s : ZMod 11, pairEval z (exceptionalKernel S s) *
              (χ (-(s * q)) *
                ∑ r : ZMod 11, χ (-(r * q)) *
                  pairEval z (exceptionalConvolutionCount S k r)) := by
                    apply Fintype.sum_congr
                    intro s
                    rw [hshift s]
        _ = (∑ s : ZMod 11, χ (-(s * q)) *
              pairEval z (exceptionalKernel S s)) *
                ∑ r : ZMod 11, χ (-(r * q)) *
                  pairEval z (exceptionalConvolutionCount S k r) := by
                    rw [Finset.sum_mul]
                    apply Fintype.sum_congr
                    intro s
                    ring
        _ = (PeriodEnergy.periodValue hω S q + z) *
                ∑ r : ZMod 11,
                  AddChar.zmodChar 11 hω.pow_eq_one (-(r * q)) *
                    pairEval z (exceptionalConvolutionCount S k r) := by
                    rw [fourier_exceptionalKernel hω S hzero q]
      ring

lemma exceptional_value_zero_normSq
    {z ω : ℂ} (hω : IsPrimitiveRoot ω 11)
    (hz : z ^ 2 = z - 1) (hzstar : star z = 1 - z)
    (S : Finset (ZMod 11)) (hcard : S.card = 5) :
    Complex.normSq (PeriodEnergy.periodValue hω S 0 + z) = 31 := by
  have hvalue : PeriodEnergy.periodValue hω S 0 + z = pairEval z (5, 1) := by
    simp [PeriodEnergy.periodValue_zero, hcard, pairEval]
  rw [hvalue, pairEval_normSq z hz hzstar]
  norm_num [pairNorm]

lemma sum_exceptional_value_normSq
    {z ω : ℂ} (hω : IsPrimitiveRoot ω 11)
    (hz : z ^ 2 = z - 1) (hzstar : star z = 1 - z)
    (S : Finset (ZMod 11)) (hzero : (0 : ZMod 11) ∉ S)
    (hcard : S.card = 5) :
    ∑ q : ZMod 11,
        Complex.normSq (PeriodEnergy.periodValue hω S q + z) = 66 := by
  let Φ : ZMod 11 → ℂ := fun r => pairEval z (exceptionalKernel S r)
  have hparseval := Cassels.sum_normSq_zmodChar hω Φ
  simp_rw [show ∀ q : ZMod 11,
      (∑ r : ZMod 11,
        AddChar.zmodChar 11 hω.pow_eq_one (-(r * q)) * Φ r) =
          PeriodEnergy.periodValue hω S q + z from
    fun q => fourier_exceptionalKernel hω S hzero q] at hparseval
  have hcoeff : ∑ r : ZMod 11, Complex.normSq (Φ r) = 6 := by
    simp_rw [show ∀ r : ZMod 11,
      Complex.normSq (Φ r) = pairNorm (exceptionalKernel S r) from
        fun r => pairEval_normSq z hz hzstar (exceptionalKernel S r)]
    have hkernel (r : ZMod 11) :
        pairNorm (exceptionalKernel S r) =
          if r ∈ insert 0 S then 1 else 0 := by
      by_cases hr0 : r = 0
      · subst r
        simp [exceptionalKernel, pairNorm]
      · by_cases hrS : r ∈ S <;>
          simp [exceptionalKernel, pairNorm, hr0, hrS]
    simp_rw [hkernel]
    push_cast
    change (∑ r : ZMod 11,
      if r ∈ insert 0 S then (1 : ℝ) else 0) = 6
    have hfilter :
        (Finset.univ.filter fun r : ZMod 11 => r ∈ insert 0 S) =
          insert 0 S := by
      ext r
      simp
    calc
      (∑ r : ZMod 11, if r ∈ insert 0 S then (1 : ℝ) else 0) =
          ∑ r ∈ insert 0 S, (1 : ℝ) := by
            rw [← hfilter]
            simp
      _ = 6 := by simp [hzero, hcard]
  rw [hcoeff] at hparseval
  norm_num at hparseval ⊢
  exact hparseval

lemma sum_exceptional_value_normSq_pow_eleven
    {z ω : ℂ} (hω : IsPrimitiveRoot ω 11)
    (hz : z ^ 2 = z - 1) (hzstar : star z = 1 - z)
    (S : Finset (ZMod 11)) (hzero : (0 : ZMod 11) ∉ S) :
    ∑ q : ZMod 11,
        Complex.normSq (PeriodEnergy.periodValue hω S q + z) ^ 11 =
      (11 : ℝ) * exceptionalEnergy S := by
  let Φ : ZMod 11 → ℂ := fun r =>
    pairEval z (exceptionalConvolutionCount S 11 r)
  have hparseval := Cassels.sum_normSq_zmodChar hω Φ
  have hvalue (q : ZMod 11) :
      (∑ r : ZMod 11,
        AddChar.zmodChar 11 hω.pow_eq_one (-(r * q)) * Φ r) =
          (PeriodEnergy.periodValue hω S q + z) ^ 11 := by
    simpa only [Φ] using
      fourier_exceptionalConvolutionCount hω hz S hzero q 11
  simp_rw [hvalue, PeriodHigher.normSq_pow] at hparseval
  calc
    ∑ q : ZMod 11,
        Complex.normSq (PeriodEnergy.periodValue hω S q + z) ^ 11 =
        (11 : ℝ) * ∑ r : ZMod 11, Complex.normSq (Φ r) := hparseval
    _ = (11 : ℝ) * exceptionalEnergy S := by
      congr 1
      rw [exceptionalEnergy]
      push_cast
      apply Fintype.sum_congr
      intro r
      dsimp only [Φ, exceptionalConvolutionCount]
      exact pairEval_normSq z hz hzstar _

lemma sum_exceptional_good_value_normSq
    {z ω : ℂ} (hω : IsPrimitiveRoot ω 11)
    (hz : z ^ 2 = z - 1) (hzstar : star z = 1 - z)
    (S : Finset (ZMod 11)) (hzero : (0 : ZMod 11) ∉ S)
    (hcard : S.card = 5) :
    ∑ q ∈ (Finset.univ : Finset (ZMod 11)).erase 0,
        Complex.normSq (PeriodEnergy.periodValue hω S q + z) = 35 := by
  have htotal := sum_exceptional_value_normSq hω hz hzstar S hzero hcard
  have hsplit := Finset.sum_erase_add
    (s := (Finset.univ : Finset (ZMod 11)))
    (f := fun q => Complex.normSq (PeriodEnergy.periodValue hω S q + z))
    (Finset.mem_univ (0 : ZMod 11))
  rw [exceptional_value_zero_normSq hω hz hzstar S hcard] at hsplit
  linarith

lemma sum_exceptional_good_value_normSq_pow_eleven
    {z ω : ℂ} (hω : IsPrimitiveRoot ω 11)
    (hz : z ^ 2 = z - 1) (hzstar : star z = 1 - z)
    (S : Finset (ZMod 11)) (hzero : (0 : ZMod 11) ∉ S)
    (hcard : S.card = 5) :
    ∑ q ∈ (Finset.univ : Finset (ZMod 11)).erase 0,
        Complex.normSq (PeriodEnergy.periodValue hω S q + z) ^ 11 =
      (11 : ℝ) * exceptionalEnergy S - 31 ^ 11 := by
  have htotal :=
    sum_exceptional_value_normSq_pow_eleven hω hz hzstar S hzero
  have hsplit := Finset.sum_erase_add
    (s := (Finset.univ : Finset (ZMod 11)))
    (f := fun q =>
      Complex.normSq (PeriodEnergy.periodValue hω S q + z) ^ 11)
    (Finset.mem_univ (0 : ZMod 11))
  rw [exceptional_value_zero_normSq hω hz hzstar S hcard] at hsplit
  nlinarith

theorem exceptional_period_norm_not_all_lt
    {z ω : ℂ} (hω : IsPrimitiveRoot ω 11)
    (hz : z ^ 2 = z - 1) (hzstar : star z = 1 - z)
    (S : Finset (ZMod 11))
    (hskew : ∀ r : ZMod 11, r ∈ S ↔ r ≠ 0 ∧ -r ∉ S)
    (hcard : S.card = 5) :
    ¬∀ q : ZMod 11, q ≠ 0 →
      ‖PeriodEnergy.periodValue hω S q + z‖ < (76 : ℝ) / 33 := by
  intro hupper
  let T : Finset (ZMod 11) := Finset.univ.erase 0
  let x : ZMod 11 → ℝ := fun q =>
    Complex.normSq (PeriodEnergy.periodValue hω S q + z)
  have hzero : (0 : ZMod 11) ∉ S := by
    intro h0
    exact (hskew 0).1 h0 |>.1 rfl
  have hsecond : ∑ q ∈ T, x q = 35 := by
    simpa only [T, x] using
      sum_exceptional_good_value_normSq hω hz hzstar S hzero hcard
  have hhigher : ∑ q ∈ T, x q ^ 11 =
      (11 : ℝ) * exceptionalEnergy S - 31 ^ 11 := by
    simpa only [T, x] using
      sum_exceptional_good_value_normSq_pow_eleven
        hω hz hzstar S hzero hcard
  have hexists : ∃ q ∈ T, 0 < x q := by
    by_contra h
    push Not at h
    have hall (q : ZMod 11) (hq : q ∈ T) : x q = 0 := by
      apply le_antisymm
      · exact h q hq
      · exact Complex.normSq_nonneg _
    have : ∑ q ∈ T, x q = 0 := by
      apply Finset.sum_eq_zero
      intro q hq
      exact hall q hq
    linarith
  have hpoint_le (q : ZMod 11) (hq : q ∈ T) :
      x q ^ 11 ≤ ((76 : ℝ) / 33) ^ 20 * x q := by
    have hq0 : q ≠ 0 := Finset.ne_of_mem_erase hq
    have hxnonneg : 0 ≤ x q := Complex.normSq_nonneg _
    have hxupper : x q < ((76 : ℝ) / 33) ^ 2 := by
      have hn := hupper q hq0
      dsimp [x]
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg (PeriodEnergy.periodValue hω S q + z)]
    have hp := pow_le_pow_left₀ hxnonneg hxupper.le 10
    calc
      x q ^ 11 = x q ^ 10 * x q := by ring
      _ ≤ (((76 : ℝ) / 33) ^ 2) ^ 10 * x q :=
        mul_le_mul_of_nonneg_right hp hxnonneg
      _ = ((76 : ℝ) / 33) ^ 20 * x q := by ring
  have hsum_lt : ∑ q ∈ T, x q ^ 11 <
      ∑ q ∈ T, ((76 : ℝ) / 33) ^ 20 * x q := by
    apply Finset.sum_lt_sum hpoint_le
    obtain ⟨q, hq, hxpos⟩ := hexists
    refine ⟨q, hq, ?_⟩
    have hxupper : x q < ((76 : ℝ) / 33) ^ 2 := by
      have hn := hupper q (Finset.ne_of_mem_erase hq)
      dsimp [x]
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg (PeriodEnergy.periodValue hω S q + z)]
    have hp : x q ^ 10 < (((76 : ℝ) / 33) ^ 2) ^ 10 :=
      pow_lt_pow_left₀ hxupper hxpos.le (by norm_num)
    calc
      x q ^ 11 = x q ^ 10 * x q := by ring
      _ < (((76 : ℝ) / 33) ^ 2) ^ 10 * x q :=
        mul_lt_mul_of_pos_right hp hxpos
      _ = ((76 : ℝ) / 33) ^ 20 * x q := by ring
  rw [hhigher, ← Finset.mul_sum, hsecond] at hsum_lt
  have hcleared :
      (33 ^ 20 : ℝ) * ((11 : ℝ) * exceptionalEnergy S - 31 ^ 11) <
        (76 ^ 20 : ℝ) * 35 := by
    norm_num at hsum_lt ⊢
    nlinarith
  have hcertificate := exceptional_threshold_of_skew_half S hskew hcard
  have hcertificate_real :
      (76 ^ 20 : ℝ) * 35 ≤
        (33 ^ 20 : ℝ) * ((11 : ℝ) * exceptionalEnergy S - 31 ^ 11) := by
    exact_mod_cast hcertificate
  linarith

lemma partition_pair_count_lt_seventy_eight
    {K : Type*} [Field K]
    (coeff : ZMod 11 → K) (moment : ZMod 11 → ZMod 11 → ℝ)
    (D B : Finset (ZMod 11)) (hBD : B ⊆ D)
    (hcross : ∀ x ∈ (Finset.univ \ D : Finset (ZMod 11)),
      ∀ y ∈ D, coeff x ≠ coeff y)
    (hpart : ∀ x ∈ B, ∀ y ∈ D \ B, coeff x ≠ coeff y)
    (heach : ∀ r s : ZMod 11, coeff r ≠ coeff s → 1 ≤ moment r s)
    (hnonneg : ∀ r s : ZMod 11, 0 ≤ moment r s)
    (htotal : (∑ r : ZMod 11, ∑ s : ZMod 11, moment r s) < 78) :
    2 * (11 - D.card) * D.card +
        2 * B.card * (D.card - B.card) < 78 := by
  classical
  let C : Finset (ZMod 11) := Finset.univ \ D
  let R : Finset (ZMod 11) := D \ B
  let P : Finset (ZMod 11 × ZMod 11) := C.product D ∪ D.product C
  let Q : Finset (ZMod 11 × ZMod 11) := B.product R ∪ R.product B
  let U : Finset (ZMod 11 × ZMod 11) := P ∪ Q
  have hCD : Disjoint C D := Finset.sdiff_disjoint
  have hBR : Disjoint B R := Finset.disjoint_sdiff
  have hCcard : C.card = 11 - D.card := by
    dsimp [C]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D),
      Finset.card_univ, ZMod.card]
  have hRcard : R.card = D.card - B.card := by
    dsimp [R]
    rw [Finset.card_sdiff_of_subset hBD]
  have hPcard : P.card = 2 * C.card * D.card :=
    Cassels.card_cross_pairs C D hCD
  have hQcard : Q.card = 2 * B.card * R.card :=
    Cassels.card_cross_pairs B R hBR
  have hPQ : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro z hzP hzQ
    rcases Finset.mem_union.mp hzP with hzP | hzP <;>
      rcases Finset.mem_union.mp hzQ with hzQ | hzQ
    · exact (Finset.disjoint_left.mp hCD
        (Finset.mem_product.mp hzP).1 (hBD (Finset.mem_product.mp hzQ).1)).elim
    · exact (Finset.disjoint_left.mp hCD
        (Finset.mem_product.mp hzP).1
          (Finset.mem_sdiff.mp (Finset.mem_product.mp hzQ).1).1).elim
    · exact (Finset.disjoint_left.mp hCD
        (Finset.mem_product.mp hzP).2
          (Finset.mem_sdiff.mp (Finset.mem_product.mp hzQ).2).1).elim
    · exact (Finset.disjoint_left.mp hCD
        (Finset.mem_product.mp hzP).2 (hBD (Finset.mem_product.mp hzQ).2)).elim
  have hUcard : U.card = 2 * (11 - D.card) * D.card +
      2 * B.card * (D.card - B.card) := by
    dsimp [U]
    rw [Finset.card_union_of_disjoint hPQ, hPcard, hQcard, hCcard, hRcard]
  have hUdiff (z : ZMod 11 × ZMod 11) (hz : z ∈ U) :
      coeff z.1 ≠ coeff z.2 := by
    rcases Finset.mem_union.mp hz with hzP | hzQ
    · rcases Finset.mem_union.mp hzP with hz | hz
      · exact hcross z.1 (Finset.mem_product.mp hz).1
          z.2 (Finset.mem_product.mp hz).2
      · exact (hcross z.2 (Finset.mem_product.mp hz).2
          z.1 (Finset.mem_product.mp hz).1).symm
    · rcases Finset.mem_union.mp hzQ with hz | hz
      · exact hpart z.1 (Finset.mem_product.mp hz).1
          z.2 (Finset.mem_product.mp hz).2
      · exact (hpart z.2 (Finset.mem_product.mp hz).2
          z.1 (Finset.mem_product.mp hz).1).symm
  have hlower : (U.card : ℝ) ≤
      ∑ r : ZMod 11, ∑ s : ZMod 11, moment r s := by
    simpa using Cassels.sum_pairwise_lower_of_subset moment U 1
      (fun z hz => heach z.1 z.2 (hUdiff z hz)) hnonneg
  rw [hUcard] at hlower
  exact_mod_cast hlower.trans_lt htotal

lemma sum_cross_pairs_eq_constant
    {I : Type*} [DecidableEq I]
    (moment : I → I → ℝ) (A B : Finset I) (hAB : Disjoint A B)
    (v : ℝ)
    (hforward : ∀ a ∈ A, ∀ b ∈ B, moment a b = v)
    (hbackward : ∀ b ∈ B, ∀ a ∈ A, moment b a = v) :
    ∑ z ∈ A.product B ∪ B.product A, moment z.1 z.2 =
      2 * A.card * B.card * v := by
  have hprod : Disjoint (A.product B) (B.product A) := by
    rw [Finset.disjoint_left]
    intro z hzAB hzBA
    exact (Finset.disjoint_left.mp hAB
      (Finset.mem_product.mp hzAB).1 (Finset.mem_product.mp hzBA).1).elim
  rw [Finset.sum_union hprod]
  rw [Finset.product_eq_sprod,
    Finset.sum_product A B (fun z => moment z.1 z.2),
    Finset.product_eq_sprod,
    Finset.sum_product B A (fun z => moment z.1 z.2)]
  have hfirst : ∑ a ∈ A, ∑ b ∈ B, moment a b =
      A.card * B.card * v := by
    calc
      ∑ a ∈ A, ∑ b ∈ B, moment a b =
          ∑ _a ∈ A, ∑ _b ∈ B, v := by
            apply Finset.sum_congr rfl
            intro a ha
            apply Finset.sum_congr rfl
            intro b hb
            exact hforward a ha b hb
      _ = A.card * B.card * v := by simp; ring
  have hsecond : ∑ b ∈ B, ∑ a ∈ A, moment b a =
      A.card * B.card * v := by
    calc
      ∑ b ∈ B, ∑ a ∈ A, moment b a =
          ∑ _b ∈ B, ∑ _a ∈ A, v := by
            apply Finset.sum_congr rfl
            intro b hb
            apply Finset.sum_congr rfl
            intro a ha
            exact hbackward b hb a ha
      _ = A.card * B.card * v := by simp; ring
  rw [hfirst, hsecond]
  ring

lemma cross_pairs_pairwise_disjoint
    {I : Type*} [DecidableEq I] (A B C : Finset I)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    Disjoint (A.product B ∪ B.product A) (A.product C ∪ C.product A) ∧
      Disjoint (A.product B ∪ B.product A) (B.product C ∪ C.product B) ∧
      Disjoint (A.product C ∪ C.product A) (B.product C ∪ C.product B) := by
  have hleft (X Y U V : Finset I) (hXU : Disjoint X U) :
      Disjoint (X.product Y) (U.product V) := by
    rw [Finset.disjoint_left]
    intro z hzXY hzUV
    have hzXY' := Finset.mem_product.mp hzXY
    have hzUV' := Finset.mem_product.mp hzUV
    exact (Finset.disjoint_left.mp hXU hzXY'.1 hzUV'.1).elim
  have hright (X Y U V : Finset I) (hYV : Disjoint Y V) :
      Disjoint (X.product Y) (U.product V) := by
    rw [Finset.disjoint_left]
    intro z hzXY hzUV
    have hzXY' := Finset.mem_product.mp hzXY
    have hzUV' := Finset.mem_product.mp hzUV
    exact (Finset.disjoint_left.mp hYV hzXY'.2 hzUV'.2).elim
  constructor
  · rw [Finset.disjoint_union_left, Finset.disjoint_union_right,
      Finset.disjoint_union_right]
    exact ⟨⟨hright A B A C hBC, hleft A B C A hAC⟩,
      hleft B A A C hAB.symm, hleft B A C A hBC⟩
  constructor
  · rw [Finset.disjoint_union_left, Finset.disjoint_union_right,
      Finset.disjoint_union_right]
    exact ⟨⟨hleft A B B C hAB, hleft A B C B hAC⟩,
      hright B A B C hAC, hleft B A C B hBC⟩
  · rw [Finset.disjoint_union_left, Finset.disjoint_union_right,
      Finset.disjoint_union_right]
    exact ⟨⟨hleft A C B C hAB, hleft A C C B hAC⟩,
      hleft C A B C hBC.symm, hright C A C B hAB⟩

lemma exceptional_partition_of_card_six
    {K : Type*} [Field K] [DecidableEq K]
    (coeff : ZMod 11 → K) (r₀ : ZMod 11) (D : Finset (ZMod 11))
    (hDdef : D = Finset.univ.filter fun r => coeff r ≠ coeff r₀)
    (hDcard : D.card = 6)
    (hneg : ∀ r s : ZMod 11,
      coeff (-r) = coeff (-s) ↔ coeff r = coeff s)
    (hne : coeff (-r₀) ≠ coeff r₀) :
    let C : Finset (ZMod 11) := Finset.univ \ D
    let N : Finset (ZMod 11) := PeriodEnergy.dilate (-1) C
    C.card = 5 ∧ N.card = 5 ∧ Disjoint C N ∧ N ⊆ D ∧
      D \ N = {0} ∧
      (∀ r ∈ C, coeff r = coeff r₀) ∧
      (∀ r, r ∈ N ↔ coeff r = coeff (-r₀)) := by
  classical
  letI : NeZero 11 := ⟨by norm_num⟩
  letI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  let C : Finset (ZMod 11) := Finset.univ \ D
  let N : Finset (ZMod 11) := PeriodEnergy.dilate (-1) C
  have hCcard : C.card = 5 := by
    dsimp [C]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D),
      Finset.card_univ, ZMod.card, hDcard]
  have hbase (r : ZMod 11) (hr : r ∈ C) : coeff r = coeff r₀ := by
    have hrD : r ∉ D := (Finset.mem_sdiff.mp hr).2
    rw [hDdef] at hrD
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, not_ne_iff] using hrD
  have hsupport (r : ZMod 11) (hr : r ∈ D) : coeff r ≠ coeff r₀ := by
    rw [hDdef] at hr
    exact (Finset.mem_filter.mp hr).2
  have hNcard : N.card = 5 := by
    rw [show N.card = C.card from
      PeriodOrbit.dilate_card_eq (-1 : ZMod 11) (by norm_num) C, hCcard]
  have hNmem (r : ZMod 11) : r ∈ N ↔ coeff r = coeff (-r₀) := by
    constructor
    · intro hr
      obtain ⟨s, hsC, hsr⟩ := Finset.mem_image.mp hr
      have hrs : r = -s := by simpa only [neg_one_mul] using hsr.symm
      rw [hrs]
      exact (hneg s r₀).mpr (hbase s hsC)
    · intro hr
      apply Finset.mem_image.mpr
      refine ⟨-r, ?_, by simp⟩
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      intro hnrD
      apply hsupport (-r) hnrD
      simpa using (hneg r (-r₀)).mpr hr
  have hCN : Disjoint C N := by
    rw [Finset.disjoint_left]
    intro x hxC hxN
    exact hne ((hNmem x).mp hxN |>.symm.trans (hbase x hxC))
  have hND : N ⊆ D := by
    intro x hxN
    by_contra hxD
    have hxC : x ∈ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxD⟩
    exact (Finset.disjoint_left.mp hCN hxC hxN).elim
  let T : Finset (ZMod 11) := D \ N
  have hTcard : T.card = 1 := by
    dsimp [T]
    rw [Finset.card_sdiff_of_subset hND, hDcard, hNcard]
  have hTneg : PeriodEnergy.NegationStable T := by
    have hforward (r : ZMod 11) (hr : -r ∈ T) : r ∈ T := by
      have hrD : -r ∈ D := (Finset.mem_sdiff.mp hr).1
      have hrN : -r ∉ N := (Finset.mem_sdiff.mp hr).2
      apply Finset.mem_sdiff.mpr
      constructor
      · by_contra hrnotD
        have hre : coeff r = coeff r₀ := by
          rw [hDdef] at hrnotD
          simpa only [Finset.mem_filter, Finset.mem_univ, true_and,
            not_ne_iff] using hrnotD
        apply hrN
        apply (hNmem (-r)).2
        simpa only [neg_neg] using (hneg r r₀).mpr hre
      · intro hrmemN
        have hre : coeff r = coeff (-r₀) := (hNmem r).1 hrmemN
        apply hsupport (-r) hrD
        simpa only [neg_neg] using (hneg r (-r₀)).mpr hre
    intro r
    constructor
    · exact hforward r
    · intro hr
      have := hforward (-r) (by simpa using hr)
      simpa using this
  have hTzero : T = {0} :=
    Cassels.neg_stable_finset_card_one (p := 11) (by norm_num) T hTneg hTcard
  exact ⟨hCcard, hNcard, hCN, hND, by simpa only [T] using hTzero,
    hbase, hNmem⟩

theorem base_neg_of_support_card_seven
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 11)]
    [IsCyclotomicExtension {11 * m} ℚ K]
    (hpm : Nat.Coprime 11 m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range 11,
        IsCyclotomicExtension.zeta (11 * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart 11 r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (11 * m) ℚ K ^ 11) = β)
    (ι : K →+* ℂ)
    (hM : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ u : K ≃ₐ[ℚ] K, ‖ι (u β)‖ ^ 2 < (39 : ℝ) / 10)
    (r₀ : ZMod 11) (D : Finset (ZMod 11))
    (hDdef : D = Finset.univ.filter fun r =>
      Cassels.squarefreeCoeff (K := K) 11 m f r ≠
        Cassels.squarefreeCoeff (K := K) 11 m f r₀)
    (hDcard : D.card = 7)
    (hneg : ∀ r s : ZMod 11,
      Cassels.squarefreeCoeff (K := K) 11 m f (-r) =
          Cassels.squarefreeCoeff (K := K) 11 m f (-s) ↔
        Cassels.squarefreeCoeff (K := K) 11 m f r =
          Cassels.squarefreeCoeff (K := K) 11 m f s) :
    Cassels.squarefreeCoeff (K := K) 11 m f (-r₀) =
      Cassels.squarefreeCoeff (K := K) 11 m f r₀ := by
  classical
  letI : NeZero 11 := ⟨by norm_num⟩
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {11 * m} ℚ K
  let G := K ≃ₐ[ℚ] K
  let coeff : ZMod 11 → K := Cassels.squarefreeCoeff (K := K) 11 m f
  let moment : ZMod 11 → ZMod 11 → ℝ := fun r s =>
    (Fintype.card G : ℝ)⁻¹ *
      ∑ u : G, ‖ι (u (coeff r - coeff s))‖ ^ 2
  let M : ℝ := (Fintype.card G : ℝ)⁻¹ * ∑ u : G, ‖ι (u β)‖ ^ 2
  have htotal : 2 * ((11 : ℝ) - 1) * M =
      ∑ r : ZMod 11, ∑ s : ZMod 11, moment r s := by
    dsimp only [G, coeff, moment, M]
    convert Cassels.squarefree_absolute_moment_pairwise 11 m hpm f hβ ι using 1
    all_goals norm_num
  have htotal_lt :
      (∑ r : ZMod 11, ∑ s : ZMod 11, moment r s) < 78 := by
    rw [← htotal]
    change M < (39 : ℝ) / 10 at hM
    norm_num
    linarith
  have heach (r s : ZMod 11) (hrs : coeff r ≠ coeff s) :
      1 ≤ moment r s := by
    exact OrbitMoments.one_le_absolute_second_moment
      ((Cassels.squarefreeCoeff_isIntegral (K := K) 11 m f r).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) 11 m f s))
      (sub_ne_zero.mpr hrs) ι
  have hnonneg (r s : ZMod 11) : 0 ≤ moment r s := by
    dsimp [moment]
    positivity
  let C : Finset (ZMod 11) := Finset.univ \ D
  have hCcard : C.card = 4 := by
    dsimp [C]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D),
      Finset.card_univ, ZMod.card, hDcard]
  have hbase (r : ZMod 11) (hr : r ∈ C) : coeff r = coeff r₀ := by
    have hrD : r ∉ D := (Finset.mem_sdiff.mp hr).2
    rw [hDdef] at hrD
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, not_ne_iff,
      coeff] using hrD
  have hsupport (r : ZMod 11) (hr : r ∈ D) : coeff r ≠ coeff r₀ := by
    rw [hDdef] at hr
    simpa only [coeff] using (Finset.mem_filter.mp hr).2
  have hcross : ∀ x ∈ C, ∀ y ∈ D, coeff x ≠ coeff y := by
    intro x hx y hy hxy
    exact (hsupport y hy) (hxy.symm.trans (hbase x hx))
  let N : Finset (ZMod 11) := PeriodEnergy.dilate (-1) C
  have hNcard : N.card = 4 := by
    rw [show N.card = C.card from
      PeriodOrbit.dilate_card_eq (-1 : ZMod 11) (by norm_num) C, hCcard]
  have hNmem (r : ZMod 11) : r ∈ N ↔ coeff r = coeff (-r₀) := by
    constructor
    · intro hr
      obtain ⟨s, hsC, hsr⟩ := Finset.mem_image.mp hr
      have hrs : r = -s := by simpa only [neg_one_mul] using hsr.symm
      rw [hrs]
      exact (hneg s r₀).mpr (hbase s hsC)
    · intro hr
      apply Finset.mem_image.mpr
      refine ⟨-r, ?_, by simp⟩
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      intro hnrD
      apply hsupport (-r) hnrD
      simpa using (hneg r (-r₀)).mpr hr
  by_contra hne
  have hCN : Disjoint C N := by
    rw [Finset.disjoint_left]
    intro x hxC hxN
    exact hne ((hNmem x).mp hxN |>.symm.trans (hbase x hxC))
  have hND : N ⊆ D := by
    intro x hxN
    by_contra hxD
    have hxC : x ∈ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxD⟩
    exact (Finset.disjoint_left.mp hCN hxC hxN).elim
  have hpart : ∀ x ∈ N, ∀ y ∈ D \ N, coeff x ≠ coeff y := by
    intro x hxN y hyR hxy
    have hyN : y ∈ N :=
      (hNmem y).mpr (hxy.symm.trans ((hNmem x).mp hxN))
    exact (Finset.mem_sdiff.mp hyR).2 hyN
  have hbound := partition_pair_count_lt_seventy_eight
    coeff moment D N hND (by simpa only [C] using hcross) hpart
    heach hnonneg htotal_lt
  rw [hDcard, hNcard] at hbound
  norm_num at hbound

set_option maxHeartbeats 4000000 in
theorem base_neg_of_support_card_six
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 11)]
    [IsCyclotomicExtension {11 * m} ℚ K]
    (hpm : Nat.Coprime 11 m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range 11,
        IsCyclotomicExtension.zeta (11 * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart 11 r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (11 * m) ℚ K ^ 11) = β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_upper : house β < (76 : ℝ) / 33)
    (ι : K →+* ℂ)
    (hM : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ u : K ≃ₐ[ℚ] K, ‖ι (u β)‖ ^ 2 < (39 : ℝ) / 10)
    (r₀ : ZMod 11) (D : Finset (ZMod 11))
    (hDdef : D = Finset.univ.filter fun r =>
      Cassels.squarefreeCoeff (K := K) 11 m f r ≠
        Cassels.squarefreeCoeff (K := K) 11 m f r₀)
    (hDcard : D.card = 6)
    (hneg : ∀ r s : ZMod 11,
      Cassels.squarefreeCoeff (K := K) 11 m f (-r) =
          Cassels.squarefreeCoeff (K := K) 11 m f (-s) ↔
        Cassels.squarefreeCoeff (K := K) 11 m f r =
          Cassels.squarefreeCoeff (K := K) 11 m f s) :
    Cassels.squarefreeCoeff (K := K) 11 m f (-r₀) =
      Cassels.squarefreeCoeff (K := K) 11 m f r₀ := by
  classical
  letI : NeZero 11 := ⟨by norm_num⟩
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {11 * m} ℚ K
  let G := K ≃ₐ[ℚ] K
  let coeff : ZMod 11 → K := Cassels.squarefreeCoeff (K := K) 11 m f
  let moment : ZMod 11 → ZMod 11 → ℝ := fun r s =>
    (Fintype.card G : ℝ)⁻¹ *
      ∑ u : G, ‖ι (u (coeff r - coeff s))‖ ^ 2
  let M : ℝ := (Fintype.card G : ℝ)⁻¹ * ∑ u : G, ‖ι (u β)‖ ^ 2
  have htotal : 2 * ((11 : ℝ) - 1) * M =
      ∑ r : ZMod 11, ∑ s : ZMod 11, moment r s := by
    dsimp only [G, coeff, moment, M]
    convert Cassels.squarefree_absolute_moment_pairwise 11 m hpm f hβ ι using 1
    all_goals norm_num
  have htotal_lt :
      (∑ r : ZMod 11, ∑ s : ZMod 11, moment r s) < 78 := by
    rw [← htotal]
    change M < (39 : ℝ) / 10 at hM
    norm_num
    linarith
  have hnonneg (r s : ZMod 11) : 0 ≤ moment r s := by
    dsimp [moment]
    positivity
  have hsymm (r s : ZMod 11) : moment r s = moment s r := by
    dsimp [moment]
    congr 1
    apply Finset.sum_congr rfl
    intro u _
    rw [show coeff r - coeff s = -(coeff s - coeff r) by ring,
      map_neg, map_neg, norm_neg]
  have heach (r s : ZMod 11) (hrs : coeff r ≠ coeff s) :
      1 ≤ moment r s := by
    exact OrbitMoments.one_le_absolute_second_moment
      ((Cassels.squarefreeCoeff_isIntegral (K := K) 11 m f r).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) 11 m f s))
      (sub_ne_zero.mpr hrs) ι
  by_contra hne'
  have hne : coeff (-r₀) ≠ coeff r₀ := by
    simpa only [coeff] using hne'
  let C : Finset (ZMod 11) := Finset.univ \ D
  let N : Finset (ZMod 11) := PeriodEnergy.dilate (-1) C
  obtain ⟨hCcard, hNcard, hCN, hND, hDNzero, hbase, hNmem⟩ :=
    exceptional_partition_of_card_six coeff r₀ D
      (by simpa only [coeff] using hDdef) hDcard
      (by simpa only [coeff] using hneg) hne
  have hzeroT : (0 : ZMod 11) ∈ D \ N := by
    rw [hDNzero]
    simp
  have hzeroD : (0 : ZMod 11) ∈ D := (Finset.mem_sdiff.mp hzeroT).1
  have hzeroN : (0 : ZMod 11) ∉ N := (Finset.mem_sdiff.mp hzeroT).2
  let Z : Finset (ZMod 11) := {0}
  have hCZ : Disjoint C Z := by
    rw [Finset.disjoint_left]
    intro x hxC hxZ
    have hx0 : x = 0 := Finset.mem_singleton.mp hxZ
    subst x
    exact (Finset.mem_sdiff.mp hxC).2 hzeroD
  have hNZ : Disjoint N Z := by
    rw [Finset.disjoint_left]
    intro x hxN hxZ
    exact hzeroN (Finset.mem_singleton.mp hxZ ▸ hxN)
  let P : Finset (ZMod 11 × ZMod 11) := C.product N ∪ N.product C
  let Q : Finset (ZMod 11 × ZMod 11) := C.product Z ∪ Z.product C
  let R : Finset (ZMod 11 × ZMod 11) := N.product Z ∪ Z.product N
  have hPsum : ∑ z ∈ P, moment z.1 z.2 =
      50 * moment (-r₀) r₀ := by
    have hforward : ∀ a ∈ C, ∀ b ∈ N,
        moment a b = moment (-r₀) r₀ := by
      intro a ha b hb
      calc
        moment a b = moment b a := hsymm a b
        _ = moment (-r₀) r₀ := by
          dsimp [moment]
          rw [(hNmem b).1 hb, hbase a ha]
    have hbackward : ∀ b ∈ N, ∀ a ∈ C,
        moment b a = moment (-r₀) r₀ := by
      intro b hb a ha
      dsimp [moment]
      rw [(hNmem b).1 hb, hbase a ha]
    have hs := sum_cross_pairs_eq_constant moment C N hCN
      (moment (-r₀) r₀) hforward hbackward
    change ∑ z ∈ C.product N ∪ N.product C, moment z.1 z.2 = _
    rw [hCcard, hNcard] at hs
    norm_num at hs ⊢
    exact hs
  have hQsum : ∑ z ∈ Q, moment z.1 z.2 =
      10 * moment 0 r₀ := by
    have hforward : ∀ a ∈ C, ∀ b ∈ Z,
        moment a b = moment 0 r₀ := by
      intro a ha b hb
      have hb0 : b = 0 := Finset.mem_singleton.mp hb
      subst b
      calc
        moment a 0 = moment 0 a := hsymm a 0
        _ = moment 0 r₀ := by
          dsimp [moment]
          rw [hbase a ha]
    have hbackward : ∀ b ∈ Z, ∀ a ∈ C,
        moment b a = moment 0 r₀ := by
      intro b hb a ha
      have hb0 : b = 0 := Finset.mem_singleton.mp hb
      subst b
      dsimp [moment]
      rw [hbase a ha]
    have hs := sum_cross_pairs_eq_constant moment C Z hCZ
      (moment 0 r₀) hforward hbackward
    change ∑ z ∈ C.product Z ∪ Z.product C, moment z.1 z.2 = _
    rw [hCcard] at hs
    norm_num [Z] at hs ⊢
    exact hs
  have hRsum : ∑ z ∈ R, moment z.1 z.2 =
      10 * moment 0 (-r₀) := by
    have hforward : ∀ a ∈ N, ∀ b ∈ Z,
        moment a b = moment 0 (-r₀) := by
      intro a ha b hb
      have hb0 : b = 0 := Finset.mem_singleton.mp hb
      subst b
      calc
        moment a 0 = moment 0 a := hsymm a 0
        _ = moment 0 (-r₀) := by
          dsimp [moment]
          rw [(hNmem a).1 ha]
    have hbackward : ∀ b ∈ Z, ∀ a ∈ N,
        moment b a = moment 0 (-r₀) := by
      intro b hb a ha
      have hb0 : b = 0 := Finset.mem_singleton.mp hb
      subst b
      dsimp [moment]
      rw [(hNmem a).1 ha]
    have hs := sum_cross_pairs_eq_constant moment N Z hNZ
      (moment 0 (-r₀)) hforward hbackward
    change ∑ z ∈ N.product Z ∪ Z.product N, moment z.1 z.2 = _
    rw [hNcard] at hs
    norm_num [Z] at hs ⊢
    exact hs
  obtain ⟨hPQ, hPR, hQR⟩ := cross_pairs_pairwise_disjoint C N Z hCN hCZ hNZ
  let U : Finset (ZMod 11 × ZMod 11) := (P ∪ Q) ∪ R
  have hPQR : Disjoint (P ∪ Q) R :=
    Finset.disjoint_union_left.mpr ⟨hPR, hQR⟩
  have hUsum : ∑ z ∈ U, moment z.1 z.2 =
      50 * moment (-r₀) r₀ +
        10 * moment 0 r₀ + 10 * moment 0 (-r₀) := by
    dsimp [U]
    rw [Finset.sum_union hPQR, Finset.sum_union hPQ, hPsum, hQsum, hRsum]
  have hUle : ∑ z ∈ U, moment z.1 z.2 ≤
      ∑ r : ZMod 11, ∑ s : ZMod 11, moment r s := by
    calc
      ∑ z ∈ U, moment z.1 z.2 ≤
          ∑ z ∈ (Finset.univ : Finset (ZMod 11 × ZMod 11)),
            moment z.1 z.2 := by
              apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              intro z _ _
              exact hnonneg z.1 z.2
      _ = ∑ r : ZMod 11, ∑ s : ZMod 11, moment r s := by
        rw [Fintype.sum_prod_type]
  rw [hUsum] at hUle
  have hbudget : 50 * moment (-r₀) r₀ +
      10 * moment 0 r₀ + 10 * moment 0 (-r₀) < 78 :=
    hUle.trans_lt htotal_lt
  have hmu_neg : moment 0 (-r₀) = moment 0 r₀ := by
    have h := Cassels.squarefreeCoeff_sub_moment_neg_eq_of_real
      11 m hpm f hβ hβ_real ι 0 r₀
    simpa only [moment, coeff, G, neg_zero] using h
  have hzeroSupport : coeff 0 ≠ coeff r₀ := by
    rw [hDdef] at hzeroD
    simpa only [coeff] using (Finset.mem_filter.mp hzeroD).2
  have hzeroNeg : coeff 0 ≠ coeff (-r₀) := by
    intro h
    exact hzeroN ((hNmem 0).2 h)
  have hdeltaLower : 1 ≤ moment (-r₀) r₀ := heach _ _ hne
  have hzeroLower : 1 ≤ moment 0 r₀ := heach _ _ hzeroSupport
  have hzeroNegLower : 1 ≤ moment 0 (-r₀) := heach _ _ hzeroNeg
  have hdeltaLt : moment (-r₀) r₀ < (3 : ℝ) / 2 := by
    nlinarith
  have hzeroLt : moment 0 r₀ < (3 : ℝ) / 2 := by
    rw [hmu_neg] at hbudget
    nlinarith
  have hzeroNegLt : moment 0 (-r₀) < (3 : ℝ) / 2 := by
    rw [hmu_neg]
    exact hzeroLt
  let δ : K := coeff (-r₀) - coeff r₀
  let d₀ : K := coeff 0 - coeff r₀
  let e : K := coeff 0 - coeff (-r₀)
  have hδne : δ ≠ 0 := sub_ne_zero.mpr hne
  have hd₀ne : d₀ ≠ 0 := sub_ne_zero.mpr hzeroSupport
  have hene : e ≠ 0 := sub_ne_zero.mpr hzeroNeg
  have hδroot : IsOfFinOrder δ := by
    apply Cassels.isOfFinOrder_of_absolute_moment_lt_three_halves (11 * m)
      ((Cassels.squarefreeCoeff_isIntegral (K := K) 11 m f (-r₀)).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) 11 m f r₀)) hδne ι
    simpa only [δ, moment, coeff, G] using hdeltaLt
  have hd₀root : IsOfFinOrder d₀ := by
    apply Cassels.isOfFinOrder_of_absolute_moment_lt_three_halves (11 * m)
      ((Cassels.squarefreeCoeff_isIntegral (K := K) 11 m f 0).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) 11 m f r₀)) hd₀ne ι
    simpa only [d₀, moment, coeff, G] using hzeroLt
  have heroot : IsOfFinOrder e := by
    apply Cassels.isOfFinOrder_of_absolute_moment_lt_three_halves (11 * m)
      ((Cassels.squarefreeCoeff_isIntegral (K := K) 11 m f 0).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) 11 m f (-r₀))) hene ι
    simpa only [e, moment, coeff, G] using hzeroNegLt
  have heq : e = d₀ - δ := by
    dsimp [e, d₀, δ]
    ring
  have hroot_normSq {v : K} (hv : IsOfFinOrder v) :
      Complex.normSq (ι v) = 1 := by
    rw [Complex.normSq_eq_norm_sq]
    obtain ⟨k, hk, hvk⟩ := isOfFinOrder_iff_pow_eq_one.mp hv
    have hp : (ι v) ^ k = 1 := by rw [← map_pow, hvk, map_one]
    rw [Complex.norm_eq_one_of_pow_eq_one hp hk.ne']
    norm_num
  have hδnormSq : Complex.normSq (ι δ) = 1 := hroot_normSq hδroot
  have hd₀normSq : Complex.normSq (ι d₀) = 1 := hroot_normSq hd₀root
  have hδnorm : ‖ι δ‖ = 1 := by
    rw [Complex.normSq_eq_norm_sq] at hδnormSq
    nlinarith [norm_nonneg (ι δ)]
  have hstar (r : ZMod 11) :
      star (ι (coeff r - coeff r₀)) =
        ι (coeff (-r) - coeff (-r₀)) := by
    have h := Cassels.star_embedding_squarefreeCoeff_sub_eq_neg_of_real
      11 m hpm f hβ hβ_real ι r r₀
    simpa only [coeff] using h
  have hstarδ : star (ι δ) = -ι δ := by
    have h := hstar (-r₀)
    simp only [neg_neg] at h
    rw [show coeff (-r₀) - coeff r₀ = δ by rfl,
      show coeff r₀ - coeff (-r₀) = -δ by dsimp [δ]; ring,
      map_neg] at h
    exact h
  have hstard₀ : star (ι d₀) = ι e := by
    have h := hstar 0
    simpa only [neg_zero, d₀, e] using h
  let z : ℂ := ι d₀ / ι δ
  have hδembed_ne : ι δ ≠ 0 := by
    intro h
    apply hδne
    exact ι.injective (by simpa using h)
  have hzstar : star z = 1 - z := by
    dsimp [z]
    change (starRingEnd ℂ) (ι d₀ / ι δ) = _
    change (starRingEnd ℂ) (ι d₀) = ι e at hstard₀
    change (starRingEnd ℂ) (ι δ) = -ι δ at hstarδ
    rw [map_div₀, hstard₀, hstarδ, heq, map_sub]
    field_simp
    ring
  have hznormSq : Complex.normSq z = 1 := by
    dsimp [z]
    rw [Complex.normSq_div, hd₀normSq, hδnormSq]
    norm_num
  have hzprod : star z * z = 1 := by
    change (starRingEnd ℂ) z * z = 1
    rw [← Complex.normSq_eq_conj_mul_self]
    exact_mod_cast hznormSq
  have hz : z ^ 2 = z - 1 := by
    rw [hzstar] at hzprod
    linear_combination -hzprod
  have hDunion : N ∪ {0} = D := by
    have h := Finset.union_sdiff_of_subset hND
    rw [hDNzero] at h
    exact h
  have hdiff (r : ZMod 11) : coeff r - coeff r₀ =
      if r ∈ N then δ else if r = 0 then d₀ else 0 := by
    by_cases hrN : r ∈ N
    · rw [if_pos hrN, (hNmem r).1 hrN]
    · rw [if_neg hrN]
      by_cases hr0 : r = 0
      · subst r
        simp only [if_pos, d₀]
      · rw [if_neg hr0]
        have hrD : r ∉ D := by
          rw [← hDunion]
          simp [hrN, hr0]
        have hrC : r ∈ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hrD⟩
        rw [hbase r hrC, sub_self]
  have hcoeff_eval (r : ZMod 11) :
      ι (coeff r - coeff r₀) =
        ι δ * pairEval z (exceptionalKernel N r) := by
    rw [hdiff r]
    by_cases hr0 : r = 0
    · subst r
      simp only [hzeroN, if_false, if_pos, exceptionalKernel, pairEval]
      dsimp [z]
      field_simp
      ring
    · by_cases hrN : r ∈ N
      · simp [exceptionalKernel, hr0, hrN, pairEval]
      · simp [exceptionalKernel, hr0, hrN, pairEval]
  let ω : ℂ := Cassels.phaseRoot 11 m ι
  have hω : IsPrimitiveRoot ω 11 := Cassels.phaseRoot_isPrimitive 11 m ι
  have hphase_upper (q : ZMod 11) (hq : q ≠ 0) :
      ‖PeriodEnergy.periodValue hω N q + z‖ < (76 : ℝ) / 33 := by
    obtain ⟨hk, hphase⟩ :=
      SquarefreeLargeOrbit.embedding_shifted_squarefreePhaseAut_eq_difference_fourier
        11 m hpm f hβ ι r₀ q hq
    have hfourier :
        (∑ r : ZMod 11,
          AddChar.zmodChar 11 hω.pow_eq_one (-(r * q)) *
            ι (coeff r - coeff r₀)) =
          ι δ * (PeriodEnergy.periodValue hω N q + z) := by
      simp_rw [hcoeff_eval]
      calc
        (∑ r : ZMod 11,
          AddChar.zmodChar 11 hω.pow_eq_one (-(r * q)) *
            (ι δ * pairEval z (exceptionalKernel N r))) =
            ∑ r : ZMod 11, ι δ *
              (AddChar.zmodChar 11 hω.pow_eq_one (-(r * q)) *
                pairEval z (exceptionalKernel N r)) := by
                  apply Fintype.sum_congr
                  intro r
                  ring
        _ = ι δ * ∑ r : ZMod 11,
              AddChar.zmodChar 11 hω.pow_eq_one (-(r * q)) *
                pairEval z (exceptionalKernel N r) := by
                  rw [Finset.mul_sum]
        _ = ι δ * (PeriodEnergy.periodValue hω N q + z) := by
          rw [fourier_exceptionalKernel hω N hzeroN q]
    have hphase' :
        ι (Cassels.squarefreePhaseAut 11 m hpm
          (q + Cassels.excludedPhase 11 m) hk β) =
            ι δ * (PeriodEnergy.periodValue hω N q + z) := by
      rw [hphase]
      simpa only [coeff, ω] using hfourier
    have hn := Helpers.embedding_norm_lt_of_house_lt hβ_upper
      (ι.comp (Cassels.squarefreePhaseAut 11 m hpm
        (q + Cassels.excludedPhase 11 m) hk).toRingHom)
    change ‖ι (Cassels.squarefreePhaseAut 11 m hpm
      (q + Cassels.excludedPhase 11 m) hk β)‖ < (76 : ℝ) / 33 at hn
    rw [hphase', norm_mul, hδnorm, one_mul] at hn
    exact hn
  exact (exceptional_period_norm_not_all_lt hω hz hzstar N
    (fun r => by
      constructor
      · intro hrN
        refine ⟨?_, ?_⟩
        · intro hr0
          subst r
          exact hzeroN hrN
        · intro hnegN
          have hsC : -r ∈ C := by
            obtain ⟨s, hsC, hsr⟩ := Finset.mem_image.mp hrN
            have hrs : r = -s := by simpa only [neg_one_mul] using hsr.symm
            simpa only [hrs, neg_neg] using hsC
          exact (Finset.disjoint_left.mp hCN hsC hnegN).elim
      · rintro ⟨hr0, hnegN⟩
        by_contra hrN
        have hrD : r ∉ D := by
          rw [← hDunion]
          simp [hrN, hr0]
        have hrC : r ∈ C :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hrD⟩
        apply hnegN
        exact Finset.mem_image.mpr ⟨r, hrC, by simp⟩) hNcard) hphase_upper

lemma unequal_pair_card_lower_of_nonconstant
    {I A : Type*} [DecidableEq I] [DecidableEq A]
    (coeff : I → A) (D : Finset I) (n lower : ℕ)
    (hDcard : D.card = n)
    (hmin : ∀ k : ℕ, 0 < k → k < n → lower ≤ 2 * k * (n - k))
    (hnonconstant : ¬∀ r ∈ D, ∀ s ∈ D, coeff r = coeff s) :
    lower ≤ ((D.product D).filter fun z => coeff z.1 ≠ coeff z.2).card := by
  classical
  push Not at hnonconstant
  obtain ⟨x, hxD, y, hyD, hxy⟩ := hnonconstant
  let E : Finset I := D.filter fun r => coeff r = coeff x
  let R : Finset I := D \ E
  let P : Finset (I × I) := E.product R ∪ R.product E
  have hED : E ⊆ D := Finset.filter_subset _ _
  have hxE : x ∈ E := Finset.mem_filter.mpr ⟨hxD, rfl⟩
  have hyE : y ∉ E := by
    intro hy
    exact hxy (Finset.mem_filter.mp hy).2.symm
  have hEpos : 0 < E.card := Finset.card_pos.mpr ⟨x, hxE⟩
  have hElt : E.card < n := by
    rw [← hDcard]
    apply Finset.card_lt_card
    exact Finset.ssubset_iff_subset_ne.mpr
      ⟨hED, fun h => hyE (h.symm ▸ hyD)⟩
  have hRcard : R.card = n - E.card := by
    dsimp [R]
    rw [Finset.card_sdiff_of_subset hED, hDcard]
  have hER : Disjoint E R := by
    dsimp [R]
    exact Finset.disjoint_sdiff
  have hPcard : P.card = 2 * E.card * (n - E.card) := by
    change (E.product R ∪ R.product E).card = _
    rw [Cassels.card_cross_pairs E R hER, hRcard]
  have hPsub : P ⊆
      (D.product D).filter fun z => coeff z.1 ≠ coeff z.2 := by
    intro z hz
    apply Finset.mem_filter.mpr
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨hzE, hzR⟩ := Finset.mem_product.mp hz
      refine ⟨Finset.mem_product.mpr
        ⟨hED hzE, (Finset.mem_sdiff.mp hzR).1⟩, ?_⟩
      intro heq
      exact (Finset.mem_sdiff.mp hzR).2
        (Finset.mem_filter.mpr
          ⟨(Finset.mem_sdiff.mp hzR).1,
            heq.symm.trans (Finset.mem_filter.mp hzE).2⟩)
    · obtain ⟨hzR, hzE⟩ := Finset.mem_product.mp hz
      refine ⟨Finset.mem_product.mpr
        ⟨(Finset.mem_sdiff.mp hzR).1, hED hzE⟩, ?_⟩
      intro heq
      exact (Finset.mem_sdiff.mp hzR).2
        (Finset.mem_filter.mpr
          ⟨(Finset.mem_sdiff.mp hzR).1,
            heq.trans (Finset.mem_filter.mp hzE).2⟩)
  calc
    lower ≤ 2 * E.card * (n - E.card) := hmin E.card hEpos hElt
    _ = P.card := hPcard.symm
    _ ≤ ((D.product D).filter fun z => coeff z.1 ≠ coeff z.2).card :=
      Finset.card_le_card hPsub

lemma cross_and_internal_pair_card_le
    {I A : Type*} [DecidableEq I] [DecidableEq A]
    (coeff : I → A) (D B : Finset I) (hBD : B ⊆ D)
    (hcross : ∀ x ∈ B, ∀ y ∈ D \ B, coeff x ≠ coeff y) :
    2 * B.card * (D.card - B.card) +
        (((D \ B).product (D \ B)).filter fun z =>
          coeff z.1 ≠ coeff z.2).card ≤
      ((D.product D).filter fun z => coeff z.1 ≠ coeff z.2).card := by
  classical
  let R : Finset I := D \ B
  let P : Finset (I × I) := B.product R ∪ R.product B
  let T : Finset (I × I) :=
    (R.product R).filter fun z => coeff z.1 ≠ coeff z.2
  have hBR : Disjoint B R := by
    dsimp [R]
    exact Finset.disjoint_sdiff
  have hRcard : R.card = D.card - B.card := by
    dsimp [R]
    rw [Finset.card_sdiff_of_subset hBD]
  have hPcard : P.card = 2 * B.card * (D.card - B.card) := by
    change (B.product R ∪ R.product B).card = _
    rw [Cassels.card_cross_pairs B R hBR, hRcard]
  have hPT : Disjoint P T := by
    rw [Finset.disjoint_left]
    intro z hzP hzT
    have hzTR := Finset.mem_product.mp (Finset.mem_filter.mp hzT).1
    rcases Finset.mem_union.mp hzP with hz | hz
    · exact (Finset.disjoint_left.mp hBR (Finset.mem_product.mp hz).1 hzTR.1).elim
    · exact (Finset.disjoint_left.mp hBR (Finset.mem_product.mp hz).2 hzTR.2).elim
  have hUsub : P ∪ T ⊆
      (D.product D).filter fun z => coeff z.1 ≠ coeff z.2 := by
    intro z hz
    apply Finset.mem_filter.mpr
    rcases Finset.mem_union.mp hz with hzP | hzT
    · rcases Finset.mem_union.mp hzP with hz | hz
      · obtain ⟨hzB, hzR⟩ := Finset.mem_product.mp hz
        exact ⟨Finset.mem_product.mpr
          ⟨hBD hzB, (Finset.mem_sdiff.mp hzR).1⟩,
          hcross z.1 hzB z.2 hzR⟩
      · obtain ⟨hzR, hzB⟩ := Finset.mem_product.mp hz
        exact ⟨Finset.mem_product.mpr
          ⟨(Finset.mem_sdiff.mp hzR).1, hBD hzB⟩,
          Ne.symm (hcross z.2 hzB z.1 hzR)⟩
    · have hzTf := Finset.mem_filter.mp hzT
      have hzR := Finset.mem_product.mp hzTf.1
      exact ⟨Finset.mem_product.mpr
        ⟨(Finset.mem_sdiff.mp hzR.1).1, (Finset.mem_sdiff.mp hzR.2).1⟩,
        hzTf.2⟩
  have hcard := Finset.card_le_card hUsub
  rw [Finset.card_union_of_disjoint hPT, hPcard] at hcard
  simpa only [R, T] using hcard

theorem support_budget_of_base_neg
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 11)]
    [IsCyclotomicExtension {11 * m} ℚ K]
    (hpm : Nat.Coprime 11 m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range 11,
        IsCyclotomicExtension.zeta (11 * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart 11 r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (11 * m) ℚ K ^ 11) = β)
    (ι : K →+* ℂ)
    (hM : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ u : K ≃ₐ[ℚ] K, ‖ι (u β)‖ ^ 2 < (39 : ℝ) / 10)
    (r₀ : ZMod 11) (D : Finset (ZMod 11))
    (hDdef : D = Finset.univ.filter fun r =>
      Cassels.squarefreeCoeff (K := K) 11 m f r ≠
        Cassels.squarefreeCoeff (K := K) 11 m f r₀)
    (hneg : ∀ r s : ZMod 11,
      Cassels.squarefreeCoeff (K := K) 11 m f (-r) =
          Cassels.squarefreeCoeff (K := K) 11 m f (-s) ↔
        Cassels.squarefreeCoeff (K := K) 11 m f r =
          Cassels.squarefreeCoeff (K := K) 11 m f s)
    (hbase_neg : Cassels.squarefreeCoeff (K := K) 11 m f (-r₀) =
      Cassels.squarefreeCoeff (K := K) 11 m f r₀) :
    let coeff : ZMod 11 → K := Cassels.squarefreeCoeff (K := K) 11 m f
    let moment : ZMod 11 → ZMod 11 → ℝ := fun r s =>
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
        ∑ u : K ≃ₐ[ℚ] K, ‖ι (u (coeff r - coeff s))‖ ^ 2
    let μ : ZMod 11 → ℝ := fun r => moment r r₀
    let Q : Finset (ZMod 11 × ZMod 11) :=
      (D.product D).filter fun z => coeff z.1 ≠ coeff z.2
    let C : Finset (ZMod 11) := Finset.univ \ D
    PeriodEnergy.NegationStable D ∧
      2 * (C.card : ℝ) * (∑ r ∈ D, μ r) +
        ∑ z ∈ Q, moment z.1 z.2 < 78 := by
  classical
  letI : NeZero 11 := ⟨by norm_num⟩
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {11 * m} ℚ K
  let G := K ≃ₐ[ℚ] K
  let coeff : ZMod 11 → K := Cassels.squarefreeCoeff (K := K) 11 m f
  let moment : ZMod 11 → ZMod 11 → ℝ := fun r s =>
    (Fintype.card G : ℝ)⁻¹ *
      ∑ u : G, ‖ι (u (coeff r - coeff s))‖ ^ 2
  let μ : ZMod 11 → ℝ := fun r => moment r r₀
  let Q : Finset (ZMod 11 × ZMod 11) :=
    (D.product D).filter fun z => coeff z.1 ≠ coeff z.2
  let C : Finset (ZMod 11) := Finset.univ \ D
  let M : ℝ := (Fintype.card G : ℝ)⁻¹ * ∑ u : G, ‖ι (u β)‖ ^ 2
  have htotal : 2 * ((11 : ℝ) - 1) * M =
      ∑ r : ZMod 11, ∑ s : ZMod 11, moment r s := by
    dsimp only [G, coeff, moment, M]
    convert Cassels.squarefree_absolute_moment_pairwise 11 m hpm f hβ ι using 1
    all_goals norm_num
  have htotal_lt :
      (∑ r : ZMod 11, ∑ s : ZMod 11, moment r s) < 78 := by
    rw [← htotal]
    change M < (39 : ℝ) / 10 at hM
    norm_num
    linarith
  have hnonneg (r s : ZMod 11) : 0 ≤ moment r s := by
    dsimp [moment]
    positivity
  have hsymm (r s : ZMod 11) : moment r s = moment s r := by
    dsimp [moment]
    congr 1
    apply Finset.sum_congr rfl
    intro u _
    rw [show coeff r - coeff s = -(coeff s - coeff r) by ring,
      map_neg, map_neg, norm_neg]
  have hCD : Disjoint C D := Finset.sdiff_disjoint
  have hbase (r : ZMod 11) (hr : r ∈ C) : coeff r = coeff r₀ := by
    have hrD : r ∉ D := (Finset.mem_sdiff.mp hr).2
    rw [hDdef] at hrD
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, not_ne_iff,
      coeff] using hrD
  have hDneg : PeriodEnergy.NegationStable D := by
    intro r
    rw [hDdef]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have heq : coeff (-r) = coeff (-r₀) ↔ coeff r = coeff r₀ := by
      simpa only [coeff] using hneg r r₀
    rw [show coeff (-r₀) = coeff r₀ by simpa only [coeff] using hbase_neg]
      at heq
    exact not_congr heq
  let P : Finset (ZMod 11 × ZMod 11) := C.product D ∪ D.product C
  have hPdisjoint : Disjoint (C.product D) (D.product C) := by
    rw [Finset.disjoint_left]
    intro z hzCD hzDC
    obtain ⟨hzC, -⟩ := Finset.mem_product.mp hzCD
    obtain ⟨hzD, -⟩ := Finset.mem_product.mp hzDC
    exact (Finset.disjoint_left.mp hCD hzC hzD).elim
  have hPsum : ∑ z ∈ P, moment z.1 z.2 =
      2 * (C.card : ℝ) * ∑ r ∈ D, μ r := by
    have hfirst : ∑ z ∈ C.product D, moment z.1 z.2 =
        (C.card : ℝ) * ∑ r ∈ D, μ r := by
      rw [Finset.product_eq_sprod,
        Finset.sum_product C D (fun z => moment z.1 z.2)]
      calc
        ∑ x ∈ C, ∑ y ∈ D, moment x y =
            ∑ _x ∈ C, ∑ y ∈ D, μ y := by
              apply Finset.sum_congr rfl
              intro x hx
              apply Finset.sum_congr rfl
              intro y _
              rw [hsymm]
              dsimp [moment, μ]
              rw [hbase x hx]
        _ = (C.card : ℝ) * ∑ y ∈ D, μ y := by simp
    have hsecond : ∑ z ∈ D.product C, moment z.1 z.2 =
        (C.card : ℝ) * ∑ r ∈ D, μ r := by
      rw [Finset.product_eq_sprod,
        Finset.sum_product D C (fun z => moment z.1 z.2)]
      calc
        ∑ x ∈ D, ∑ y ∈ C, moment x y =
            ∑ x ∈ D, ∑ _y ∈ C, μ x := by
              apply Finset.sum_congr rfl
              intro x _
              apply Finset.sum_congr rfl
              intro y hy
              dsimp [moment, μ]
              rw [hbase y hy]
        _ = (C.card : ℝ) * ∑ x ∈ D, μ x := by
              simp [Finset.mul_sum]
    change ∑ z ∈ C.product D ∪ D.product C, moment z.1 z.2 = _
    rw [Finset.sum_union hPdisjoint, hfirst, hsecond]
    ring
  have hPQ : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro z hzP hzQ
    have hzDD := Finset.mem_product.mp (Finset.mem_filter.mp hzQ).1
    rcases Finset.mem_union.mp hzP with hz | hz
    · obtain ⟨hzC, -⟩ := Finset.mem_product.mp hz
      exact (Finset.disjoint_left.mp hCD hzC hzDD.1).elim
    · obtain ⟨-, hzC⟩ := Finset.mem_product.mp hz
      exact (Finset.disjoint_left.mp hCD hzC hzDD.2).elim
  have hPQtotal :
      (∑ z ∈ P, moment z.1 z.2) + ∑ z ∈ Q, moment z.1 z.2 ≤
        ∑ r : ZMod 11, ∑ s : ZMod 11, moment r s := by
    rw [← Finset.sum_union hPQ]
    calc
      ∑ z ∈ P ∪ Q, moment z.1 z.2 ≤
          ∑ z ∈ (Finset.univ : Finset (ZMod 11 × ZMod 11)),
            moment z.1 z.2 := by
              apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              intro z _ _
              exact hnonneg z.1 z.2
      _ = ∑ r : ZMod 11, ∑ s : ZMod 11, moment r s := by
        rw [Fintype.sum_prod_type]
  refine ⟨hDneg, ?_⟩
  rw [hPsum] at hPQtotal
  exact hPQtotal.trans_lt htotal_lt

lemma exists_small_uniform_fiber_partition
    {A : Type*} [DecidableEq A] (coeff : ZMod 11 → A)
    (D : Finset (ZMod 11))
    (hDcard : D.card = 6 ∨ D.card = 7)
    (hQlt : ((D.product D).filter fun z =>
      coeff z.1 ≠ coeff z.2).card < if D.card = 6 then 18 else 22)
    (hnonconstant : ¬∀ r ∈ D, ∀ s ∈ D, coeff r = coeff s) :
    ∃ x ∈ D,
      let B := D.filter fun r => coeff r = coeff x
      let R := D \ B
      (B.card = 1 ∨ B.card = 2) ∧
        (∀ r ∈ R, coeff r = coeff x → False) ∧
        (∀ r ∈ R, ∀ s ∈ R, coeff r = coeff s) := by
  classical
  push Not at hnonconstant
  obtain ⟨x₀, hx₀D, y₀, hy₀D, hxy⟩ := hnonconstant
  let B₀ : Finset (ZMod 11) := D.filter fun r => coeff r = coeff x₀
  let B₁ : Finset (ZMod 11) := D.filter fun r => coeff r = coeff y₀
  have hx₀B : x₀ ∈ B₀ := Finset.mem_filter.mpr ⟨hx₀D, rfl⟩
  have hy₀B : y₀ ∈ B₁ := Finset.mem_filter.mpr ⟨hy₀D, rfl⟩
  obtain ⟨x, hxD, hxsmall⟩ : ∃ x ∈ D,
      (D.filter fun r => coeff r = coeff x).card ≤ 3 := by
    by_cases hsmall : B₀.card ≤ 3
    · exact ⟨x₀, hx₀D, by simpa only [B₀] using hsmall⟩
    · refine ⟨y₀, hy₀D, ?_⟩
      have hsub : B₁ ⊆ D \ B₀ := by
        intro r hr
        apply Finset.mem_sdiff.mpr
        refine ⟨(Finset.mem_filter.mp hr).1, ?_⟩
        intro hrB₀
        exact hxy ((Finset.mem_filter.mp hrB₀).2.symm.trans
          (Finset.mem_filter.mp hr).2)
      have hle := Finset.card_le_card hsub
      have hdiff : (D \ B₀).card = D.card - B₀.card := by
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
      rw [hdiff] at hle
      rcases hDcard with hcard | hcard
      · have : B₁.card ≤ 2 := by omega
        exact (by simpa only [B₁] using this.trans (by norm_num))
      · have : B₁.card ≤ 3 := by omega
        simpa only [B₁] using this
  let B : Finset (ZMod 11) := D.filter fun r => coeff r = coeff x
  let R : Finset (ZMod 11) := D \ B
  have hxB : x ∈ B := Finset.mem_filter.mpr ⟨hxD, rfl⟩
  have hBpos : 0 < B.card := Finset.card_pos.mpr ⟨x, hxB⟩
  have hBsmall : B.card ≤ 3 := by simpa only [B] using hxsmall
  have hBD : B ⊆ D := Finset.filter_subset _ _
  have hRcard : R.card = D.card - B.card := by
    dsimp [R]
    rw [Finset.card_sdiff_of_subset hBD]
  have hcross : ∀ a ∈ B, ∀ b ∈ D \ B, coeff a ≠ coeff b := by
    intro a ha b hb hab
    exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr
      ⟨(Finset.mem_sdiff.mp hb).1,
        hab.symm.trans (Finset.mem_filter.mp ha).2⟩)
  have hcombined := cross_and_internal_pair_card_le coeff D B hBD hcross
  have hBcases : B.card = 1 ∨ B.card = 2 ∨ B.card = 3 := by omega
  have hBcard : B.card = 1 ∨ B.card = 2 := by
    rcases hBcases with hB | hB | hB
    · exact Or.inl hB
    · exact Or.inr hB
    · exfalso
      rcases hDcard with hDcard | hDcard
      · rw [hDcard, hB] at hcombined
        simp only [if_pos hDcard] at hQlt
        omega
      · rw [hDcard, hB] at hcombined
        simp only [if_neg (by omega : D.card ≠ 6)] at hQlt
        omega
  have hRdifferent (r : ZMod 11) (hrR : r ∈ R) : coeff r = coeff x → False := by
    intro hre
    exact (Finset.mem_sdiff.mp hrR).2
      (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hrR).1, hre⟩)
  have hRuniform : ∀ r ∈ R, ∀ s ∈ R, coeff r = coeff s := by
    by_contra hnot
    let T : Finset (ZMod 11 × ZMod 11) :=
      (R.product R).filter fun z => coeff z.1 ≠ coeff z.2
    let Q : Finset (ZMod 11 × ZMod 11) :=
      (D.product D).filter fun z => coeff z.1 ≠ coeff z.2
    have hlower : (if R.card = 4 then 6 else if R.card = 5 then 8 else 10) ≤
        T.card := by
      apply unequal_pair_card_lower_of_nonconstant coeff R R.card
      · rfl
      · intro k hk hkn
        by_cases hfour : R.card = 4
        · rw [hfour] at hkn ⊢
          norm_num
          interval_cases k <;> norm_num at hk hkn ⊢
        · by_cases hfive : R.card = 5
          · rw [hfive] at hkn ⊢
            norm_num
            interval_cases k <;> norm_num at hk hkn ⊢
          · have hsix : R.card = 6 := by
              rcases hDcard with hDcard | hDcard <;>
                rcases hBcard with hBcard | hBcard <;> omega
            rw [hsix] at hkn ⊢
            norm_num
            interval_cases k <;> norm_num at hk hkn ⊢
      · exact hnot
    have hcombined' : 2 * B.card * (D.card - B.card) + T.card ≤ Q.card := by
      simpa only [T, R, Q] using hcombined
    have hQlt' : Q.card < if D.card = 6 then 18 else 22 := by
      simpa only [Q] using hQlt
    rcases hDcard with hDcard | hDcard <;>
      rcases hBcard with hBcard | hBcard
    · rw [hRcard, hDcard, hBcard] at hlower
      rw [hDcard, hBcard] at hcombined'
      simp only [if_pos hDcard] at hQlt'
      norm_num at hlower hcombined'
      omega
    · rw [hRcard, hDcard, hBcard] at hlower
      rw [hDcard, hBcard] at hcombined'
      simp only [if_pos hDcard] at hQlt'
      norm_num at hlower hcombined'
      omega
    · rw [hRcard, hDcard, hBcard] at hlower
      rw [hDcard, hBcard] at hcombined'
      simp only [if_neg (by omega : D.card ≠ 6)] at hQlt'
      norm_num at hlower hcombined'
      omega
    · rw [hRcard, hDcard, hBcard] at hlower
      rw [hDcard, hBcard] at hcombined'
      simp only [if_neg (by omega : D.card ≠ 6)] at hQlt'
      norm_num at hlower hcombined'
      omega
  exact ⟨x, hxD, hBcard, hRdifferent, hRuniform⟩

lemma fiber_negationStable_of_uniform_complement
    {A : Type*} [DecidableEq A] (coeff : ZMod 11 → A)
    (D : Finset (ZMod 11)) (x : ZMod 11)
    (hDneg : PeriodEnergy.NegationStable D)
    (hneg : ∀ r s : ZMod 11,
      coeff (-r) = coeff (-s) ↔ coeff r = coeff s)
    (hxD : x ∈ D)
    (hRuniform : ∀ r ∈ D \ (D.filter fun t => coeff t = coeff x),
      ∀ s ∈ D \ (D.filter fun t => coeff t = coeff x),
        coeff r = coeff s)
    (hsmall : (D.filter fun t => coeff t = coeff x).card <
      (D \ (D.filter fun t => coeff t = coeff x)).card) :
    PeriodEnergy.NegationStable (D.filter fun t => coeff t = coeff x) := by
  classical
  letI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  let B : Finset (ZMod 11) := D.filter fun t => coeff t = coeff x
  let R : Finset (ZMod 11) := D \ B
  have hnegxD : -x ∈ D := (hDneg x).mpr hxD
  have hcoeff_neg : coeff (-x) = coeff x := by
    by_contra hne
    have hnegxR : -x ∈ R := by
      apply Finset.mem_sdiff.mpr
      refine ⟨hnegxD, ?_⟩
      intro hxB
      exact hne (Finset.mem_filter.mp hxB).2
    let N : Finset (ZMod 11) := PeriodEnergy.dilate (-1) R
    have hNsub : N ⊆ B := by
      intro t htN
      obtain ⟨s, hsR, hst⟩ := Finset.mem_image.mp htN
      have hts : t = -s := by simpa only [neg_one_mul] using hst.symm
      apply Finset.mem_filter.mpr
      refine ⟨?_, ?_⟩
      · rw [hts]
        exact (hDneg s).mpr (Finset.mem_sdiff.mp hsR).1
      · rw [hts]
        simpa only [neg_neg] using (hneg s (-x)).mpr (by
          simpa only [B, R] using hRuniform s hsR (-x) hnegxR)
    have hcard := Finset.card_le_card hNsub
    have hNcard : N.card = R.card :=
      PeriodOrbit.dilate_card_eq (-1 : ZMod 11) (by norm_num) R
    rw [hNcard] at hcard
    exact (not_le_of_gt (by simpa only [B, R] using hsmall)) hcard
  intro r
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hrD, hre⟩
    refine ⟨(hDneg r).mp hrD, ?_⟩
    exact ((hneg r (-x)).mp (by simpa only [neg_neg] using hre)).trans hcoeff_neg
  · rintro ⟨hrD, hre⟩
    refine ⟨(hDneg r).mpr hrD, ?_⟩
    exact ((hneg r x).mpr hre).trans hcoeff_neg

set_option maxHeartbeats 4000000 in
theorem squarefree_support_card_six_or_seven_is_uniform
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 11)]
    [IsCyclotomicExtension {11 * m} ℚ K]
    (hpm : Nat.Coprime 11 m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range 11,
        IsCyclotomicExtension.zeta (11 * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart 11 r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (11 * m) ℚ K ^ 11) = β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_upper : house β < (76 : ℝ) / 33)
    (ι : K →+* ℂ)
    (hM : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ u : K ≃ₐ[ℚ] K, ‖ι (u β)‖ ^ 2 < (39 : ℝ) / 10)
    (r₀ : ZMod 11) (D : Finset (ZMod 11))
    (hDdef : D = Finset.univ.filter fun r =>
      Cassels.squarefreeCoeff (K := K) 11 m f r ≠
        Cassels.squarefreeCoeff (K := K) 11 m f r₀)
    (hDcard : D.card = 6 ∨ D.card = 7)
    (hneg : ∀ r s : ZMod 11,
      Cassels.squarefreeCoeff (K := K) 11 m f (-r) =
          Cassels.squarefreeCoeff (K := K) 11 m f (-s) ↔
        Cassels.squarefreeCoeff (K := K) 11 m f r =
          Cassels.squarefreeCoeff (K := K) 11 m f s) :
    PeriodEnergy.NegationStable D ∧
      (∀ r ∈ D, ∀ s ∈ D,
        Cassels.squarefreeCoeff (K := K) 11 m f r =
          Cassels.squarefreeCoeff (K := K) 11 m f s) ∧
      ∀ r ∈ D, IsOfFinOrder
        (Cassels.squarefreeCoeff (K := K) 11 m f r -
          Cassels.squarefreeCoeff (K := K) 11 m f r₀) := by
  classical
  letI : NeZero 11 := ⟨by norm_num⟩
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {11 * m} ℚ K
  let G := K ≃ₐ[ℚ] K
  let coeff : ZMod 11 → K := Cassels.squarefreeCoeff (K := K) 11 m f
  let moment : ZMod 11 → ZMod 11 → ℝ := fun r s =>
    (Fintype.card G : ℝ)⁻¹ *
      ∑ u : G, ‖ι (u (coeff r - coeff s))‖ ^ 2
  let μ : ZMod 11 → ℝ := fun r => moment r r₀
  let Q : Finset (ZMod 11 × ZMod 11) :=
    (D.product D).filter fun z => coeff z.1 ≠ coeff z.2
  let C : Finset (ZMod 11) := Finset.univ \ D
  have hbase_neg : coeff (-r₀) = coeff r₀ := by
    rcases hDcard with hcard | hcard
    · simpa only [coeff] using base_neg_of_support_card_six
        m hpm f hβ hβ_real hβ_upper ι hM r₀ D hDdef hcard hneg
    · simpa only [coeff] using base_neg_of_support_card_seven
        m hpm f hβ ι hM r₀ D hDdef hcard hneg
  obtain ⟨hDneg, hbudget⟩ := support_budget_of_base_neg
    m hpm f hβ ι hM r₀ D hDdef hneg (by simpa only [coeff] using hbase_neg)
  change 2 * (C.card : ℝ) * (∑ r ∈ D, μ r) +
    ∑ z ∈ Q, moment z.1 z.2 < 78 at hbudget
  have hCcard : C.card = 11 - D.card := by
    dsimp [C]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D),
      Finset.card_univ, ZMod.card]
  have hsupport (r : ZMod 11) (hrD : r ∈ D) : coeff r ≠ coeff r₀ := by
    rw [hDdef] at hrD
    simpa only [coeff] using (Finset.mem_filter.mp hrD).2
  have heach (r s : ZMod 11) (hrs : coeff r ≠ coeff s) :
      1 ≤ moment r s := by
    exact OrbitMoments.one_le_absolute_second_moment
      ((Cassels.squarefreeCoeff_isIntegral (K := K) 11 m f r).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) 11 m f s))
      (sub_ne_zero.mpr hrs) ι
  have hnonneg (r s : ZMod 11) : 0 ≤ moment r s := by
    dsimp [moment]
    positivity
  have hsymm (r s : ZMod 11) : moment r s = moment s r := by
    dsimp [moment]
    congr 1
    apply Finset.sum_congr rfl
    intro u _
    rw [show coeff r - coeff s = -(coeff s - coeff r) by ring,
      map_neg, map_neg, norm_neg]
  have hmulower (r : ZMod 11) (hrD : r ∈ D) : 1 ≤ μ r := by
    exact heach r r₀ (hsupport r hrD)
  have hmusum_lower : (D.card : ℝ) ≤ ∑ r ∈ D, μ r := by
    calc
      (D.card : ℝ) = ∑ _r ∈ D, (1 : ℝ) := by simp
      _ ≤ ∑ r ∈ D, μ r := by
        apply Finset.sum_le_sum
        intro r hrD
        exact hmulower r hrD
  have hQcard_le : (Q.card : ℝ) ≤ ∑ z ∈ Q, moment z.1 z.2 := by
    calc
      (Q.card : ℝ) = ∑ _z ∈ Q, (1 : ℝ) := by simp
      _ ≤ ∑ z ∈ Q, moment z.1 z.2 := by
        apply Finset.sum_le_sum
        intro z hzQ
        exact heach z.1 z.2 (Finset.mem_filter.mp hzQ).2
  have hQlt : Q.card < if D.card = 6 then 18 else 22 := by
    rcases hDcard with hcard | hcard
    · have hCc : C.card = 5 := by omega
      have hb := hbudget
      rw [hCc] at hb
      norm_num at hb
      rw [hcard] at hmusum_lower
      norm_num at hmusum_lower
      have hqr : (Q.card : ℝ) < 18 := by nlinarith
      have hqn : Q.card < 18 := by exact_mod_cast hqr
      simpa only [hcard, if_pos] using hqn
    · have hCc : C.card = 4 := by omega
      have hb := hbudget
      rw [hCc] at hb
      norm_num at hb
      rw [hcard] at hmusum_lower
      norm_num at hmusum_lower
      have hqr : (Q.card : ℝ) < 22 := by nlinarith
      have hqn : Q.card < 22 := by exact_mod_cast hqr
      simpa only [if_neg (by omega : D.card ≠ 6)] using hqn
  have hroot_of_moment_lt (r : ZMod 11) (hrD : r ∈ D)
      (hlt : moment r r₀ < (3 : ℝ) / 2) :
      IsOfFinOrder (coeff r - coeff r₀) := by
    apply Cassels.isOfFinOrder_of_absolute_moment_lt_three_halves (11 * m)
      ((Cassels.squarefreeCoeff_isIntegral (K := K) 11 m f r).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) 11 m f r₀))
      (sub_ne_zero.mpr (hsupport r hrD)) ι
    simpa only [moment, coeff, G] using hlt
  have hstar (r : ZMod 11) :
      star (ι (coeff r - coeff r₀)) =
        ι (coeff (-r) - coeff r₀) := by
    have h := Cassels.star_embedding_squarefreeCoeff_sub_eq_neg_of_real
      11 m hpm f hβ hβ_real ι r r₀
    rw [show Cassels.squarefreeCoeff (K := K) 11 m f (-r₀) =
      Cassels.squarefreeCoeff (K := K) 11 m f r₀ by
        simpa only [coeff] using hbase_neg] at h
    simpa only [coeff] using h
  have hsum_eq_two_or_neg_two {u v : K}
      (hu : IsOfFinOrder u) (hv : IsOfFinOrder v)
      (hustar : star (ι u) = ι u) (hvstar : star (ι v) = ι v)
      (hsum_ne : u + v ≠ 0) : u + v = 2 ∨ u + v = -2 := by
    rcases ShortSums.eq_one_or_neg_one_of_isOfFinOrder_of_star_embedding_eq_self
        ι hu hustar with huone | huneg <;>
      rcases ShortSums.eq_one_or_neg_one_of_isOfFinOrder_of_star_embedding_eq_self
        ι hv hvstar with hvone | hvneg
    · left
      rw [huone, hvone]
      norm_num
    · exfalso
      apply hsum_ne
      rw [huone, hvneg]
      ring
    · exfalso
      apply hsum_ne
      rw [huneg, hvone]
      ring
    · right
      rw [huneg, hvneg]
      norm_num
  have huniform : ∀ r ∈ D, ∀ s ∈ D, coeff r = coeff s := by
    by_contra hnotuniform
    obtain ⟨x, hxD, hBcard, hRdifferent, hRuniform⟩ :=
      exists_small_uniform_fiber_partition coeff D hDcard
        (by simpa only [Q] using hQlt) hnotuniform
    let B : Finset (ZMod 11) := D.filter fun r => coeff r = coeff x
    let R : Finset (ZMod 11) := D \ B
    change B.card = 1 ∨ B.card = 2 at hBcard
    change ∀ r ∈ R, coeff r = coeff x → False at hRdifferent
    change ∀ r ∈ R, ∀ s ∈ R, coeff r = coeff s at hRuniform
    have hxB : x ∈ B := Finset.mem_filter.mpr ⟨hxD, rfl⟩
    have hBD : B ⊆ D := Finset.filter_subset _ _
    have hBR : Disjoint B R := by
      dsimp [R]
      exact Finset.disjoint_sdiff
    have hRcard : R.card = D.card - B.card := by
      dsimp [R]
      rw [Finset.card_sdiff_of_subset hBD]
    have hsmall : B.card < R.card := by
      rcases hDcard with hcard | hcard <;>
        rcases hBcard with hBcard | hBcard <;> omega
    have hBneg : PeriodEnergy.NegationStable B := by
      apply fiber_negationStable_of_uniform_complement coeff D x hDneg
        (by intro r s; simpa only [coeff] using hneg r s) hxD
      · simpa only [B, R] using hRuniform
      · simpa only [B, R] using hsmall
    have hRneg : PeriodEnergy.NegationStable R := by
      intro r
      simp only [R, Finset.mem_sdiff]
      rw [hDneg r, hBneg r]
    have hDunion : B ∪ R = D := by
      exact Finset.union_sdiff_of_subset hBD
    have hRnonempty : R.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hR
      rw [hR] at hsmall
      simp at hsmall
    obtain ⟨y, hyR⟩ := hRnonempty
    have hyD : y ∈ D := (Finset.mem_sdiff.mp hyR).1
    have hxycoeff : coeff x ≠ coeff y := by
      intro h
      exact hRdifferent y hyR h.symm
    have hBuniform (r : ZMod 11) (hrB : r ∈ B) : coeff r = coeff x :=
      (Finset.mem_filter.mp hrB).2
    let μB : ℝ := moment x r₀
    let μR : ℝ := moment y r₀
    let τ : ℝ := moment x y
    have hBmu (r : ZMod 11) (hrB : r ∈ B) : μ r = μB := by
      dsimp [μ, μB, moment]
      rw [hBuniform r hrB]
    have hRmu (r : ZMod 11) (hrR : r ∈ R) : μ r = μR := by
      dsimp [μ, μR, moment]
      rw [hRuniform r hrR y hyR]
    have hmusum : ∑ r ∈ D, μ r =
        (B.card : ℝ) * μB + (R.card : ℝ) * μR := by
      rw [← hDunion, Finset.sum_union hBR]
      congr 1
      · calc
          ∑ r ∈ B, μ r = ∑ _r ∈ B, μB := by
            apply Finset.sum_congr rfl
            intro r hrB
            exact hBmu r hrB
          _ = (B.card : ℝ) * μB := by simp
      · calc
          ∑ r ∈ R, μ r = ∑ _r ∈ R, μR := by
            apply Finset.sum_congr rfl
            intro r hrR
            exact hRmu r hrR
          _ = (R.card : ℝ) * μR := by simp
    let U : Finset (ZMod 11 × ZMod 11) := B.product R ∪ R.product B
    have hUeq : U = Q := by
      ext z
      constructor
      · intro hzU
        apply Finset.mem_filter.mpr
        rcases Finset.mem_union.mp hzU with hz | hz
        · obtain ⟨hzB, hzR⟩ := Finset.mem_product.mp hz
          refine ⟨Finset.mem_product.mpr
            ⟨hBD hzB, (Finset.mem_sdiff.mp hzR).1⟩, ?_⟩
          intro heq
          exact hRdifferent z.2 hzR
            (heq.symm.trans (hBuniform z.1 hzB))
        · obtain ⟨hzR, hzB⟩ := Finset.mem_product.mp hz
          refine ⟨Finset.mem_product.mpr
            ⟨(Finset.mem_sdiff.mp hzR).1, hBD hzB⟩, ?_⟩
          intro heq
          exact hRdifferent z.1 hzR
            (heq.trans (hBuniform z.2 hzB))
      · intro hzQ
        have hz := Finset.mem_filter.mp hzQ
        obtain ⟨hz₁D, hz₂D⟩ := Finset.mem_product.mp hz.1
        have hz₁ : z.1 ∈ B ∨ z.1 ∈ R := by
          rw [← hDunion] at hz₁D
          exact Finset.mem_union.mp hz₁D
        have hz₂ : z.2 ∈ B ∨ z.2 ∈ R := by
          rw [← hDunion] at hz₂D
          exact Finset.mem_union.mp hz₂D
        rcases hz₁ with hz₁B | hz₁R <;>
          rcases hz₂ with hz₂B | hz₂R
        · exact (hz.2 ((hBuniform z.1 hz₁B).trans
            (hBuniform z.2 hz₂B).symm)).elim
        · exact Finset.mem_union.mpr
            (Or.inl (Finset.mem_product.mpr ⟨hz₁B, hz₂R⟩))
        · exact Finset.mem_union.mpr
            (Or.inr (Finset.mem_product.mpr ⟨hz₁R, hz₂B⟩))
        · exact (hz.2 (hRuniform z.1 hz₁R z.2 hz₂R)).elim
    have hQsum : ∑ z ∈ Q, moment z.1 z.2 =
        2 * (B.card : ℝ) * (R.card : ℝ) * τ := by
      have hforward : ∀ a ∈ B, ∀ b ∈ R, moment a b = τ := by
        intro a ha b hb
        dsimp [τ, moment]
        rw [hBuniform a ha, hRuniform b hb y hyR]
      have hbackward : ∀ b ∈ R, ∀ a ∈ B, moment b a = τ := by
        intro b hb a ha
        rw [hsymm]
        exact hforward a ha b hb
      have hs := sum_cross_pairs_eq_constant moment B R hBR τ
        hforward hbackward
      rw [← hUeq]
      simpa only [U] using hs
    have hscalar := hbudget
    rw [hmusum, hQsum] at hscalar
    have hμB_lower : 1 ≤ μB := by
      simpa only [μB] using heach x r₀ (hsupport x hxD)
    have hμR_lower : 1 ≤ μR := by
      simpa only [μR] using heach y r₀ (hsupport y hyD)
    have hτ_lower : 1 ≤ τ := by
      simpa only [τ] using heach x y hxycoeff
    let dB : K := coeff x - coeff r₀
    let dR : K := coeff y - coeff r₀
    have hdBne : dB ≠ 0 := sub_ne_zero.mpr (hsupport x hxD)
    have hdRne : dR ≠ 0 := sub_ne_zero.mpr (hsupport y hyD)
    have hdBRne : dB ≠ dR := by
      intro heq
      apply hxycoeff
      have h := congrArg (fun z : K => z + coeff r₀) heq
      dsimp [dB, dR] at h
      simpa only [sub_add_cancel] using h
    have hdBstar : star (ι dB) = ι dB := by
      have hxnegB : -x ∈ B := (hBneg x).mpr hxB
      have hcoeff : coeff (-x) = coeff x := hBuniform (-x) hxnegB
      simpa only [dB, hcoeff] using hstar x
    have hdRstar : star (ι dR) = ι dR := by
      have hynegR : -y ∈ R := (hRneg y).mpr hyR
      have hcoeff : coeff (-y) = coeff y := hRuniform (-y) hynegR y hyR
      simpa only [dR, hcoeff] using hstar y
    have hrootB (hlt : μB < (3 : ℝ) / 2) : IsOfFinOrder dB := by
      simpa only [dB] using hroot_of_moment_lt x hxD (by
        simpa only [μB, μ] using hlt)
    have hrootR (hlt : μR < (3 : ℝ) / 2) : IsOfFinOrder dR := by
      simpa only [dR] using hroot_of_moment_lt y hyD (by
        simpa only [μR, μ] using hlt)
    let e : K := dB - dR
    have hene : e ≠ 0 := sub_ne_zero.mpr hdBRne
    have heroot (hlt : τ < (3 : ℝ) / 2) : IsOfFinOrder e := by
      have hdiff : e = coeff x - coeff y := by dsimp [e, dB, dR]; ring
      rw [hdiff]
      apply Cassels.isOfFinOrder_of_absolute_moment_lt_three_halves (11 * m)
        ((Cassels.squarefreeCoeff_isIntegral (K := K) 11 m f x).sub
          (Cassels.squarefreeCoeff_isIntegral (K := K) 11 m f y))
        (sub_ne_zero.mpr hxycoeff) ι
      simpa only [τ, moment, coeff, G] using hlt
    have hestar : star (ι e) = ι e := by
      dsimp [e]
      rw [map_sub]
      change (starRingEnd ℂ) (ι dB - ι dR) = ι dB - ι dR
      change (starRingEnd ℂ) (ι dB) = ι dB at hdBstar
      change (starRingEnd ℂ) (ι dR) = ι dR at hdRstar
      rw [map_sub, hdBstar, hdRstar]
    have hμBfour_of_roots (he : IsOfFinOrder e) (hR : IsOfFinOrder dR) :
        μB = 4 := by
      have hsum_ne : e + dR ≠ 0 := by
        intro hz
        apply hdBne
        dsimp [e] at hz ⊢
        linear_combination hz
      have hcases := hsum_eq_two_or_neg_two he hR hestar hdRstar hsum_ne
      have hdBcases : dB = (2 : K) ∨ dB = (-2 : K) := by
        have hsum : dB = e + dR := by dsimp [e]; ring
        rcases hcases with htwo | hnegTwo
        · exact Or.inl (hsum.trans htwo)
        · exact Or.inr (hsum.trans hnegTwo)
      dsimp [μB, moment]
      rcases hdBcases with hdB | hdB
      · rw [show coeff x - coeff r₀ = (2 : K) by simpa only [dB] using hdB]
        convert Cassels.absolute_moment_intCast (K := K) (2 : ℤ) ι using 1 <;>
          norm_num [G]
      · rw [show coeff x - coeff r₀ = (-2 : K) by simpa only [dB] using hdB]
        convert Cassels.absolute_moment_intCast (K := K) (-2 : ℤ) ι using 1 <;>
          norm_num [G]
    have hτfour_of_roots (hB : IsOfFinOrder dB) (hR : IsOfFinOrder dR) :
        τ = 4 := by
      have h := SquarefreeThirteenFive.absolute_moment_sub_eq_four_of_real_roots_ne
        ι hB hR hdBstar hdRstar hdBRne
      have hdiff : dB - dR = coeff x - coeff y := by
        dsimp [dB, dR]
        ring
      rw [hdiff] at h
      simpa only [τ, moment, G] using h
    rcases hDcard with hcard6 | hcard7
    · have hCc : C.card = 5 := by omega
      rcases hBcard with hBone | hBtwo
      · have hBzero := Cassels.neg_stable_finset_card_one
          (p := 11) (by norm_num) B hBneg hBone
        have hzeroNot : (0 : ZMod 11) ∉ D :=
          zero_not_mem_of_negationStable_card_six D hDneg hcard6
        have hxzero : x = 0 := by
          rw [hBzero] at hxB
          exact Finset.mem_singleton.mp hxB
        exact hzeroNot (hxzero ▸ hxD)
      · have hRc : R.card = 4 := by omega
        rw [hCc, hBtwo, hRc] at hscalar
        norm_num at hscalar
        have hμRlt : μR < (3 : ℝ) / 2 := by nlinarith
        have hτlt : τ < (3 : ℝ) / 2 := by nlinarith
        have hμBfour := hμBfour_of_roots (heroot hτlt) (hrootR hμRlt)
        nlinarith
    · have hCc : C.card = 4 := by omega
      rcases hBcard with hBone | hBtwo
      · have hRc : R.card = 6 := by omega
        rw [hCc, hBone, hRc] at hscalar
        norm_num at hscalar
        have hμRlt : μR < (3 : ℝ) / 2 := by nlinarith
        by_cases hμBlt : μB < (3 : ℝ) / 2
        · have hτfour := hτfour_of_roots (hrootB hμBlt) (hrootR hμRlt)
          nlinarith
        · push Not at hμBlt
          have hτlt : τ < (3 : ℝ) / 2 := by nlinarith
          have hμBfour := hμBfour_of_roots (heroot hτlt) (hrootR hμRlt)
          nlinarith
      · have hRc : R.card = 5 := by omega
        rw [hCc, hBtwo, hRc] at hscalar
        norm_num at hscalar
        have hμBlt : μB < (3 : ℝ) / 2 := by nlinarith
        have hμRlt : μR < (3 : ℝ) / 2 := by nlinarith
        have hτfour := hτfour_of_roots (hrootB hμBlt) (hrootR hμRlt)
        nlinarith
  have hDnonempty : D.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hD
    rcases hDcard with hcard | hcard <;> simp [hD] at hcard
  obtain ⟨x, hxD⟩ := hDnonempty
  have hmueq (r : ZMod 11) (hrD : r ∈ D) : μ r = μ x := by
    dsimp [μ, moment]
    rw [huniform r hrD x hxD]
  have hmusum : ∑ r ∈ D, μ r = (D.card : ℝ) * μ x := by
    calc
      ∑ r ∈ D, μ r = ∑ _r ∈ D, μ x := by
        apply Finset.sum_congr rfl
        intro r hrD
        exact hmueq r hrD
      _ = (D.card : ℝ) * μ x := by simp
  have hQempty : Q = ∅ := by
    ext z
    constructor
    · intro hzQ
      have hz := Finset.mem_filter.mp hzQ
      obtain ⟨hz₁, hz₂⟩ := Finset.mem_product.mp hz.1
      exact (hz.2 (huniform z.1 hz₁ z.2 hz₂)).elim
    · simp
  have hmuxlt : μ x < (3 : ℝ) / 2 := by
    have hb := hbudget
    rw [hmusum, hQempty] at hb
    simp only [Finset.sum_empty, add_zero] at hb
    rcases hDcard with hcard | hcard
    · have hCc : C.card = 5 := by omega
      rw [hCc, hcard] at hb
      norm_num at hb
      linarith
    · have hCc : C.card = 4 := by omega
      rw [hCc, hcard] at hb
      norm_num at hb
      linarith
  have hxroot : IsOfFinOrder (coeff x - coeff r₀) :=
    hroot_of_moment_lt x hxD (by simpa only [μ] using hmuxlt)
  refine ⟨hDneg, ?_, ?_⟩
  · intro r hrD s hsD
    exact huniform r hrD s hsD
  · intro r hrD
    have heq : coeff r - coeff r₀ = coeff x - coeff r₀ := by
      rw [huniform r hrD x hxD]
    simpa only [coeff, heq] using hxroot

theorem no_five_images_of_squarefree_support_card_six_or_seven
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 11)]
    [IsCyclotomicExtension {11 * m} ℚ K]
    (hpm : Nat.Coprime 11 m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range 11,
        IsCyclotomicExtension.zeta (11 * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart 11 r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (11 * m) ℚ K ^ 11) = β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_bounds : 2 < house β ∧ house β < (76 : ℝ) / 33)
    (ι : K →+* ℂ)
    (hM : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ u : K ≃ₐ[ℚ] K, ‖ι (u β)‖ ^ 2 < (39 : ℝ) / 10)
    (r₀ : ZMod 11) (D : Finset (ZMod 11))
    (hDdef : D = Finset.univ.filter fun r =>
      Cassels.squarefreeCoeff (K := K) 11 m f r ≠
        Cassels.squarefreeCoeff (K := K) 11 m f r₀)
    (hDcard : D.card = 6 ∨ D.card = 7)
    (hneg : ∀ r s : ZMod 11,
      Cassels.squarefreeCoeff (K := K) 11 m f (-r) =
          Cassels.squarefreeCoeff (K := K) 11 m f (-s) ↔
        Cassels.squarefreeCoeff (K := K) 11 m f r =
          Cassels.squarefreeCoeff (K := K) 11 m f s)
    (hformula : β = ∑ r ∈ D,
      Cassels.squarefreeWeight (K := K) 11 m r *
        (Cassels.squarefreeCoeff (K := K) 11 m f r -
          Cassels.squarefreeCoeff (K := K) 11 m f r₀))
    (g a b c : K ≃ₐ[ℚ] K)
    (hg_ne : g β ≠ β) (ha_ne : a β ≠ β) (hag_ne : a β ≠ g β)
    (hb_ne : b β ≠ β) (hbg_ne : b β ≠ g β) (hba_ne : b β ≠ a β)
    (hc_ne : c β ≠ β) (hcg_ne : c β ≠ g β)
    (hca_ne : c β ≠ a β) (hcb_ne : c β ≠ b β) : False := by
  classical
  obtain ⟨hDneg, huniform, hroot⟩ :=
    squarefree_support_card_six_or_seven_is_uniform
      m hpm f hβ hβ_real hβ_bounds.2 ι hM r₀ D hDdef hDcard hneg
  have hDnonempty : D.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hD
    rcases hDcard with hcard | hcard <;> simp [hD] at hcard
  obtain ⟨x, hxD⟩ := hDnonempty
  let d : K := Cassels.squarefreeCoeff (K := K) 11 m f x -
    Cassels.squarefreeCoeff (K := K) 11 m f r₀
  have hdroot : IsOfFinOrder d := by
    simpa only [d] using hroot x hxD
  have hformd : β = ∑ r ∈ D,
      Cassels.squarefreeWeight (K := K) 11 m r * d := by
    rw [hformula]
    apply Finset.sum_congr rfl
    intro r hrD
    rw [huniform r hrD x hxD]
  have hMfour : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ u : K ≃ₐ[ℚ] K, ‖ι (u β)‖ ^ 2 < 4 := by
    linarith
  exact SquarefreeBounds.no_five_images_of_uniform_squarefree_support
    11 m hpm f hβ hβ_real hβ_bounds ι hMfour r₀ D hDdef hDneg
    ⟨by rcases hDcard with hcard | hcard <;> omega,
      by rcases hDcard with hcard | hcard <;> omega⟩
    hdroot hformd g a b c hg_ne ha_ne hag_ne hb_ne hbg_ne hba_ne
    hc_ne hcg_ne hca_ne hcb_ne

end Submission.SquarefreeElevenHigh
