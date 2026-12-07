import Submission.PositiveMeasure
import Submission.TerminalQuality

open Set Filter MeasureTheory

open scoped BigOperators ENNReal MeasureTheory Topology

namespace Submission.BlockSecondMoment

noncomputable section

open GCDGraph

attribute [local irreducible] GCDGraph.gcdGraphSmallLoss

def blockThresholdBase : ℕ := 10 ^ 2000 + 1

def blockThreshold (j : ℕ) : ℕ := blockThresholdBase ^ (j + 1)

lemma blockThreshold_zero : blockThreshold 0 = blockThresholdBase := by
  unfold blockThreshold
  rw [Nat.zero_add, pow_one]

lemma blockThresholdBase_pos : 0 < blockThresholdBase := by
  unfold blockThresholdBase
  positivity

lemma blockThreshold_large (j : ℕ) : 10 ^ 2000 < blockThreshold j := by
  have hbase : 10 ^ 2000 < blockThresholdBase := by
    unfold blockThresholdBase
    omega
  have hpow : blockThresholdBase ≤ blockThresholdBase ^ (j + 1) := by
    exact Nat.le_self_pow (by omega : j + 1 ≠ 0) blockThresholdBase
  exact hbase.trans_le hpow

lemma blockThreshold_succ_le_pow_fifty (j : ℕ) :
    blockThreshold (j + 1) ≤ (blockThreshold j) ^ 50 := by
  unfold blockThreshold
  rw [← pow_mul]
  apply Nat.pow_le_pow_right blockThresholdBase_pos
  omega

lemma largePrimeSum_blockThreshold_le (q r j : ℕ) :
    Overlap.largePrimeSum (blockThreshold j : ℝ) q r ≤
      12 + Overlap.largePrimeSum (blockThreshold (j + 1) : ℝ) q r := by
  classical
  let K := Overlap.reducedKernel q r
  let T := blockThreshold j
  let U := blockThreshold (j + 1)
  let lower := K.primeFactors.filter fun p => T ≤ p
  let middle := lower.filter fun p => ¬U ≤ p
  let upper := lower.filter fun p => U ≤ p
  have hpartition : middle ∪ upper = lower := by
    dsimp only [middle, upper]
    simpa only [Finset.union_comm] using
      (Finset.filter_union_filter_not_eq (fun p => U ≤ p) lower)
  have hdisjoint : Disjoint middle upper := by
    apply Finset.disjoint_left.mpr
    intro p hpMiddle hpUpper
    exact (Finset.mem_filter.mp hpMiddle).2 (Finset.mem_filter.mp hpUpper).2
  have hupper : upper = K.primeFactors.filter fun p => U ≤ p := by
    ext p
    simp only [upper, lower, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hpK, hpT⟩, hpU⟩
      exact ⟨hpK, hpU⟩
    · rintro ⟨hpK, hpU⟩
      have hTU : T ≤ U := by
        dsimp only [T, U]
        unfold blockThreshold
        apply Nat.pow_le_pow_right blockThresholdBase_pos
        omega
      exact ⟨⟨hpK, hTU.trans hpU⟩, hpU⟩
  have hmiddleSubset : middle ⊆
      (Nat.primesLE (T ^ 50)).filter fun p => T ≤ p := by
    intro p hp
    have hpData := Finset.mem_filter.mp hp
    have hpLower := Finset.mem_filter.mp hpData.1
    apply Finset.mem_filter.mpr
    refine ⟨Nat.mem_primesLE.mpr ⟨?_, Nat.prime_of_mem_primeFactors hpLower.1⟩,
      hpLower.2⟩
    have hpU : p < U := lt_of_not_ge hpData.2
    exact hpU.le.trans (blockThreshold_succ_le_pow_fifty j)
  have hmiddle : (∑ p ∈ middle, 1 / (p : ℝ)) ≤ 12 := by
    calc
      (∑ p ∈ middle, 1 / (p : ℝ)) ≤
          ∑ p ∈ (Nat.primesLE (T ^ 50)).filter (fun p => T ≤ p),
            1 / (p : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hmiddleSubset
        intro p hp hpnot
        positivity
      _ = ∑ p ∈ Nat.primesLE (T ^ 50),
          if T ≤ p then 1 / (p : ℝ) else 0 := by
        rw [Finset.sum_filter]
      _ ≤ 12 := by
        exact PrimeReciprocal.primesLE_pow_fifty_sum_le T (blockThreshold_large j)
  have hsum : (∑ p ∈ lower, 1 / (p : ℝ)) =
      (∑ p ∈ middle, 1 / (p : ℝ)) + ∑ p ∈ upper, 1 / (p : ℝ) := by
    rw [← Finset.sum_union hdisjoint, hpartition]
  have hlowerReal : K.primeFactors.filter (fun p : ℕ => (T : ℝ) ≤ (p : ℝ)) = lower := by
    ext p
    simp only [lower, Finset.mem_filter]
    norm_cast
  have hupperReal : K.primeFactors.filter (fun p : ℕ => (U : ℝ) ≤ (p : ℝ)) = upper := by
    rw [hupper]
    ext p
    simp only [Finset.mem_filter]
    norm_cast
  change (∑ p ∈ K.primeFactors.filter (fun p : ℕ => (T : ℝ) ≤ (p : ℝ)),
      1 / (p : ℝ)) ≤ 12 +
        ∑ p ∈ K.primeFactors.filter (fun p : ℕ => (U : ℝ) ≤ (p : ℝ)), 1 / (p : ℝ)
  rw [hlowerReal, hupperReal, hsum]
  linarith

lemma largePrimeSum_blockThreshold_iterate_le (q r m : ℕ) :
    Overlap.largePrimeSum (blockThreshold 0 : ℝ) q r ≤
      12 * m + Overlap.largePrimeSum (blockThreshold m : ℝ) q r := by
  induction m with
  | zero =>
      rw [Nat.cast_zero, mul_zero, zero_add]
  | succ m ih =>
      have hstep : Overlap.largePrimeSum (blockThreshold 0 : ℝ) q r ≤
          12 * ((m : ℝ) + 1) +
            Overlap.largePrimeSum (blockThreshold (m + 1) : ℝ) q r := by
        calc
          Overlap.largePrimeSum (blockThreshold 0 : ℝ) q r ≤
              12 * m + Overlap.largePrimeSum (blockThreshold m : ℝ) q r := ih
          _ ≤ 12 * m +
              (12 + Overlap.largePrimeSum (blockThreshold (m + 1) : ℝ) q r) := by
            gcongr
            exact largePrimeSum_blockThreshold_le q r m
          _ = 12 * ((m : ℝ) + 1) +
              Overlap.largePrimeSum (blockThreshold (m + 1) : ℝ) q r := by ring
      simpa only [Nat.cast_add, Nat.cast_one] using hstep

lemma exists_largePrimeSum_blockThreshold_lt (q r : ℕ) :
    ∃ j, Overlap.largePrimeSum (blockThreshold j : ℝ) q r < 18 := by
  let K := Overlap.reducedKernel q r
  by_cases hK : K = 0
  · refine ⟨0, ?_⟩
    rw [Overlap.largePrimeSum]
    change (∑ p ∈ K.primeFactors.filter (fun p : ℕ =>
      (blockThreshold 0 : ℝ) ≤ (p : ℝ)), 1 / (p : ℝ)) < 18
    rw [hK]
    rw [Nat.primeFactors_zero, Finset.filter_empty, Finset.sum_empty]
    norm_num
  · refine ⟨K, ?_⟩
    have hbase : 1 < blockThresholdBase := by
      unfold blockThresholdBase
      omega
    have hKT : K < blockThreshold K := by
      unfold blockThreshold
      exact (Nat.lt_succ_self K).trans (Nat.lt_pow_self hbase)
    have hempty : K.primeFactors.filter
        (fun p : ℕ => (blockThreshold K : ℝ) ≤ (p : ℝ)) = ∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨p, hp⟩
      have hpData := Finset.mem_filter.mp hp
      have hpPos : 0 < K := Nat.pos_of_ne_zero hK
      have hpLe : p ≤ K := Nat.le_of_dvd hpPos (Nat.dvd_of_mem_primeFactors hpData.1)
      have hTp : blockThreshold K ≤ p := by exact_mod_cast hpData.2
      omega
    rw [Overlap.largePrimeSum]
    change (∑ p ∈ K.primeFactors.filter (fun p : ℕ =>
      (blockThreshold K : ℝ) ≤ (p : ℝ)), 1 / (p : ℝ)) < 18
    rw [hempty]
    norm_num

def exceptionalLevel (q r : ℕ) : ℕ :=
  Nat.find (exists_largePrimeSum_blockThreshold_lt q r)

lemma largePrimeSum_exceptionalLevel_lt (q r : ℕ) :
    Overlap.largePrimeSum (blockThreshold (exceptionalLevel q r) : ℝ) q r < 18 := by
  exact Nat.find_spec (exists_largePrimeSum_blockThreshold_lt q r)

lemma eighteen_le_largePrimeSum_pred_exceptionalLevel {q r : ℕ}
    (hlevel : 0 < exceptionalLevel q r) :
    18 ≤ Overlap.largePrimeSum
      (blockThreshold (exceptionalLevel q r - 1) : ℝ) q r := by
  by_contra hnot
  have hlt : Overlap.largePrimeSum
      (blockThreshold (exceptionalLevel q r - 1) : ℝ) q r < 18 := lt_of_not_ge hnot
  have hpred : exceptionalLevel q r - 1 < exceptionalLevel q r := by omega
  exact (Nat.find_min (exists_largePrimeSum_blockThreshold_lt q r) hpred) hlt

def smallPrimeSet : Finset ℕ :=
  (Nat.primesLE blockThresholdBase).filter fun p => p < blockThresholdBase

def smallPrimeReciprocalSum : ℝ :=
  ∑ p ∈ smallPrimeSet, 1 / (p : ℝ)

def exceptionalReciprocalSum (ε : ℕ → ℝ) (q r : ℕ) : ℝ :=
  ∑ p ∈ Overlap.exceptionalPrimes ε q r, 1 / (p : ℝ)

def blockOverlapBase : ℝ :=
  Real.exp (smallPrimeReciprocalSum + 30)

def blockLayerRatio : ℝ := (3 : ℝ) ^ 12

lemma smallPrimeReciprocalSum_nonneg : 0 ≤ smallPrimeReciprocalSum := by
  unfold smallPrimeReciprocalSum
  positivity

lemma blockOverlapBase_pos : 0 < blockOverlapBase := by
  unfold blockOverlapBase
  positivity

lemma blockLayerRatio_pos : 0 < blockLayerRatio := by
  unfold blockLayerRatio
  positivity

lemma exceptionalReciprocalSum_le_small_add_largePrimeSum
    (ε : ℕ → ℝ) (q r : ℕ) :
    exceptionalReciprocalSum ε q r ≤ smallPrimeReciprocalSum +
      Overlap.largePrimeSum (blockThreshold 0 : ℝ) q r := by
  classical
  let K := Overlap.reducedKernel q r
  let tail := K.primeFactors.filter fun p : ℕ =>
    (blockThreshold 0 : ℝ) ≤ (p : ℝ)
  have hsubset : Overlap.exceptionalPrimes ε q r ⊆ smallPrimeSet ∪ tail := by
    intro p hp
    have hpK := (Finset.mem_filter.mp hp).1
    by_cases hpSmall : p < blockThresholdBase
    · apply Finset.mem_union_left
      apply Finset.mem_filter.mpr
      exact ⟨Nat.mem_primesLE.mpr
        ⟨hpSmall.le, Nat.prime_of_mem_primeFactors hpK⟩, hpSmall⟩
    · apply Finset.mem_union_right
      apply Finset.mem_filter.mpr
      refine ⟨hpK, ?_⟩
      have hpBase : blockThresholdBase ≤ p := le_of_not_gt hpSmall
      have hpThreshold : blockThreshold 0 ≤ p := by
        rw [blockThreshold_zero]
        exact hpBase
      exact_mod_cast hpThreshold
  have hdisjoint : Disjoint smallPrimeSet tail := by
    apply Finset.disjoint_left.mpr
    intro p hpSmall hpTail
    have hpThreshold : blockThreshold 0 ≤ p := by
      exact_mod_cast (Finset.mem_filter.mp hpTail).2
    rw [blockThreshold_zero] at hpThreshold
    exact (not_lt_of_ge hpThreshold) (Finset.mem_filter.mp hpSmall).2
  calc
    exceptionalReciprocalSum ε q r ≤
        ∑ p ∈ smallPrimeSet ∪ tail, 1 / (p : ℝ) := by
      unfold exceptionalReciprocalSum
      apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
      intro p hp hpnot
      positivity
    _ = smallPrimeReciprocalSum + ∑ p ∈ tail, 1 / (p : ℝ) := by
      rw [Finset.sum_union hdisjoint]
      rfl
    _ = smallPrimeReciprocalSum +
        Overlap.largePrimeSum (blockThreshold 0 : ℝ) q r := by
      have htailEq : (∑ p ∈ tail, 1 / (p : ℝ)) =
          Overlap.largePrimeSum (blockThreshold 0 : ℝ) q r := by
        unfold Overlap.largePrimeSum
        rfl
      rw [htailEq]

lemma exceptionalReciprocalSum_le_level (ε : ℕ → ℝ) (q r m : ℕ) :
    exceptionalReciprocalSum ε q r ≤ smallPrimeReciprocalSum + 12 * m +
      Overlap.largePrimeSum (blockThreshold m : ℝ) q r := by
  calc
    exceptionalReciprocalSum ε q r ≤ smallPrimeReciprocalSum +
        Overlap.largePrimeSum (blockThreshold 0 : ℝ) q r :=
      exceptionalReciprocalSum_le_small_add_largePrimeSum ε q r
    _ ≤ smallPrimeReciprocalSum +
        (12 * m + Overlap.largePrimeSum (blockThreshold m : ℝ) q r) := by
      have htail := largePrimeSum_blockThreshold_iterate_le q r m
      linarith only [htail]
    _ = smallPrimeReciprocalSum + 12 * m +
        Overlap.largePrimeSum (blockThreshold m : ℝ) q r := by ring

lemma exceptionalReciprocalSum_le_twelve_add_level {ε : ℕ → ℝ} {q r m : ℕ}
    (hq : 0 < q) (_hr : 0 < r) (hm : 0 < m)
    (hscale : (blockThreshold (m - 1) : ℝ) * q.gcd r ≤
      Overlap.overlapScale ε q r) :
    exceptionalReciprocalSum ε q r ≤ 12 +
      Overlap.largePrimeSum (blockThreshold m : ℝ) q r := by
  classical
  let K := Overlap.reducedKernel q r
  let tail := K.primeFactors.filter fun p : ℕ => blockThreshold (m - 1) ≤ p
  have hgcd : 0 < q.gcd r := Nat.gcd_pos_of_pos_left r hq
  have hsubset : Overlap.exceptionalPrimes ε q r ⊆ tail := by
    intro p hp
    have hpData := (Overlap.mem_exceptionalPrimes.mp hp)
    apply Finset.mem_filter.mpr
    refine ⟨Nat.mem_primeFactors.mpr ⟨hpData.1, hpData.2.1, hpData.2.2.2⟩, ?_⟩
    have hgcdReal : (0 : ℝ) < q.gcd r := by exact_mod_cast hgcd
    have hthreshold : (blockThreshold (m - 1) : ℝ) ≤
        Overlap.overlapScale ε q r / q.gcd r := by
      rw [le_div_iff₀ hgcdReal]
      exact hscale
    have hpReal : Overlap.overlapScale ε q r / q.gcd r < p := hpData.2.2.1
    exact_mod_cast hthreshold.trans_lt hpReal |>.le
  have hsumTail : exceptionalReciprocalSum ε q r ≤
      Overlap.largePrimeSum (blockThreshold (m - 1) : ℝ) q r := by
    unfold exceptionalReciprocalSum Overlap.largePrimeSum
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      have hpTail := hsubset hp
      simpa only [tail, Finset.mem_filter] using
        And.intro (Finset.mem_filter.mp hpTail).1
          (by exact_mod_cast (Finset.mem_filter.mp hpTail).2)
    · intro p hp hpnot
      positivity
  calc
    exceptionalReciprocalSum ε q r ≤
        Overlap.largePrimeSum (blockThreshold (m - 1) : ℝ) q r := hsumTail
    _ ≤ 12 + Overlap.largePrimeSum (blockThreshold ((m - 1) + 1) : ℝ) q r :=
      largePrimeSum_blockThreshold_le q r (m - 1)
    _ = 12 + Overlap.largePrimeSum (blockThreshold m : ℝ) q r := by
      rw [Nat.sub_add_cancel hm]

lemma exceptionalPrimeProduct_le_exp_reciprocalSum (ε : ℕ → ℝ) (q r : ℕ) :
    Overlap.exceptionalPrimeProduct ε q r ≤
      Real.exp (exceptionalReciprocalSum ε q r) := by
  unfold Overlap.exceptionalPrimeProduct exceptionalReciprocalSum
  exact Real.prod_one_add_le_exp_sum _ fun p => by positivity

lemma exp_twelve_le_blockLayerRatio : Real.exp 12 ≤ blockLayerRatio := by
  have hexp : Real.exp 12 = Real.exp 1 ^ 12 := by
    simpa only [Nat.cast_ofNat, mul_one] using Real.exp_nat_mul (1 : ℝ) 12
  rw [hexp]
  unfold blockLayerRatio
  exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 12

lemma exp_twelve_mul_nat_le (m : ℕ) :
    Real.exp (12 * (m : ℝ)) ≤ blockLayerRatio ^ m := by
  have hexp : Real.exp (12 * (m : ℝ)) = Real.exp 12 ^ m := by
    rw [mul_comm]
    exact Real.exp_nat_mul 12 m
  rw [hexp]
  exact pow_le_pow_left₀ (Real.exp_pos 12).le exp_twelve_le_blockLayerRatio m

lemma exceptionalPrimeProduct_le_base_mul_ratio_pow
    (ε : ℕ → ℝ) (q r m : ℕ)
    (htail : Overlap.largePrimeSum (blockThreshold m : ℝ) q r < 18) :
    Overlap.exceptionalPrimeProduct ε q r ≤
      blockOverlapBase * blockLayerRatio ^ m := by
  have hrecip := exceptionalReciprocalSum_le_level ε q r m
  have hsum : exceptionalReciprocalSum ε q r ≤
      smallPrimeReciprocalSum + 30 + 12 * (m : ℝ) := by
    have htail' : Overlap.largePrimeSum (blockThreshold m : ℝ) q r ≤ 18 := htail.le
    linarith
  calc
    Overlap.exceptionalPrimeProduct ε q r ≤
        Real.exp (exceptionalReciprocalSum ε q r) :=
      exceptionalPrimeProduct_le_exp_reciprocalSum ε q r
    _ ≤ Real.exp (smallPrimeReciprocalSum + 30 + 12 * (m : ℝ)) :=
      Real.exp_le_exp.mpr hsum
    _ = blockOverlapBase * Real.exp (12 * (m : ℝ)) := by
      rw [Real.exp_add]
      rfl
    _ ≤ blockOverlapBase * blockLayerRatio ^ m :=
      mul_le_mul_of_nonneg_left (exp_twelve_mul_nat_le m) blockOverlapBase_pos.le

lemma exceptionalPrimeProduct_le_base_of_scale_ge {ε : ℕ → ℝ} {q r m : ℕ}
    (hq : 0 < q) (hr : 0 < r) (hm : 0 < m)
    (hscale : (blockThreshold (m - 1) : ℝ) * q.gcd r ≤
      Overlap.overlapScale ε q r)
    (htail : Overlap.largePrimeSum (blockThreshold m : ℝ) q r < 18) :
    Overlap.exceptionalPrimeProduct ε q r ≤ blockOverlapBase := by
  have hrecip := exceptionalReciprocalSum_le_twelve_add_level hq hr hm hscale
  have hsum : exceptionalReciprocalSum ε q r ≤ smallPrimeReciprocalSum + 30 := by
    have hsmall := smallPrimeReciprocalSum_nonneg
    linarith
  calc
    Overlap.exceptionalPrimeProduct ε q r ≤
        Real.exp (exceptionalReciprocalSum ε q r) :=
      exceptionalPrimeProduct_le_exp_reciprocalSum ε q r
    _ ≤ Real.exp (smallPrimeReciprocalSum + 30) := Real.exp_le_exp.mpr hsum
    _ = blockOverlapBase := rfl

lemma exceptionalPrimeProduct_le_base_or_layerEdge {ε : ℕ → ℝ} {q r : ℕ}
    (hq : 0 < q) (hr : 0 < r) :
    Overlap.exceptionalPrimeProduct ε q r ≤ blockOverlapBase ∨
      (0 < exceptionalLevel q r ∧
        GCDGraph.WeightedGraph.exceptionalEdge ε
          (blockThreshold (exceptionalLevel q r - 1) : ℝ) q r ∧
        Overlap.exceptionalPrimeProduct ε q r ≤
          blockOverlapBase * blockLayerRatio ^ exceptionalLevel q r) := by
  let m := exceptionalLevel q r
  have htail : Overlap.largePrimeSum (blockThreshold m : ℝ) q r < 18 :=
    largePrimeSum_exceptionalLevel_lt q r
  have hlayer := exceptionalPrimeProduct_le_base_mul_ratio_pow ε q r m htail
  by_cases hmzero : m = 0
  · left
    simpa only [hmzero, pow_zero, mul_one] using hlayer
  · have hm : 0 < m := Nat.pos_of_ne_zero hmzero
    by_cases hedge : (blockThreshold (m - 1) : ℝ) * q.gcd r >
        Overlap.overlapScale ε q r
    · right
      refine ⟨hm, ?_, hlayer⟩
      exact ⟨hedge, eighteen_le_largePrimeSum_pred_exceptionalLevel hm⟩
    · left
      exact exceptionalPrimeProduct_le_base_of_scale_ge hq hr hm
        (le_of_not_gt hedge) htail

def offDiagonalOverlapConstant : ℝ :=
  16 * Sieve.pollingtonVaughanSieveConstant

lemma closeCenterPairs_eq_empty_of_two_overlap_lt {ε : ℕ → ℝ} {g Q R : ℕ}
    (hg : 0 < g) (hQ : 0 < Q) (hR : 0 < R) (hne : g * Q ≠ g * R)
    (hsmall : 2 * Overlap.overlapScale ε (g * Q) (g * R) < g) :
    Overlap.closeCenterPairs ε (g * Q) (g * R)
      (Nat.mul_pos hg hQ) (Nat.mul_pos hg hR) = ∅ := by
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro ⟨yz, hyz⟩
  have hdata := (Overlap.mem_closeCenterPairs (Nat.mul_pos hg hQ) (Nat.mul_pos hg hR)
    yz.1 yz.2).mp hyz
  let a := Overlap.centerNumerator (g * Q) (Nat.mul_pos hg hQ) yz.1 hdata.1
  let b := Overlap.centerNumerator (g * R) (Nat.mul_pos hg hR) yz.2 hdata.2.1
  let M := g * Q * R
  let u : ZMod M := (a : ZMod M) * R - (b : ZMod M) * Q
  letI : NeZero M := ⟨mul_ne_zero (mul_ne_zero hg.ne' hQ.ne') hR.ne'⟩
  have hune : u ≠ 0 := by
    dsimp only [u, a, b]
    exact Overlap.closePairCrossResidue_ne_zero hg hQ hR hdata.1 hdata.2.1 hne
  have hnzero : u.valMinAbs.natAbs ≠ 0 := by
    intro hn
    apply hune
    rw [← ZMod.valMinAbs_eq_zero, ← Int.natAbs_eq_zero]
    exact hn
  have hn : (1 : ℝ) ≤ u.valMinAbs.natAbs := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hnzero)
  have hmag : (u.valMinAbs.natAbs : ℝ) <
      2 * Overlap.overlapScale ε (g * Q) (g * R) / g := by
    dsimp only [u, a, b]
    exact Overlap.closePairCrossResidue_natAbs_lt_two_overlap_div hg hQ hR
      hdata.1 hdata.2.1 hdata.2.2
  have hgReal : (0 : ℝ) < g := by exact_mod_cast hg
  have hratio : 2 * Overlap.overlapScale ε (g * Q) (g * R) / g < 1 := by
    rw [div_lt_iff₀ hgReal]
    simpa only [one_mul] using hsmall
  linarith

lemma volume_paperEvent_inter_eq_zero_of_two_overlap_lt {ε : ℕ → ℝ}
    (hε : ∀ n, 0 ≤ ε n) {g Q R : ℕ}
    (hg : 0 < g) (hQ : 0 < Q) (hR : 0 < R) (hne : g * Q ≠ g * R)
    (hsmall : 2 * Overlap.overlapScale ε (g * Q) (g * R) < g) :
    volume.real (ReducedFractions.paperEvent ε (g * Q) ∩
      ReducedFractions.paperEvent ε (g * R)) = 0 := by
  have hvolume := Overlap.volume_paperEvent_inter_le_closeCenterPairs_mul hε
    (Nat.mul_pos hg hQ) (Nat.mul_pos hg hR)
  rw [closeCenterPairs_eq_empty_of_two_overlap_lt hg hQ hR hne hsmall,
    Finset.card_empty, Nat.cast_zero, zero_mul] at hvolume
  exact le_antisymm hvolume measureReal_nonneg

lemma overlapMagnitudeCeil_le_two_of_overlap_lt {ε : ℕ → ℝ} {g Q R : ℕ}
    (hε : ∀ n, 0 ≤ ε n) (hg : 0 < g) (hQR : Q.Coprime R)
    (hsmall : Overlap.overlapScale ε (g * Q) (g * R) < g) :
    Overlap.overlapMagnitudeCeil ε (g * Q) (g * R) ≤ 2 := by
  have hgcd : (g * Q).gcd (g * R) = g := by
    rw [Nat.gcd_mul_left, hQR.gcd_eq_one, mul_one]
  rw [Overlap.overlapMagnitudeCeil, hgcd, Nat.ceil_le]
  have hgReal : (0 : ℝ) < g := by exact_mod_cast hg
  have hscaleNonneg := Overlap.overlapScale_nonneg hε (g * Q) (g * R)
  rw [div_le_iff₀ hgReal]
  norm_num
  linarith

lemma volume_paperEvent_inter_le_lowOverlap_of_le {ε : ℕ → ℝ}
    (hε : ∀ n, 0 ≤ ε n) {g Q R : ℕ}
    (hg : 0 < g) (hQ : 0 < Q) (hR : 0 < R) (hQR : Q.Coprime R)
    (hne : g * Q ≠ g * R)
    (hlower : (g : ℝ) ≤ 2 * Overlap.overlapScale ε (g * Q) (g * R))
    (hupper : Overlap.overlapScale ε (g * Q) (g * R) < g)
    (hεle : ε (g * Q) ≤ ε (g * R)) :
    volume.real (ReducedFractions.paperEvent ε (g * Q) ∩
      ReducedFractions.paperEvent ε (g * R)) ≤
      offDiagonalOverlapConstant * ReducedFractions.paperWeight ε (g * Q) *
        ReducedFractions.paperWeight ε (g * R) *
        Overlap.exceptionalPrimeProduct ε (g * Q) (g * R) := by
  have hvolume := Overlap.volume_paperEvent_inter_le_closeCenterPairs_mul hε
    (Nat.mul_pos hg hQ) (Nat.mul_pos hg hR)
  have hraw := Overlap.closeCenterPairs_card_le_pollingtonVaughan
    (ε := ε) hg hQ hR hQR hne
  have hceil := overlapMagnitudeCeil_le_two_of_overlap_lt hε hg hQR hupper
  have hexceptional := Overlap.intervalExceptionalProduct_le_exceptionalPrimeProduct
    (ε := ε) hg hQR hε
  have hcancel := Overlap.pollingtonVaughan_eulerFactorCancellation hg hQ hR hQR
  have hscale := Overlap.overlapScale_eq_right_of_le hεle
  have hconstant : 0 ≤ Sieve.pollingtonVaughanSieveConstant :=
    Sieve.pollingtonVaughanSieveConstant_nonneg
  have hproductNonneg : 0 ≤ Overlap.exceptionalPrimeProduct ε (g * Q) (g * R) :=
    (Overlap.one_le_exceptionalPrimeProduct ε (g * Q) (g * R)).trans' zero_le_one
  have hcount : ((Overlap.closeCenterPairs ε (g * Q) (g * R)
      (Nat.mul_pos hg hQ) (Nat.mul_pos hg hR)).card : ℝ) ≤
      4 * Sieve.pollingtonVaughanSieveConstant *
        (((g * Q).totient : ℝ) * (g * R).totient * g /
          ((g * Q) * (g * R))) *
        Overlap.exceptionalPrimeProduct ε (g * Q) (g * R) := by
    calc
      ((Overlap.closeCenterPairs ε (g * Q) (g * R)
          (Nat.mul_pos hg hQ) (Nat.mul_pos hg hR)).card : ℝ) ≤
          2 * ((g.totient : ℝ) ^ 2 / g) * Sieve.gcdPrimeWeight g (Q * R) *
            Sieve.pollingtonVaughanSieveConstant *
            Overlap.overlapMagnitudeCeil ε (g * Q) (g * R) *
            ((Q * R).totient : ℝ) / (Q * R) *
            Sieve.intervalExceptionalProduct (Q * R)
              (Overlap.overlapMagnitudeCeil ε (g * Q) (g * R)) := hraw
      _ = 2 * Sieve.pollingtonVaughanSieveConstant *
          (((g * Q).totient : ℝ) * (g * R).totient * g /
            ((g * Q) * (g * R))) *
          Overlap.overlapMagnitudeCeil ε (g * Q) (g * R) *
          Sieve.intervalExceptionalProduct (Q * R)
            (Overlap.overlapMagnitudeCeil ε (g * Q) (g * R)) := by
        rw [← hcancel]
        ring
      _ ≤ 4 * Sieve.pollingtonVaughanSieveConstant *
          (((g * Q).totient : ℝ) * (g * R).totient * g /
            ((g * Q) * (g * R))) *
          Overlap.exceptionalPrimeProduct ε (g * Q) (g * R) := by
        have hratioNonneg : 0 ≤ ((g * Q).totient : ℝ) * (g * R).totient * g /
            ((g * Q) * (g * R)) := by positivity
        have hprefixNonneg : 0 ≤ 2 * Sieve.pollingtonVaughanSieveConstant *
            (((g * Q).totient : ℝ) * (g * R).totient * g /
              ((g * Q) * (g * R))) :=
          mul_nonneg (mul_nonneg (by norm_num) hconstant) hratioNonneg
        have hceilReal : (Overlap.overlapMagnitudeCeil ε (g * Q) (g * R) : ℝ) ≤ 2 := by
          exact_mod_cast hceil
        have hintervalNonneg : 0 ≤ Sieve.intervalExceptionalProduct (Q * R)
            (Overlap.overlapMagnitudeCeil ε (g * Q) (g * R)) := by
          unfold Sieve.intervalExceptionalProduct
          positivity
        calc
          2 * Sieve.pollingtonVaughanSieveConstant *
                (((g * Q).totient : ℝ) * (g * R).totient * g /
                  ((g * Q) * (g * R))) *
                Overlap.overlapMagnitudeCeil ε (g * Q) (g * R) *
                Sieve.intervalExceptionalProduct (Q * R)
                  (Overlap.overlapMagnitudeCeil ε (g * Q) (g * R)) ≤
              2 * Sieve.pollingtonVaughanSieveConstant *
                (((g * Q).totient : ℝ) * (g * R).totient * g /
                  ((g * Q) * (g * R))) * 2 *
                Overlap.exceptionalPrimeProduct ε (g * Q) (g * R) := by
            calc
              2 * Sieve.pollingtonVaughanSieveConstant *
                    (((g * Q).totient : ℝ) * (g * R).totient * g /
                      ((g * Q) * (g * R))) *
                    Overlap.overlapMagnitudeCeil ε (g * Q) (g * R) *
                    Sieve.intervalExceptionalProduct (Q * R)
                      (Overlap.overlapMagnitudeCeil ε (g * Q) (g * R)) ≤
                  2 * Sieve.pollingtonVaughanSieveConstant *
                    (((g * Q).totient : ℝ) * (g * R).totient * g /
                      ((g * Q) * (g * R))) * 2 *
                    Sieve.intervalExceptionalProduct (Q * R)
                      (Overlap.overlapMagnitudeCeil ε (g * Q) (g * R)) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hceilReal hprefixNonneg) hintervalNonneg
              _ ≤ 2 * Sieve.pollingtonVaughanSieveConstant *
                    (((g * Q).totient : ℝ) * (g * R).totient * g /
                      ((g * Q) * (g * R))) * 2 *
                    Overlap.exceptionalPrimeProduct ε (g * Q) (g * R) :=
                mul_le_mul_of_nonneg_left hexceptional
                  (mul_nonneg hprefixNonneg (by norm_num))
          _ = 4 * Sieve.pollingtonVaughanSieveConstant *
                (((g * Q).totient : ℝ) * (g * R).totient * g /
                  ((g * Q) * (g * R))) *
                Overlap.exceptionalPrimeProduct ε (g * Q) (g * R) := by ring
  calc
    volume.real (ReducedFractions.paperEvent ε (g * Q) ∩
        ReducedFractions.paperEvent ε (g * R)) ≤
        (Overlap.closeCenterPairs ε (g * Q) (g * R)
          (Nat.mul_pos hg hQ) (Nat.mul_pos hg hR)).card *
            (2 * ε (g * Q)) := hvolume
    _ ≤ (4 * Sieve.pollingtonVaughanSieveConstant *
          (((g * Q).totient : ℝ) * (g * R).totient * g /
            ((g * Q) * (g * R))) *
          Overlap.exceptionalPrimeProduct ε (g * Q) (g * R)) *
        (2 * ε (g * Q)) := by
      exact mul_le_mul_of_nonneg_right hcount (mul_nonneg (by norm_num) (hε _))
    _ ≤ offDiagonalOverlapConstant * ReducedFractions.paperWeight ε (g * Q) *
        ReducedFractions.paperWeight ε (g * R) *
        Overlap.exceptionalPrimeProduct ε (g * Q) (g * R) := by
      have hlower' : (g : ℝ) ≤
          2 * (((g * Q : ℕ) : ℝ) * ((g * R : ℕ) : ℝ)) * ε (g * R) := by
        rw [hscale] at hlower
        nlinarith
      have hdenomPos : (0 : ℝ) < ((g * Q : ℕ) : ℝ) * ((g * R : ℕ) : ℝ) := by
        positivity
      have hratio : (g : ℝ) /
          (((g * Q : ℕ) : ℝ) * ((g * R : ℕ) : ℝ)) ≤ 2 * ε (g * R) := by
        rw [div_le_iff₀ hdenomPos]
        nlinarith [hlower']
      have hfactorNonneg : 0 ≤
          8 * Sieve.pollingtonVaughanSieveConstant * ((g * Q).totient : ℝ) *
            ((g * R).totient : ℝ) * ε (g * Q) := by
        exact mul_nonneg
          (mul_nonneg
            (mul_nonneg (mul_nonneg (by norm_num) hconstant) (Nat.cast_nonneg _))
            (Nat.cast_nonneg _))
          (hε _)
      have hbase := mul_le_mul_of_nonneg_left hratio hfactorNonneg
      have hbase' :
          4 * Sieve.pollingtonVaughanSieveConstant *
                (((g * Q).totient : ℝ) * (g * R).totient * g /
                  ((g * Q) * (g * R))) * (2 * ε (g * Q)) ≤
            offDiagonalOverlapConstant * ReducedFractions.paperWeight ε (g * Q) *
              ReducedFractions.paperWeight ε (g * R) := by
        unfold offDiagonalOverlapConstant ReducedFractions.paperWeight
        calc
          4 * Sieve.pollingtonVaughanSieveConstant *
                (((g * Q).totient : ℝ) * (g * R).totient * g /
                  ((g * Q) * (g * R))) * (2 * ε (g * Q)) =
              (8 * Sieve.pollingtonVaughanSieveConstant * ((g * Q).totient : ℝ) *
                ((g * R).totient : ℝ) * ε (g * Q)) *
                ((g : ℝ) / (((g * Q : ℕ) : ℝ) * ((g * R : ℕ) : ℝ))) := by
            push_cast
            ring
          _ ≤ (8 * Sieve.pollingtonVaughanSieveConstant * ((g * Q).totient : ℝ) *
                ((g * R).totient : ℝ) * ε (g * Q)) * (2 * ε (g * R)) := hbase
          _ = 16 * Sieve.pollingtonVaughanSieveConstant *
                (((g * Q).totient : ℝ) * ε (g * Q)) *
                (((g * R).totient : ℝ) * ε (g * R)) := by ring
      calc
        (4 * Sieve.pollingtonVaughanSieveConstant *
              (((g * Q).totient : ℝ) * (g * R).totient * g /
                ((g * Q) * (g * R))) *
              Overlap.exceptionalPrimeProduct ε (g * Q) (g * R)) *
            (2 * ε (g * Q)) =
            (4 * Sieve.pollingtonVaughanSieveConstant *
              (((g * Q).totient : ℝ) * (g * R).totient * g /
                ((g * Q) * (g * R))) * (2 * ε (g * Q))) *
              Overlap.exceptionalPrimeProduct ε (g * Q) (g * R) := by ring
        _ ≤ (offDiagonalOverlapConstant * ReducedFractions.paperWeight ε (g * Q) *
              ReducedFractions.paperWeight ε (g * R)) *
              Overlap.exceptionalPrimeProduct ε (g * Q) (g * R) :=
          mul_le_mul_of_nonneg_right hbase' hproductNonneg
        _ = offDiagonalOverlapConstant * ReducedFractions.paperWeight ε (g * Q) *
              ReducedFractions.paperWeight ε (g * R) *
              Overlap.exceptionalPrimeProduct ε (g * Q) (g * R) := rfl

lemma offDiagonalOverlapConstant_nonneg : 0 ≤ offDiagonalOverlapConstant := by
  unfold offDiagonalOverlapConstant
  exact mul_nonneg (by norm_num) Sieve.pollingtonVaughanSieveConstant_nonneg

theorem volume_paperEvent_inter_le_offDiagonal {ε : ℕ → ℝ}
    (hε : ∀ n, 0 ≤ ε n) {q r : ℕ}
    (hq : 0 < q) (hr : 0 < r) (hne : q ≠ r) :
    volume.real (ReducedFractions.paperEvent ε q ∩ ReducedFractions.paperEvent ε r) ≤
      offDiagonalOverlapConstant * ReducedFractions.paperWeight ε q *
        ReducedFractions.paperWeight ε r * Overlap.exceptionalPrimeProduct ε q r := by
  have hweightQ : 0 ≤ ReducedFractions.paperWeight ε q := by
    unfold ReducedFractions.paperWeight
    exact mul_nonneg (Nat.cast_nonneg _) (hε q)
  have hweightR : 0 ≤ ReducedFractions.paperWeight ε r := by
    unfold ReducedFractions.paperWeight
    exact mul_nonneg (Nat.cast_nonneg _) (hε r)
  have hproduct : 0 ≤ Overlap.exceptionalPrimeProduct ε q r :=
    (Overlap.one_le_exceptionalPrimeProduct ε q r).trans' zero_le_one
  by_cases hthreshold : (q.gcd r : ℝ) ≤ Overlap.overlapScale ε q r
  · have hbound := Overlap.volume_paperEvent_inter_le_pollingtonVaughan
      hε hq hr hne hthreshold
    calc
      volume.real (ReducedFractions.paperEvent ε q ∩ ReducedFractions.paperEvent ε r) ≤
          12 * Sieve.pollingtonVaughanSieveConstant *
            ReducedFractions.paperWeight ε q * ReducedFractions.paperWeight ε r *
            Overlap.exceptionalPrimeProduct ε q r := hbound
      _ ≤ offDiagonalOverlapConstant * ReducedFractions.paperWeight ε q *
            ReducedFractions.paperWeight ε r *
            Overlap.exceptionalPrimeProduct ε q r := by
        unfold offDiagonalOverlapConstant
        gcongr
        · exact Sieve.pollingtonVaughanSieveConstant_nonneg
        · norm_num
  · let g := q.gcd r
    let Q := q / g
    let R := r / g
    have hg : 0 < g := Nat.gcd_pos_of_pos_left r hq
    have hgq : g ∣ q := Nat.gcd_dvd_left q r
    have hgr : g ∣ r := Nat.gcd_dvd_right q r
    have hQ : 0 < Q := Nat.div_pos (Nat.le_of_dvd hq hgq) hg
    have hR : 0 < R := Nat.div_pos (Nat.le_of_dvd hr hgr) hg
    have hqeq : g * Q = q := Nat.mul_div_cancel' hgq
    have hreq : g * R = r := Nat.mul_div_cancel' hgr
    have hQR : Q.Coprime R := Nat.coprime_div_gcd_div_gcd hg
    have hne' : g * Q ≠ g * R := by simpa only [hqeq, hreq] using hne
    have hupper : Overlap.overlapScale ε (g * Q) (g * R) < (g : ℝ) := by
      simpa only [g, hqeq, hreq] using lt_of_not_ge hthreshold
    by_cases hzero : 2 * Overlap.overlapScale ε (g * Q) (g * R) < (g : ℝ)
    · have hvanish := volume_paperEvent_inter_eq_zero_of_two_overlap_lt hε
        hg hQ hR hne' hzero
      rw [hqeq, hreq] at hvanish
      rw [hvanish]
      exact mul_nonneg
        (mul_nonneg (mul_nonneg offDiagonalOverlapConstant_nonneg hweightQ) hweightR)
        hproduct
    · have hlower : (g : ℝ) ≤
          2 * Overlap.overlapScale ε (g * Q) (g * R) := le_of_not_gt hzero
      by_cases hεle : ε (g * Q) ≤ ε (g * R)
      · simpa only [hqeq, hreq] using
          (volume_paperEvent_inter_le_lowOverlap_of_le hε hg hQ hR hQR hne'
            hlower hupper hεle)
      · have hbound := volume_paperEvent_inter_le_lowOverlap_of_le hε hg hR hQ hQR.symm
          hne'.symm
          (by simpa only [Nat.gcd_comm, Overlap.overlapScale_comm] using hlower)
          (by simpa only [Nat.gcd_comm, Overlap.overlapScale_comm] using hupper)
          (le_of_not_ge hεle)
        rw [inter_comm, Overlap.exceptionalPrimeProduct_comm] at hbound
        simpa only [hqeq, hreq, mul_comm, mul_left_comm, mul_assoc] using hbound

def exceptionalLevels (S : Finset ℕ) : Finset ℕ :=
  (S ×ˢ S).image fun qr => exceptionalLevel qr.1 qr.2

def exceptionalExtra (ε : ℕ → ℝ) (q r : ℕ) : ℝ :=
  if Overlap.exceptionalPrimeProduct ε q r ≤ blockOverlapBase then 0
  else ReducedFractions.paperWeight ε q * ReducedFractions.paperWeight ε r *
    (blockOverlapBase * blockLayerRatio ^ exceptionalLevel q r)

def blockLevelContribution (ε : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n)
    (S : Finset ℕ) (m : ℕ) : ℝ :=
  if 0 < m then
    blockOverlapBase * blockLayerRatio ^ m *
      (GCDGraph.GraphData.exceptionalGraphData ε hε S
        (blockThreshold (m - 1) : ℝ)).toWeightedGraph.edgeMass
  else 0

noncomputable def exceptionalEdgeWeight (ε : ℕ → ℝ) (t : ℝ) (q r : ℕ) : ℝ := by
  classical
  exact if GCDGraph.WeightedGraph.exceptionalEdge ε t q r then
    ReducedFractions.paperWeight ε q * ReducedFractions.paperWeight ε r else 0

lemma exceptionalGraphData_edgeMass_eq (ε : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n)
    (S : Finset ℕ) (t : ℝ) :
    (GCDGraph.GraphData.exceptionalGraphData ε hε S t).toWeightedGraph.edgeMass =
      ∑ q ∈ S, ∑ r ∈ S, exceptionalEdgeWeight ε t q r := by
  classical
  simpa [exceptionalEdgeWeight, GCDGraph.GraphData.exceptionalGraphData,
    GCDGraph.WeightedGraph.exceptionalGraph] using
      (GCDGraph.WeightedGraph.denominatorGraph_edgeMass ε hε S
        (GCDGraph.WeightedGraph.exceptionalEdge ε t))

lemma exceptionalGraphData_leftMass_eq (ε : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n)
    (S : Finset ℕ) (t : ℝ) :
    (GCDGraph.GraphData.exceptionalGraphData ε hε S t).toWeightedGraph.leftMass =
      ∑ q ∈ S, ReducedFractions.paperWeight ε q := by
  classical
  change (GCDGraph.WeightedGraph.exceptionalGraph ε hε S t).leftMass = _
  unfold GCDGraph.WeightedGraph.exceptionalGraph
  exact GCDGraph.WeightedGraph.denominatorGraph_leftMass ε hε S
    (GCDGraph.WeightedGraph.exceptionalEdge ε t)

lemma exceptionalGraphData_rightMass_eq (ε : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n)
    (S : Finset ℕ) (t : ℝ) :
    (GCDGraph.GraphData.exceptionalGraphData ε hε S t).toWeightedGraph.rightMass =
      ∑ q ∈ S, ReducedFractions.paperWeight ε q := by
  classical
  change (GCDGraph.WeightedGraph.exceptionalGraph ε hε S t).rightMass = _
  unfold GCDGraph.WeightedGraph.exceptionalGraph
  exact GCDGraph.WeightedGraph.denominatorGraph_rightMass ε hε S
    (GCDGraph.WeightedGraph.exceptionalEdge ε t)

lemma paperWeight_nonneg {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n) (q : ℕ) :
    0 ≤ ReducedFractions.paperWeight ε q := by
  unfold ReducedFractions.paperWeight
  exact mul_nonneg (Nat.cast_nonneg _) (hε q)

lemma exceptionalExtra_nonneg {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n) (q r : ℕ) :
    0 ≤ exceptionalExtra ε q r := by
  unfold exceptionalExtra
  split_ifs
  · exact le_rfl
  · exact mul_nonneg
      (mul_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (hε q))
        (mul_nonneg (Nat.cast_nonneg _) (hε r)))
      (mul_nonneg blockOverlapBase_pos.le (pow_nonneg blockLayerRatio_pos.le _))

lemma weighted_exceptionalProduct_le_base_add_extra {ε : ℕ → ℝ}
    (hε : ∀ n, 0 ≤ ε n) (q r : ℕ) :
    ReducedFractions.paperWeight ε q * ReducedFractions.paperWeight ε r *
        Overlap.exceptionalPrimeProduct ε q r ≤
      blockOverlapBase * ReducedFractions.paperWeight ε q *
        ReducedFractions.paperWeight ε r + exceptionalExtra ε q r := by
  have hweights : 0 ≤ ReducedFractions.paperWeight ε q *
      ReducedFractions.paperWeight ε r :=
    mul_nonneg (paperWeight_nonneg hε q) (paperWeight_nonneg hε r)
  by_cases hbase : Overlap.exceptionalPrimeProduct ε q r ≤ blockOverlapBase
  · rw [exceptionalExtra, if_pos hbase, add_zero]
    have hbound := mul_le_mul_of_nonneg_left hbase hweights
    nlinarith
  · rw [exceptionalExtra, if_neg hbase]
    have hlayer := exceptionalPrimeProduct_le_base_mul_ratio_pow ε q r
      (exceptionalLevel q r) (largePrimeSum_exceptionalLevel_lt q r)
    have hbound := mul_le_mul_of_nonneg_left hlayer hweights
    have hbaseTerm : 0 ≤ blockOverlapBase * ReducedFractions.paperWeight ε q *
        ReducedFractions.paperWeight ε r := by
      exact mul_nonneg
        (mul_nonneg blockOverlapBase_pos.le (paperWeight_nonneg hε q))
        (paperWeight_nonneg hε r)
    nlinarith

lemma exceptionalExtra_eq_zero_of_level_zero {ε : ℕ → ℝ} {q r : ℕ}
    (hlevel : exceptionalLevel q r = 0) : exceptionalExtra ε q r = 0 := by
  have hlayer := exceptionalPrimeProduct_le_base_mul_ratio_pow ε q r
    (exceptionalLevel q r) (largePrimeSum_exceptionalLevel_lt q r)
  have hbase : Overlap.exceptionalPrimeProduct ε q r ≤ blockOverlapBase := by
    simpa only [hlevel, pow_zero, mul_one] using hlayer
  rw [exceptionalExtra, if_pos hbase]

lemma exceptionalEdgeWeight_nonneg {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n)
    (t : ℝ) (q r : ℕ) : 0 ≤ exceptionalEdgeWeight ε t q r := by
  classical
  unfold exceptionalEdgeWeight
  split_ifs
  · exact mul_nonneg (paperWeight_nonneg hε q) (paperWeight_nonneg hε r)
  · exact le_rfl

lemma exceptionalExtra_level_sum_le_contribution {ε : ℕ → ℝ}
    (hε : ∀ n, 0 ≤ ε n) (S : Finset ℕ) (hS : ∀ q ∈ S, 0 < q) (m : ℕ) :
    (∑ q ∈ S, ∑ r ∈ S,
      if exceptionalLevel q r = m then exceptionalExtra ε q r else 0) ≤
        blockLevelContribution ε hε S m := by
  classical
  by_cases hm : 0 < m
  · rw [blockLevelContribution, if_pos hm, exceptionalGraphData_edgeMass_eq]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q hq
    apply Finset.sum_le_sum
    intro r hr
    let coefficient := blockOverlapBase * blockLayerRatio ^ m
    have hcoefficient : 0 ≤ coefficient := by
      exact mul_nonneg blockOverlapBase_pos.le (pow_nonneg blockLayerRatio_pos.le _)
    by_cases hlevel : exceptionalLevel q r = m
    · by_cases hbase : Overlap.exceptionalPrimeProduct ε q r ≤ blockOverlapBase
      · rw [if_pos hlevel, exceptionalExtra, if_pos hbase]
        exact mul_nonneg hcoefficient
          (exceptionalEdgeWeight_nonneg hε (blockThreshold (m - 1) : ℝ) q r)
      · rcases exceptionalPrimeProduct_le_base_or_layerEdge (hS q hq) (hS r hr) with
          hbase' | ⟨hlevelPos, hedge, hlayer⟩
        · exact (hbase hbase').elim
        · have hedge' : GCDGraph.WeightedGraph.exceptionalEdge ε
              (blockThreshold (m - 1) : ℝ) q r := by
            simpa only [hlevel] using hedge
          rw [if_pos hlevel, exceptionalExtra, if_neg hbase]
          simp only [exceptionalEdgeWeight, hedge', if_true]
          rw [hlevel]
          simp only [mul_comm, mul_assoc]
          exact le_rfl
    · rw [if_neg hlevel]
      exact mul_nonneg hcoefficient
        (exceptionalEdgeWeight_nonneg hε (blockThreshold (m - 1) : ℝ) q r)
  · have hmzero : m = 0 := Nat.eq_zero_of_not_pos hm
    subst m
    rw [blockLevelContribution, if_neg (by omega)]
    have hsum : (∑ q ∈ S, ∑ r ∈ S,
        if exceptionalLevel q r = 0 then exceptionalExtra ε q r else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro q hq
      apply Finset.sum_eq_zero
      intro r hr
      by_cases hlevel : exceptionalLevel q r = 0
      · rw [if_pos hlevel, exceptionalExtra_eq_zero_of_level_zero hlevel]
      · rw [if_neg hlevel]
    rw [hsum]

lemma exceptionalExtra_sum_le_levelContributions {ε : ℕ → ℝ}
    (hε : ∀ n, 0 ≤ ε n) (S : Finset ℕ) (hS : ∀ q ∈ S, 0 < q) :
    (∑ q ∈ S, ∑ r ∈ S, exceptionalExtra ε q r) ≤
      ∑ m ∈ exceptionalLevels S, blockLevelContribution ε hε S m := by
  classical
  let pairs := S ×ˢ S
  let levels := exceptionalLevels S
  have hlevelMem : ∀ qr ∈ pairs, exceptionalLevel qr.1 qr.2 ∈ levels := by
    intro qr hqr
    unfold levels exceptionalLevels
    exact Finset.mem_image.mpr ⟨qr, hqr, rfl⟩
  have hdecomp :
      (∑ qr ∈ pairs, exceptionalExtra ε qr.1 qr.2) =
        ∑ m ∈ levels, ∑ qr ∈ pairs,
          if exceptionalLevel qr.1 qr.2 = m then exceptionalExtra ε qr.1 qr.2 else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro qr hqr
    rw [Finset.sum_eq_single (exceptionalLevel qr.1 qr.2)]
    · simp
    · intro m hm hne
      rw [if_neg]
      exact hne.symm
    · intro hnot
      exact (hnot (hlevelMem qr hqr)).elim
  have hpairs : (∑ qr ∈ pairs, exceptionalExtra ε qr.1 qr.2) =
      ∑ q ∈ S, ∑ r ∈ S, exceptionalExtra ε q r := by
    dsimp only [pairs]
    rw [Finset.sum_product]
  rw [← hpairs]
  change (∑ qr ∈ pairs, exceptionalExtra ε qr.1 qr.2) ≤ _
  rw [hdecomp]
  apply Finset.sum_le_sum
  intro m hm
  have hgroup := exceptionalExtra_level_sum_le_contribution hε S hS m
  have hpairsGroup :
      (∑ qr ∈ pairs,
        if exceptionalLevel qr.1 qr.2 = m then exceptionalExtra ε qr.1 qr.2 else 0) =
        ∑ q ∈ S, ∑ r ∈ S,
          if exceptionalLevel q r = m then exceptionalExtra ε q r else 0 := by
    dsimp only [pairs]
    rw [Finset.sum_product]
  rw [hpairsGroup]
  exact hgroup

lemma exceptionalEdgeConstant_nonneg : 0 ≤ GCDGraph.exceptionalEdgeConstant := by
  rw [GCDGraph.exceptionalEdgeConstant, GCDGraph.firstAlternativeEdgeConstant,
    GCDGraph.secondAlternativeEdgeConstant, GCDGraph.terminalQualityConstant,
    GCDGraph.gcdGraphSmallLoss]
  positivity

lemma blockLayerRatio_div_blockThresholdBase_le_half :
    blockLayerRatio / (blockThresholdBase : ℝ) ≤ 1 / 2 := by
  have hNat : 2 * 3 ^ 12 ≤ blockThresholdBase := by
    unfold blockThresholdBase
    calc
      2 * 3 ^ 12 ≤ 10 ^ 7 := by norm_num
      _ ≤ 10 ^ 2000 := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ 10 ^ 2000 + 1 := by omega
  have hReal : (2 : ℝ) * blockLayerRatio ≤ blockThresholdBase := by
    unfold blockLayerRatio
    exact_mod_cast hNat
  have hbaseReal : (0 : ℝ) < blockThresholdBase := by
    exact_mod_cast blockThresholdBase_pos
  rw [div_le_iff₀ hbaseReal]
  calc
    blockLayerRatio = (1 / 2 : ℝ) * (2 * blockLayerRatio) := by ring
    _ ≤ (1 / 2 : ℝ) * blockThresholdBase :=
      mul_le_mul_of_nonneg_left hReal (by norm_num)

lemma blockThreshold_pred {m : ℕ} (hm : 0 < m) :
    blockThreshold (m - 1) = blockThresholdBase ^ m := by
  unfold blockThreshold
  rw [Nat.sub_add_cancel hm]

lemma blockLevelContribution_le_geometric {ε : ℕ → ℝ}
    (hε : ∀ n, 0 ≤ ε n) (S : Finset ℕ) (hS : ∀ q ∈ S, 1 ≤ q)
    (hmass : ∑ q ∈ S, ReducedFractions.paperWeight ε q ≤ 3 / 2) (m : ℕ) :
    blockLevelContribution ε hε S m ≤
      blockOverlapBase * GCDGraph.exceptionalEdgeConstant * (1 / 2 : ℝ) ^ m := by
  by_cases hm : 0 < m
  · have hleft :
        (GCDGraph.GraphData.exceptionalGraphData ε hε S
          (blockThreshold (m - 1) : ℝ)).toWeightedGraph.leftMass ≤ 3 / 2 := by
      rw [exceptionalGraphData_leftMass_eq]
      exact hmass
    have hright :
        (GCDGraph.GraphData.exceptionalGraphData ε hε S
          (blockThreshold (m - 1) : ℝ)).toWeightedGraph.rightMass ≤ 3 / 2 := by
      rw [exceptionalGraphData_rightMass_eq]
      exact hmass
    have hedge := GCDGraph.GraphData.exceptionalGraphData_edgeMass_le hε S
      (blockThreshold (m - 1)) hS (blockThreshold_large (m - 1)) hleft hright
    have hcoefficient : 0 ≤ blockOverlapBase * blockLayerRatio ^ m :=
      mul_nonneg blockOverlapBase_pos.le (pow_nonneg blockLayerRatio_pos.le _)
    have hratioNonneg : 0 ≤ blockLayerRatio / (blockThresholdBase : ℝ) := by
      exact div_nonneg blockLayerRatio_pos.le (Nat.cast_nonneg _)
    rw [blockLevelContribution, if_pos hm]
    calc
      blockOverlapBase * blockLayerRatio ^ m *
            (GCDGraph.GraphData.exceptionalGraphData ε hε S
              (blockThreshold (m - 1) : ℝ)).toWeightedGraph.edgeMass ≤
          blockOverlapBase * blockLayerRatio ^ m *
            (GCDGraph.exceptionalEdgeConstant / blockThreshold (m - 1)) :=
        mul_le_mul_of_nonneg_left hedge hcoefficient
      _ = blockOverlapBase * GCDGraph.exceptionalEdgeConstant *
            (blockLayerRatio / (blockThresholdBase : ℝ)) ^ m := by
        rw [blockThreshold_pred hm, Nat.cast_pow, div_pow]
        ring
      _ ≤ blockOverlapBase * GCDGraph.exceptionalEdgeConstant * (1 / 2 : ℝ) ^ m := by
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hratioNonneg blockLayerRatio_div_blockThresholdBase_le_half m)
          (mul_nonneg blockOverlapBase_pos.le exceptionalEdgeConstant_nonneg)
  · have hmzero : m = 0 := Nat.eq_zero_of_not_pos hm
    subst m
    rw [blockLevelContribution, if_neg (by omega)]
    exact mul_nonneg
      (mul_nonneg blockOverlapBase_pos.le exceptionalEdgeConstant_nonneg)
      (pow_nonneg (by norm_num) _)

lemma blockLevelContributions_sum_le {ε : ℕ → ℝ}
    (hε : ∀ n, 0 ≤ ε n) (S : Finset ℕ) (hS : ∀ q ∈ S, 1 ≤ q)
    (hmass : ∑ q ∈ S, ReducedFractions.paperWeight ε q ≤ 3 / 2) :
    (∑ m ∈ exceptionalLevels S, blockLevelContribution ε hε S m) ≤
      2 * blockOverlapBase * GCDGraph.exceptionalEdgeConstant := by
  have hgeomSummable : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ m) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).summable
  have hgeom : (∑ m ∈ exceptionalLevels S, (1 / 2 : ℝ) ^ m) ≤ 2 := by
    calc
      (∑ m ∈ exceptionalLevels S, (1 / 2 : ℝ) ^ m) ≤
          ∑' m : ℕ, (1 / 2 : ℝ) ^ m :=
        hgeomSummable.sum_le_tsum (exceptionalLevels S)
          (fun m hm => pow_nonneg (by norm_num) _)
      _ = 2 := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
  have hfactorNonneg : 0 ≤ blockOverlapBase * GCDGraph.exceptionalEdgeConstant :=
    mul_nonneg blockOverlapBase_pos.le exceptionalEdgeConstant_nonneg
  calc
    (∑ m ∈ exceptionalLevels S, blockLevelContribution ε hε S m) ≤
        ∑ m ∈ exceptionalLevels S,
          blockOverlapBase * GCDGraph.exceptionalEdgeConstant * (1 / 2 : ℝ) ^ m := by
      apply Finset.sum_le_sum
      intro m hm
      exact blockLevelContribution_le_geometric hε S hS hmass m
    _ = (blockOverlapBase * GCDGraph.exceptionalEdgeConstant) *
          ∑ m ∈ exceptionalLevels S, (1 / 2 : ℝ) ^ m := by
      rw [Finset.mul_sum]
    _ ≤ (blockOverlapBase * GCDGraph.exceptionalEdgeConstant) * 2 :=
      mul_le_mul_of_nonneg_left hgeom hfactorNonneg
    _ = 2 * blockOverlapBase * GCDGraph.exceptionalEdgeConstant := by ring

lemma base_weight_product_sum (ε : ℕ → ℝ) (S : Finset ℕ) :
    (∑ q ∈ S, ∑ r ∈ S,
      blockOverlapBase * ReducedFractions.paperWeight ε q *
        ReducedFractions.paperWeight ε r) =
      blockOverlapBase * (∑ q ∈ S, ReducedFractions.paperWeight ε q) ^ 2 := by
  rw [pow_two]
  calc
    (∑ q ∈ S, ∑ r ∈ S,
        blockOverlapBase * ReducedFractions.paperWeight ε q *
          ReducedFractions.paperWeight ε r) =
        ∑ q ∈ S, (blockOverlapBase * ReducedFractions.paperWeight ε q) *
          ∑ r ∈ S, ReducedFractions.paperWeight ε r := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [Finset.mul_sum]
    _ = (∑ q ∈ S, blockOverlapBase * ReducedFractions.paperWeight ε q) *
          ∑ r ∈ S, ReducedFractions.paperWeight ε r := by
      rw [Finset.sum_mul]
    _ = blockOverlapBase * (∑ q ∈ S, ReducedFractions.paperWeight ε q) *
          ∑ r ∈ S, ReducedFractions.paperWeight ε r := by
      have hfactor : (∑ q ∈ S, blockOverlapBase * ReducedFractions.paperWeight ε q) =
          blockOverlapBase * ∑ q ∈ S, ReducedFractions.paperWeight ε q := by
        rw [Finset.mul_sum]
      rw [hfactor]
    _ = blockOverlapBase *
          ((∑ q ∈ S, ReducedFractions.paperWeight ε q) *
            ∑ r ∈ S, ReducedFractions.paperWeight ε r) := by ring

theorem weighted_exceptionalProduct_sum_le {ε : ℕ → ℝ}
    (hε : ∀ n, 0 ≤ ε n) (S : Finset ℕ) (hS : ∀ q ∈ S, 1 ≤ q)
    (hmass : ∑ q ∈ S, ReducedFractions.paperWeight ε q ≤ 3 / 2) :
    (∑ q ∈ S, ∑ r ∈ S,
      ReducedFractions.paperWeight ε q * ReducedFractions.paperWeight ε r *
        Overlap.exceptionalPrimeProduct ε q r) ≤
      blockOverlapBase * (9 / 4) +
        2 * blockOverlapBase * GCDGraph.exceptionalEdgeConstant := by
  have hmassNonneg : 0 ≤ ∑ q ∈ S, ReducedFractions.paperWeight ε q := by
    exact Finset.sum_nonneg fun q hq => paperWeight_nonneg hε q
  have hmassSq : (∑ q ∈ S, ReducedFractions.paperWeight ε q) ^ 2 ≤ 9 / 4 := by
    nlinarith
  have hbaseBound : blockOverlapBase *
      (∑ q ∈ S, ReducedFractions.paperWeight ε q) ^ 2 ≤
        blockOverlapBase * (9 / 4) :=
    mul_le_mul_of_nonneg_left hmassSq blockOverlapBase_pos.le
  have hextra := exceptionalExtra_sum_le_levelContributions hε S
    (fun q hq => Nat.zero_lt_one.trans_le (hS q hq))
  have hlevels := blockLevelContributions_sum_le hε S hS hmass
  calc
    (∑ q ∈ S, ∑ r ∈ S,
        ReducedFractions.paperWeight ε q * ReducedFractions.paperWeight ε r *
          Overlap.exceptionalPrimeProduct ε q r) ≤
        ∑ q ∈ S, ∑ r ∈ S,
          (blockOverlapBase * ReducedFractions.paperWeight ε q *
            ReducedFractions.paperWeight ε r + exceptionalExtra ε q r) := by
      apply Finset.sum_le_sum
      intro q hq
      apply Finset.sum_le_sum
      intro r hr
      exact weighted_exceptionalProduct_le_base_add_extra hε q r
    _ = (∑ q ∈ S, ∑ r ∈ S,
          blockOverlapBase * ReducedFractions.paperWeight ε q *
            ReducedFractions.paperWeight ε r) +
          ∑ q ∈ S, ∑ r ∈ S, exceptionalExtra ε q r := by
      simp only [Finset.sum_add_distrib]
    _ = blockOverlapBase * (∑ q ∈ S, ReducedFractions.paperWeight ε q) ^ 2 +
          ∑ q ∈ S, ∑ r ∈ S, exceptionalExtra ε q r := by
      rw [base_weight_product_sum]
    _ ≤ blockOverlapBase * (9 / 4) +
          2 * blockOverlapBase * GCDGraph.exceptionalEdgeConstant := by
      exact add_le_add hbaseBound (hextra.trans hlevels)

lemma diagonal_indicator_sum (ε : ℕ → ℝ) (S : Finset ℕ) :
    (∑ q ∈ S, ∑ r ∈ S,
      if q = r then
        volume.real (ReducedFractions.paperEvent ε q ∩ ReducedFractions.paperEvent ε q)
      else 0) =
      ∑ q ∈ S,
        volume.real (ReducedFractions.paperEvent ε q ∩ ReducedFractions.paperEvent ε q) := by
  classical
  apply Finset.sum_congr rfl
  intro q hq
  rw [Finset.sum_eq_single q]
  · simp
  · intro r hr hrq
    rw [if_neg]
    exact hrq.symm
  · intro hnot
    exact (hnot hq).elim

lemma constant_mul_double_sum (a : ℝ) (S : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ q ∈ S, ∑ r ∈ S, a * f q r) =
      a * ∑ q ∈ S, ∑ r ∈ S, f q r := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Finset.mul_sum]

def uniformBlockSecondMomentConstant : ℝ :=
  3 + offDiagonalOverlapConstant *
    (blockOverlapBase * (9 / 4) +
      2 * blockOverlapBase * GCDGraph.exceptionalEdgeConstant)

lemma uniformBlockSecondMomentConstant_pos : 0 < uniformBlockSecondMomentConstant := by
  have hboundNonneg : 0 ≤ blockOverlapBase * (9 / 4) +
      2 * blockOverlapBase * GCDGraph.exceptionalEdgeConstant := by
    exact add_nonneg
      (mul_nonneg blockOverlapBase_pos.le (by norm_num))
      (mul_nonneg
        (mul_nonneg (by norm_num) blockOverlapBase_pos.le)
        exceptionalEdgeConstant_nonneg)
  unfold uniformBlockSecondMomentConstant
  have := mul_nonneg offDiagonalOverlapConstant_nonneg hboundNonneg
  linarith

theorem double_intersection_sum_le_uniformConstant {ε : ℕ → ℝ}
    (hε : ∀ n, 0 ≤ ε n) (S : Finset ℕ) (hS : ∀ q ∈ S, 1 ≤ q)
    (hsmall : ∀ q ∈ S, ReducedFractions.ψ ε q ≤ 1 / 2)
    (hmass : ∑ q ∈ S, ReducedFractions.paperWeight ε q ≤ 3 / 2) :
    (∑ q ∈ S, ∑ r ∈ S,
      volume.real (ReducedFractions.paperEvent ε q ∩ ReducedFractions.paperEvent ε r)) ≤
        uniformBlockSecondMomentConstant := by
  classical
  have hdiag :
      (∑ q ∈ S, ∑ r ∈ S,
        if q = r then
          volume.real (ReducedFractions.paperEvent ε q ∩ ReducedFractions.paperEvent ε q)
        else 0) =
        2 * ∑ q ∈ S, ReducedFractions.paperWeight ε q := by
    rw [diagonal_indicator_sum]
    exact Overlap.sum_diagonal_intersections hε S
      (fun q hq => Nat.zero_lt_one.trans_le (hS q hq)) hsmall
  have hdiagBound : 2 * (∑ q ∈ S, ReducedFractions.paperWeight ε q) ≤ 3 := by
    linarith
  have hweighted := weighted_exceptionalProduct_sum_le hε S hS hmass
  have hoffBound := mul_le_mul_of_nonneg_left hweighted offDiagonalOverlapConstant_nonneg
  have hpoint : ∀ q ∈ S, ∀ r ∈ S,
      volume.real (ReducedFractions.paperEvent ε q ∩ ReducedFractions.paperEvent ε r) ≤
        (if q = r then
          volume.real (ReducedFractions.paperEvent ε q ∩ ReducedFractions.paperEvent ε q)
        else 0) +
        offDiagonalOverlapConstant *
          (ReducedFractions.paperWeight ε q * ReducedFractions.paperWeight ε r *
            Overlap.exceptionalPrimeProduct ε q r) := by
    intro q hq r hr
    by_cases hqr : q = r
    · subst r
      rw [if_pos rfl]
      apply le_add_of_nonneg_right
      exact mul_nonneg offDiagonalOverlapConstant_nonneg
        (mul_nonneg
          (mul_nonneg (paperWeight_nonneg hε q) (paperWeight_nonneg hε q))
          ((Overlap.one_le_exceptionalPrimeProduct ε q q).trans' zero_le_one))
    · rw [if_neg hqr, zero_add]
      simpa only [mul_assoc] using
        (volume_paperEvent_inter_le_offDiagonal hε
          (Nat.zero_lt_one.trans_le (hS q hq))
          (Nat.zero_lt_one.trans_le (hS r hr)) hqr)
  calc
    (∑ q ∈ S, ∑ r ∈ S,
        volume.real (ReducedFractions.paperEvent ε q ∩ ReducedFractions.paperEvent ε r)) ≤
        ∑ q ∈ S, ∑ r ∈ S,
          ((if q = r then
            volume.real (ReducedFractions.paperEvent ε q ∩ ReducedFractions.paperEvent ε q)
          else 0) +
          offDiagonalOverlapConstant *
            (ReducedFractions.paperWeight ε q * ReducedFractions.paperWeight ε r *
              Overlap.exceptionalPrimeProduct ε q r)) := by
      apply Finset.sum_le_sum
      intro q hq
      apply Finset.sum_le_sum
      intro r hr
      exact hpoint q hq r hr
    _ = (∑ q ∈ S, ∑ r ∈ S,
          if q = r then
            volume.real (ReducedFractions.paperEvent ε q ∩ ReducedFractions.paperEvent ε q)
          else 0) +
        (∑ q ∈ S, ∑ r ∈ S,
          offDiagonalOverlapConstant *
            (ReducedFractions.paperWeight ε q * ReducedFractions.paperWeight ε r *
              Overlap.exceptionalPrimeProduct ε q r)) := by
      simp only [Finset.sum_add_distrib]
    _ = 2 * (∑ q ∈ S, ReducedFractions.paperWeight ε q) +
        offDiagonalOverlapConstant *
          (∑ q ∈ S, ∑ r ∈ S,
            ReducedFractions.paperWeight ε q * ReducedFractions.paperWeight ε r *
              Overlap.exceptionalPrimeProduct ε q r) := by
      rw [hdiag, constant_mul_double_sum]
    _ ≤ 3 + offDiagonalOverlapConstant *
        (blockOverlapBase * (9 / 4) +
          2 * blockOverlapBase * GCDGraph.exceptionalEdgeConstant) :=
      add_le_add hdiagBound hoffBound
    _ = uniformBlockSecondMomentConstant := rfl

theorem smallRadius_hasUniformBlockSecondMoment {ε : ℕ → ℝ}
    (hε : ∀ q, 0 ≤ ε q)
    (hdiverges : ¬Summable fun q : ℕ =>
      q.totient * ReducedFractions.smallRadius ε q) :
    PositiveMeasure.HasUniformBlockSecondMoment (ReducedFractions.smallRadius ε) := by
  let ρ := ReducedFractions.smallRadius ε
  have hρ : ∀ q, 0 ≤ ρ q := ReducedFractions.smallRadius_nonneg hε
  refine ⟨uniformBlockSecondMomentConstant, uniformBlockSecondMomentConstant_pos, ?_⟩
  intro N
  let N' := max 1 N
  obtain ⟨S, hSN, hlower, hupper⟩ :=
    ReducedFractions.exists_smallRadius_normalized_block hε hdiverges N'
  have hSOne : ∀ q ∈ S, 1 ≤ q := by
    intro q hq
    exact (Nat.le_max_left 1 N).trans (hSN q hq)
  have hSN' : ∀ q ∈ S, N ≤ q := by
    intro q hq
    exact (Nat.le_max_right 1 N).trans (hSN q hq)
  have hmass : ∑ q ∈ S, ReducedFractions.paperWeight ρ q ≤ 3 / 2 := by
    simpa only [ρ, ReducedFractions.paperWeight_eq_totient_mul] using hupper
  have hvolume :
      ∑ q ∈ S, volume.real (ReducedFractions.paperEvent ρ q) =
        2 * ∑ q ∈ S, q.totient * ρ q := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    rw [ReducedFractions.volume_paperEvent_real_eq ρ hρ (hSOne q hq)
      (ReducedFractions.ψ_smallRadius_le_half ε q),
      ReducedFractions.paperWeight_eq_totient_mul]
  refine ⟨S, hSN', ?_, ?_⟩
  · rw [hvolume]
    linarith
  · exact double_intersection_sum_le_uniformConstant hρ S hSOne
      (fun q hq => ReducedFractions.ψ_smallRadius_le_half ε q) hmass

end

end Submission.BlockSecondMoment
