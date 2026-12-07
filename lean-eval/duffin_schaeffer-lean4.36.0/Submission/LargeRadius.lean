import Submission.BlockSecondMoment

open Set Filter MeasureTheory Metric

open scoped BigOperators ENNReal MeasureTheory Topology

namespace Submission.LargeRadius

noncomputable section

attribute [local irreducible] GCDGraph.gcdGraphSmallLoss

def distinctCloseCenterPairs (ρ : ℕ → ℝ) (q : ℕ) (hq : 0 < q) :
    Finset (UnitAddCircle × UnitAddCircle) :=
  (Overlap.closeCenterPairs ρ q q hq hq).filter fun yz => yz.1 ≠ yz.2

noncomputable def distinctPairToClosePair {ρ : ℕ → ℝ} {q : ℕ} {hq : 0 < q}
    (x : ↥(distinctCloseCenterPairs ρ q hq)) :
    ↥(Overlap.closeCenterPairs ρ q q hq hq) :=
  ⟨x.1, (Finset.mem_filter.mp x.2).1⟩

noncomputable def distinctCrossResidue {ρ : ℕ → ℝ} {q : ℕ} (hq : 0 < q)
    (x : ↥(distinctCloseCenterPairs ρ (q * 1) (Nat.mul_pos hq Nat.zero_lt_one))) :
    ZMod (q * 1 * 1) :=
  Overlap.closePairCrossResidue ρ q 1 1 hq Nat.zero_lt_one Nat.zero_lt_one
    (distinctPairToClosePair x)

lemma distinctCrossResidue_ne_zero {ρ : ℕ → ℝ} {q : ℕ} (hq : 0 < q)
    (x : ↥(distinctCloseCenterPairs ρ (q * 1) (Nat.mul_pos hq Nat.zero_lt_one))) :
    distinctCrossResidue hq x ≠ 0 := by
  have hqOne : 0 < q * 1 := Nat.mul_pos hq Nat.zero_lt_one
  have hxClose := (Overlap.mem_closeCenterPairs hqOne hqOne x.1.1 x.1.2).mp
    (Finset.mem_filter.mp x.2).1
  have hxy : x.1.1 ≠ x.1.2 := (Finset.mem_filter.mp x.2).2
  let a := Overlap.centerNumerator (q * 1) hqOne x.1.1 hxClose.1
  let b := Overlap.centerNumerator (q * 1) hqOne x.1.2 hxClose.2.1
  intro hzero
  have hcast : (a : ZMod (q * 1 * 1)) = b := by
    have hsub : (a : ZMod (q * 1 * 1)) - b = 0 := by
      simpa [distinctCrossResidue, Overlap.closePairCrossResidue,
        Overlap.closePairNumerators, distinctPairToClosePair, a, b] using hzero
    exact sub_eq_zero.mp hsub
  have habMod : a ≡ b [MOD q * 1 * 1] :=
    (ZMod.natCast_eq_natCast_iff a b (q * 1 * 1)).mp hcast
  have ha : a < q * 1 * 1 := by
    dsimp only [a]
    have := Overlap.centerNumerator_lt (q * 1) hqOne x.1.1 hxClose.1
    omega
  have hb : b < q * 1 * 1 := by
    dsimp only [b]
    have := Overlap.centerNumerator_lt (q * 1) hqOne x.1.2 hxClose.2.1
    omega
  have hab : a = b := habMod.eq_of_lt_of_lt ha hb
  have hfrac : (a : ℝ) / (q * 1) = (b : ℝ) / (q * 1) := by rw [hab]
  apply hxy
  calc
    x.1.1 = ↑((a : ℝ) / (q * 1)) := by
      simpa only [a, Nat.cast_mul, Nat.cast_one] using
        Overlap.center_eq_fraction (q * 1) hqOne x.1.1 hxClose.1
    _ = ↑((b : ℝ) / (q * 1)) := congrArg (fun t : ℝ => (t : UnitAddCircle)) hfrac
    _ = x.1.2 := by
      simpa only [b, Nat.cast_mul, Nat.cast_one] using
        (Overlap.center_eq_fraction (q * 1) hqOne x.1.2 hxClose.2.1).symm

lemma distinctCrossResidue_mem_admissible {ρ : ℕ → ℝ} {q : ℕ} (hq : 0 < q)
    (x : ↥(distinctCloseCenterPairs ρ (q * 1) (Nat.mul_pos hq Nat.zero_lt_one))) :
    distinctCrossResidue hq x ∈ @Overlap.admissibleResidues (q * 1 * 1) 1
      (Overlap.overlapMagnitudeCeil ρ (q * 1) (q * 1)) ⟨by omega⟩ := by
  letI : NeZero (q * 1 * 1) := ⟨by omega⟩
  let u := distinctCrossResidue hq x
  have hxClose := (Overlap.mem_closeCenterPairs (Nat.mul_pos hq Nat.zero_lt_one)
    (Nat.mul_pos hq Nat.zero_lt_one) x.1.1 x.1.2).mp
    (Finset.mem_filter.mp x.2).1
  have hune : u ≠ 0 := distinctCrossResidue_ne_zero hq x
  have hnzero : u.valMinAbs.natAbs ≠ 0 := by
    intro hn
    apply hune
    rw [← ZMod.valMinAbs_eq_zero, ← Int.natAbs_eq_zero]
    exact hn
  have hone : 1 ≤ u.valMinAbs.natAbs := Nat.one_le_iff_ne_zero.mpr hnzero
  have hmag := Overlap.closePairCrossResidue_natAbs_lt_two_overlap_div
    (ε := ρ) hq Nat.zero_lt_one Nat.zero_lt_one hxClose.1 hxClose.2.1 hxClose.2.2
  simp only [Nat.mul_one] at hmag
  have hmagU : (u.valMinAbs.natAbs : ℝ) <
      2 * Overlap.overlapScale ρ q q / q := by
    simpa [u, distinctCrossResidue, Overlap.closePairCrossResidue,
      Overlap.closePairNumerators, distinctPairToClosePair] using hmag
  have hN : Overlap.overlapMagnitudeCeil ρ (q * 1) (q * 1) =
      Overlap.overlapMagnitudeCeil ρ q q := by simp only [Nat.mul_one]
  have hceil : u.valMinAbs.natAbs ≤ Overlap.overlapMagnitudeCeil ρ (q * 1) (q * 1) := by
    rw [hN]
    have hreal : (u.valMinAbs.natAbs : ℝ) ≤
        (Overlap.overlapMagnitudeCeil ρ q q : ℕ) :=
      hmagU.le.trans (by simpa only [Overlap.overlapMagnitudeCeil, Nat.gcd_self] using
        (Nat.le_ceil (2 * Overlap.overlapScale ρ q q / (q : ℝ))))
    exact_mod_cast hreal
  have hrange : u.valMinAbs.natAbs ∈
      Finset.Ico 1 (1 + Overlap.overlapMagnitudeCeil ρ (q * 1) (q * 1)) := by
    rw [Finset.mem_Ico]
    omega
  simpa only [Overlap.admissibleResidues, Finset.mem_filter, Finset.mem_univ,
    true_and, u] using And.intro hrange (Nat.coprime_one_left u.valMinAbs.natAbs)

noncomputable def distinctCloseResidueFiber (ρ : ℕ → ℝ) (q : ℕ) (hq : 0 < q)
    (u : ZMod (q * 1 * 1)) :=
  (distinctCloseCenterPairs ρ (q * 1) (Nat.mul_pos hq Nat.zero_lt_one)).attach.filter
    fun x => distinctCrossResidue hq x = u

noncomputable def distinctFiberToCloseFiber {ρ : ℕ → ℝ} {q : ℕ} (hq : 0 < q)
    (u : ZMod (q * 1 * 1)) (x : ↥(distinctCloseResidueFiber ρ q hq u)) :
    ↥(Overlap.closeResidueFiber ρ q 1 1 hq Nat.zero_lt_one Nat.zero_lt_one u) := by
  let y := distinctPairToClosePair x.1
  refine ⟨y, ?_⟩
  unfold Overlap.closeResidueFiber
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_attach _ y, ?_⟩
  exact (Finset.mem_filter.mp x.2).2

lemma distinctFiberToCloseFiber_injective {ρ : ℕ → ℝ} {q : ℕ} (hq : 0 < q)
    (u : ZMod (q * 1 * 1)) :
    Function.Injective (distinctFiberToCloseFiber (ρ := ρ) hq u) := by
  intro x y hxy
  apply Subtype.ext
  apply Subtype.ext
  have hval := congrArg (fun z => z.1.1) hxy
  simpa [distinctFiberToCloseFiber, distinctPairToClosePair] using hval

lemma gcdPrimeWeight_one (q : ℕ) : Sieve.gcdPrimeWeight q 1 = 1 := by
  unfold Sieve.gcdPrimeWeight
  apply Finset.prod_eq_one
  intro p hp
  have hpData := Finset.mem_filter.mp hp
  exact (Nat.prime_of_mem_primeFactors hpData.1).not_dvd_one hpData.2 |>.elim

lemma distinctCloseResidueFiber_card_le {ρ : ℕ → ℝ} {q : ℕ} (hq : 0 < q)
    (u : ZMod (q * 1 * 1)) :
    ((distinctCloseResidueFiber ρ q hq u).card : ℝ) ≤
      ((q.totient : ℝ) ^ 2 / q) * Sieve.gcdPrimeWeight q u.val := by
  have hcard : (distinctCloseResidueFiber ρ q hq u).card ≤
      (Overlap.closeResidueFiber ρ q 1 1 hq Nat.zero_lt_one Nat.zero_lt_one u).card := by
    have hinj := Fintype.card_le_of_injective (distinctFiberToCloseFiber (ρ := ρ) hq u)
      (distinctFiberToCloseFiber_injective (ρ := ρ) hq u)
    simpa only [Fintype.card_coe] using hinj
  have hclose := Overlap.closeResidueFiber_card_le (ε := ρ)
    hq Nat.zero_lt_one Nat.zero_lt_one (Nat.coprime_one_left 1) u
  calc
    ((distinctCloseResidueFiber ρ q hq u).card : ℝ) ≤
        ((Overlap.closeResidueFiber ρ q 1 1 hq Nat.zero_lt_one Nat.zero_lt_one u).card : ℝ) := by
      exact_mod_cast hcard
    _ ≤ ((q.totient : ℝ) ^ 2 / q) * Sieve.gcdPrimeWeight q u.val := by
      simpa only [gcdPrimeWeight_one, mul_one] using hclose

private theorem distinctCloseCenterPairs_card_le_mul_one {ρ : ℕ → ℝ} {q : ℕ}
    (hq : 0 < q) :
    ((distinctCloseCenterPairs ρ (q * 1) (Nat.mul_pos hq Nat.zero_lt_one)).card : ℝ) ≤
      2 * Sieve.pollingtonVaughanSieveConstant *
        ((q.totient : ℝ) ^ 2 / q) * Overlap.overlapMagnitudeCeil ρ (q * 1) (q * 1) := by
  classical
  let pairs := distinctCloseCenterPairs ρ (q * 1) (Nat.mul_pos hq Nat.zero_lt_one)
  let N := Overlap.overlapMagnitudeCeil ρ (q * 1) (q * 1)
  letI : NeZero (q * 1 * 1) := ⟨by omega⟩
  have hmaps : ∀ x ∈ pairs.attach,
      distinctCrossResidue hq x ∈ Overlap.admissibleResidues (q * 1 * 1) 1 N := by
    intro x hx
    exact distinctCrossResidue_mem_admissible hq x
  have hcardNat : pairs.card = ∑ u ∈ Overlap.admissibleResidues (q * 1 * 1) 1 N,
      (distinctCloseResidueFiber ρ q hq u).card := by
    have hfiber := Finset.card_eq_sum_card_fiberwise hmaps
    simpa only [pairs, distinctCloseResidueFiber, N, Finset.card_attach] using hfiber
  have hfactor : 0 ≤ ((q.totient : ℝ) ^ 2 / q) := by positivity
  calc
    (pairs.card : ℝ) = ∑ u ∈ Overlap.admissibleResidues (q * 1 * 1) 1 N,
        ((distinctCloseResidueFiber ρ q hq u).card : ℝ) := by
      exact_mod_cast hcardNat
    _ ≤ ∑ u ∈ Overlap.admissibleResidues (q * 1 * 1) 1 N,
        (((q.totient : ℝ) ^ 2 / q) * Sieve.gcdPrimeWeight q u.val) := by
      apply Finset.sum_le_sum
      intro u hu
      exact distinctCloseResidueFiber_card_le hq u
    _ = ((q.totient : ℝ) ^ 2 / q) *
        ∑ u ∈ Overlap.admissibleResidues (q * 1 * 1) 1 N,
          Sieve.gcdPrimeWeight q u.val := by
      rw [Finset.mul_sum]
    _ = ((q.totient : ℝ) ^ 2 / q) *
        ∑ u ∈ Overlap.admissibleResidues (q * 1 * 1) 1 N,
          Sieve.gcdPrimeWeight q u.valMinAbs.natAbs := by
      apply congrArg
      apply Finset.sum_congr rfl
      intro u hu
      exact Overlap.gcdPrimeWeight_val_eq_natAbs_valMinAbs (by omega)
        (by simp) u
    _ ≤ ((q.totient : ℝ) ^ 2 / q) *
        (2 * ∑ n ∈ Finset.Ico 1 (1 + N),
          if (1 : ℕ).Coprime n then Sieve.gcdPrimeWeight q n else 0) := by
      exact mul_le_mul_of_nonneg_left
        (Overlap.sum_admissibleResidues_gcdPrimeWeight_le q (q * 1 * 1) 1 N) hfactor
    _ ≤ ((q.totient : ℝ) ^ 2 / q) *
        (2 * (Sieve.pollingtonVaughanSieveConstant * N)) := by
      gcongr
      simpa [Sieve.intervalExceptionalProduct] using
        (Sieve.weighted_coprime_sum_le_pollingtonVaughan q 1 N one_ne_zero)
    _ = 2 * Sieve.pollingtonVaughanSieveConstant *
        ((q.totient : ℝ) ^ 2 / q) * Overlap.overlapMagnitudeCeil ρ (q * 1) (q * 1) := by
      dsimp only [N]
      ring

theorem distinctCloseCenterPairs_card_le {ρ : ℕ → ℝ} {q : ℕ} (hq : 0 < q) :
    ((distinctCloseCenterPairs ρ q hq).card : ℝ) ≤
      2 * Sieve.pollingtonVaughanSieveConstant *
        ((q.totient : ℝ) ^ 2 / q) * Overlap.overlapMagnitudeCeil ρ q q := by
  simpa only [Nat.mul_one] using distinctCloseCenterPairs_card_le_mul_one (ρ := ρ) hq

lemma volume_ball_real_eq {y : UnitAddCircle} {r : ℝ}
    (hr : 0 ≤ r) (hrhalf : r ≤ 1 / 2) :
    volume.real (Metric.ball y r) = 2 * r := by
  rw [measureReal_def, ← measure_congr AddCircle.closedBall_ae_eq_ball,
    AddCircle.volume_closedBall, min_eq_right (by linarith),
    ENNReal.toReal_ofReal (mul_nonneg (by norm_num) hr)]

lemma closeCenterPairs_card_le_totient_add_distinct {ρ : ℕ → ℝ} {q : ℕ}
    (hq : 0 < q) :
    (Overlap.closeCenterPairs ρ q q hq hq).card ≤
      q.totient + (distinctCloseCenterPairs ρ q hq).card := by
  classical
  let close := Overlap.closeCenterPairs ρ q q hq hq
  change close.card ≤ q.totient + (close.filter fun yz => yz.1 ≠ yz.2).card
  have hdiag : (close.filter fun yz => ¬yz.1 ≠ yz.2).card ≤ q.totient := by
    calc
      (close.filter fun yz => ¬yz.1 ≠ yz.2).card ≤
          (Overlap.exactCenters q hq).diag.card := by
        apply Finset.card_le_card
        intro yz hyz
        have hyzData := Finset.mem_filter.mp hyz
        have hclose := (Overlap.mem_closeCenterPairs hq hq yz.1 yz.2).mp hyzData.1
        rw [Finset.mem_diag]
        exact ⟨(Overlap.mem_exactCenters hq yz.1).mpr hclose.1,
          not_ne_iff.mp hyzData.2⟩
      _ = q.totient := by rw [Finset.diag_card, Overlap.card_exactCenters hq]
  have hpartition := Finset.card_filter_add_card_filter_not
    (s := close) (p := fun yz => yz.1 ≠ yz.2)
  omega

lemma overlapMagnitudeCeil_self_le {ρ : ℕ → ℝ} {q : ℕ} (hq : 0 < q)
    (hlarge : 1 / 2 ≤ ReducedFractions.ψ ρ q) :
    (Overlap.overlapMagnitudeCeil ρ q q : ℝ) ≤
      4 * ReducedFractions.ψ ρ q := by
  have harg : (2 : ℝ)⁻¹ ≤ 2 * ReducedFractions.ψ ρ q := by linarith
  have hceil := Nat.ceil_le_two_mul harg
  have heq : Overlap.overlapMagnitudeCeil ρ q q =
      ⌈2 * ReducedFractions.ψ ρ q⌉₊ := by
    unfold Overlap.overlapMagnitudeCeil Overlap.overlapScale
    rw [Nat.gcd_self, max_self]
    field_simp
  rw [heq]
  linarith

lemma centerBall_double_sum_le {ρ : ℕ → ℝ} (hρ : ∀ q, 0 ≤ ρ q)
    {q : ℕ} (hq : 0 < q) (hrhalf : ρ q ≤ 1 / 2)
    (hlarge : 1 / 2 ≤ ReducedFractions.ψ ρ q) :
    (∑ y ∈ Overlap.exactCenters q hq, ∑ z ∈ Overlap.exactCenters q hq,
      volume.real (Metric.ball y (ρ q) ∩ Metric.ball z (ρ q))) ≤
      2 * ReducedFractions.paperWeight ρ q +
        16 * Sieve.pollingtonVaughanSieveConstant *
          ReducedFractions.paperWeight ρ q ^ 2 := by
  classical
  let centers := Overlap.exactCenters q hq
  let close := Overlap.closeCenterPairs ρ q q hq hq
  let ballIntersection : UnitAddCircle × UnitAddCircle → ℝ := fun yz =>
    volume.real (Metric.ball yz.1 (ρ q) ∩ Metric.ball yz.2 (ρ q))
  have hsumClose :
      (∑ y ∈ centers, ∑ z ∈ centers,
        volume.real (Metric.ball y (ρ q) ∩ Metric.ball z (ρ q))) =
        ∑ yz ∈ close, ballIntersection yz := by
    calc
      (∑ y ∈ centers, ∑ z ∈ centers,
          volume.real (Metric.ball y (ρ q) ∩ Metric.ball z (ρ q))) =
          ∑ yz ∈ centers ×ˢ centers, ballIntersection yz := by
        rw [Finset.sum_product]
      _ = ∑ yz ∈ centers ×ˢ centers,
          if dist yz.1 yz.2 < ρ q + ρ q then ballIntersection yz else 0 := by
        apply Finset.sum_congr rfl
        intro yz hyz
        by_cases hclose : dist yz.1 yz.2 < ρ q + ρ q
        · rw [if_pos hclose]
        · rw [if_neg hclose]
          have hdisjoint : Disjoint (Metric.ball yz.1 (ρ q)) (Metric.ball yz.2 (ρ q)) :=
            Metric.ball_disjoint_ball (le_of_not_gt hclose)
          simp only [ballIntersection, Set.disjoint_iff_inter_eq_empty.mp hdisjoint]
          simp
      _ = ∑ yz ∈ close, ballIntersection yz := by
        simp only [close, centers, Overlap.closeCenterPairs, Finset.sum_filter]
  have hsumCard : (∑ yz ∈ close, ballIntersection yz) ≤ close.card * (2 * ρ q) := by
    calc
      (∑ yz ∈ close, ballIntersection yz) ≤ ∑ _yz ∈ close, 2 * ρ q := by
        apply Finset.sum_le_sum
        intro yz hyz
        simp only [ballIntersection]
        rw [← volume_ball_real_eq (hρ q) hrhalf]
        exact measureReal_mono inter_subset_left
      _ = close.card * (2 * ρ q) := by
        rw [Finset.sum_const, nsmul_eq_mul]
  have hcloseCard : (close.card : ℝ) ≤
      q.totient + (distinctCloseCenterPairs ρ q hq).card := by
    exact_mod_cast closeCenterPairs_card_le_totient_add_distinct (ρ := ρ) hq
  have hdistinct := distinctCloseCenterPairs_card_le (ρ := ρ) hq
  have hceil := overlapMagnitudeCeil_self_le hq hlarge
  have hqReal : (0 : ℝ) < q := by exact_mod_cast hq
  have hrNonneg : 0 ≤ 2 * ρ q := mul_nonneg (by norm_num) (hρ q)
  have hfactorNonneg : 0 ≤
      2 * Sieve.pollingtonVaughanSieveConstant * ((q.totient : ℝ) ^ 2 / q) := by
    exact mul_nonneg
      (mul_nonneg (by norm_num) Sieve.pollingtonVaughanSieveConstant_nonneg)
      (div_nonneg (sq_nonneg _) hqReal.le)
  rw [hsumClose]
  calc
    (∑ yz ∈ close, ballIntersection yz) ≤ close.card * (2 * ρ q) := hsumCard
    _ ≤ ((q.totient : ℝ) + (distinctCloseCenterPairs ρ q hq).card) *
        (2 * ρ q) := mul_le_mul_of_nonneg_right hcloseCard hrNonneg
    _ ≤ ((q.totient : ℝ) +
        2 * Sieve.pollingtonVaughanSieveConstant * ((q.totient : ℝ) ^ 2 / q) *
          Overlap.overlapMagnitudeCeil ρ q q) * (2 * ρ q) := by
      gcongr
    _ ≤ ((q.totient : ℝ) +
        2 * Sieve.pollingtonVaughanSieveConstant * ((q.totient : ℝ) ^ 2 / q) *
          (4 * ReducedFractions.ψ ρ q)) * (2 * ρ q) := by
      gcongr
    _ = 2 * ReducedFractions.paperWeight ρ q +
        16 * Sieve.pollingtonVaughanSieveConstant *
          ReducedFractions.paperWeight ρ q ^ 2 := by
      unfold ReducedFractions.paperWeight ReducedFractions.ψ
      field_simp
      ring

def denominatorLowerConstant : ℝ :=
  1 + 4 * Sieve.pollingtonVaughanSieveConstant

lemma denominatorLowerConstant_pos : 0 < denominatorLowerConstant := by
  unfold denominatorLowerConstant
  have := Sieve.pollingtonVaughanSieveConstant_nonneg
  linarith

lemma paperEvent_second_moment_bound {ρ : ℕ → ℝ} (hρ : ∀ q, 0 ≤ ρ q)
    {q : ℕ} (hq : 0 < q) (hrhalf : ρ q ≤ 1 / 2)
    (hlarge : 1 / 2 ≤ ReducedFractions.ψ ρ q) :
    (2 * ReducedFractions.paperWeight ρ q) ^ 2 ≤
      volume.real (ReducedFractions.paperEvent ρ q) *
        (2 * ReducedFractions.paperWeight ρ q +
          16 * Sieve.pollingtonVaughanSieveConstant *
            ReducedFractions.paperWeight ρ q ^ 2) := by
  let centers := Overlap.exactCenters q hq
  have hfirst :
      (∑ y ∈ centers, volume.real (Metric.ball y (ρ q))) =
        2 * ReducedFractions.paperWeight ρ q := by
    calc
      (∑ y ∈ centers, volume.real (Metric.ball y (ρ q))) =
          ∑ _y ∈ centers, 2 * ρ q := by
        apply Finset.sum_congr rfl
        intro y hy
        exact volume_ball_real_eq (hρ q) hrhalf
      _ = centers.card * (2 * ρ q) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = 2 * ReducedFractions.paperWeight ρ q := by
        simp only [centers, Overlap.card_exactCenters hq]
        unfold ReducedFractions.paperWeight
        ring
  have hevent :
      (⋃ y ∈ centers, Metric.ball y (ρ q)) = ReducedFractions.paperEvent ρ q := by
    rw [ReducedFractions.paperEvent_eq_approximationEvent,
      Helpers.approximationEvent, if_pos hq,
      Overlap.approxAddOrderOf_eq_biUnion_exactCenters ρ hq]
  have hsecond := SecondMoment.finite_family_second_moment volume
    (fun y : UnitAddCircle => Metric.ball y (ρ q)) centers
    (fun _ => measurableSet_ball)
  have hdouble := centerBall_double_sum_le hρ hq hrhalf hlarge
  rw [hfirst, hevent] at hsecond
  exact hsecond.trans (mul_le_mul_of_nonneg_left hdouble measureReal_nonneg)

lemma paperWeight_pos_of_large {ρ : ℕ → ℝ} {q : ℕ} (hq : 0 < q)
    (hlarge : 1 / 2 ≤ ReducedFractions.ψ ρ q) :
    0 < ReducedFractions.paperWeight ρ q := by
  have hqReal : (0 : ℝ) < q := by exact_mod_cast hq
  have hr : 0 < ρ q := by
    unfold ReducedFractions.ψ at hlarge
    nlinarith
  unfold ReducedFractions.paperWeight
  exact mul_pos (by exact_mod_cast Nat.totient_pos.mpr hq) hr

theorem volume_paperEvent_real_ge_linear {ρ : ℕ → ℝ} (hρ : ∀ q, 0 ≤ ρ q)
    {q : ℕ} (hq : 0 < q) (hrhalf : ρ q ≤ 1 / 2)
    (hlarge : 1 / 2 ≤ ReducedFractions.ψ ρ q)
    (hweight : ReducedFractions.paperWeight ρ q ≤ 1 / 2) :
    (2 / denominatorLowerConstant) * ReducedFractions.paperWeight ρ q ≤
      volume.real (ReducedFractions.paperEvent ρ q) := by
  let weight := ReducedFractions.paperWeight ρ q
  let eventMeasure := volume.real (ReducedFractions.paperEvent ρ q)
  have hweightPos : 0 < weight := paperWeight_pos_of_large hq hlarge
  have heventNonneg : 0 ≤ eventMeasure := measureReal_nonneg
  have hC := Sieve.pollingtonVaughanSieveConstant_nonneg
  have hweight' : weight ≤ 1 / 2 := by simpa only [weight] using hweight
  have hquad := paperEvent_second_moment_bound hρ hq hrhalf hlarge
  have hdenomBound :
      2 * weight + 16 * Sieve.pollingtonVaughanSieveConstant * weight ^ 2 ≤
        2 * weight * denominatorLowerConstant := by
    have hwSq : weight ^ 2 ≤ (1 / 2) * weight := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right hweight' hweightPos.le
    have hmul :
        16 * Sieve.pollingtonVaughanSieveConstant * weight ^ 2 ≤
          16 * Sieve.pollingtonVaughanSieveConstant * ((1 / 2) * weight) :=
      mul_le_mul_of_nonneg_left hwSq
        (mul_nonneg (by norm_num) hC)
    unfold denominatorLowerConstant
    nlinarith
  have hscaled := hquad.trans
    (mul_le_mul_of_nonneg_left hdenomBound heventNonneg)
  have hcancel : 2 * weight ≤ eventMeasure * denominatorLowerConstant := by
    have htwoWeight : 0 < 2 * weight := mul_pos (by norm_num) hweightPos
    apply (mul_le_mul_iff_left₀ htwoWeight).mp
    calc
      (2 * weight) * (2 * weight) = (2 * ReducedFractions.paperWeight ρ q) ^ 2 := by
        simp only [weight, pow_two]
      _ ≤ volume.real (ReducedFractions.paperEvent ρ q) *
          (2 * ReducedFractions.paperWeight ρ q * denominatorLowerConstant) := hscaled
      _ = (eventMeasure * denominatorLowerConstant) * (2 * weight) := by
        simp only [weight, eventMeasure]
        ring
  rw [div_mul_eq_mul_div, div_le_iff₀ denominatorLowerConstant_pos]
  simpa only [mul_comm] using hcancel

theorem volume_paperEvent_real_ge_uniform {ρ : ℕ → ℝ} (hρ : ∀ q, 0 ≤ ρ q)
    {q : ℕ} (hq : 0 < q) (hrhalf : ρ q ≤ 1 / 2)
    (hlarge : 1 / 2 ≤ ReducedFractions.ψ ρ q)
    (hweight : 1 / 2 ≤ ReducedFractions.paperWeight ρ q) :
    1 / denominatorLowerConstant ≤
      volume.real (ReducedFractions.paperEvent ρ q) := by
  let weight := ReducedFractions.paperWeight ρ q
  let eventMeasure := volume.real (ReducedFractions.paperEvent ρ q)
  have hweightPos : 0 < weight := paperWeight_pos_of_large hq hlarge
  have heventNonneg : 0 ≤ eventMeasure := measureReal_nonneg
  have hC := Sieve.pollingtonVaughanSieveConstant_nonneg
  have hweight' : 1 / 2 ≤ weight := by simpa only [weight] using hweight
  have hquad := paperEvent_second_moment_bound hρ hq hrhalf hlarge
  have hdenomBound :
      2 * weight + 16 * Sieve.pollingtonVaughanSieveConstant * weight ^ 2 ≤
        (2 * weight) ^ 2 * denominatorLowerConstant := by
    dsimp only [weight]
    unfold denominatorLowerConstant
    nlinarith [hweight']
  have hscaled := hquad.trans
    (mul_le_mul_of_nonneg_left hdenomBound heventNonneg)
  have hcancel : 1 ≤ eventMeasure * denominatorLowerConstant := by
    have hsquarePos : 0 < (2 * weight) ^ 2 := sq_pos_of_pos (mul_pos (by norm_num) hweightPos)
    apply (mul_le_mul_iff_left₀ hsquarePos).mp
    calc
      1 * (2 * weight) ^ 2 = (2 * ReducedFractions.paperWeight ρ q) ^ 2 := by
        simp only [weight, one_mul]
      _ ≤ volume.real (ReducedFractions.paperEvent ρ q) *
          ((2 * ReducedFractions.paperWeight ρ q) ^ 2 * denominatorLowerConstant) := hscaled
      _ = (eventMeasure * denominatorLowerConstant) * (2 * weight) ^ 2 := by
        simp only [weight, eventMeasure]
        ring
  rw [div_le_iff₀ denominatorLowerConstant_pos]
  simpa only [one_mul, mul_comm] using hcancel

lemma volume_paperEvent_real_le {ρ : ℕ → ℝ} (hρ : ∀ q, 0 ≤ ρ q) (q : ℕ) :
    volume.real (ReducedFractions.paperEvent ρ q) ≤
      2 * ReducedFractions.paperWeight ρ q := by
  have hbound := Helpers.volume_approximationEvent_le ρ q
  rw [← ReducedFractions.paperEvent_eq_approximationEvent] at hbound
  have hweight : 0 ≤ 2 * ReducedFractions.paperWeight ρ q := by
    unfold ReducedFractions.paperWeight
    exact mul_nonneg (by norm_num)
      (mul_nonneg (Nat.cast_nonneg _) (hρ q))
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  rw [measureReal_def]
  unfold ReducedFractions.paperWeight at hweight ⊢
  simpa only [ENNReal.toReal_ofReal hweight] using hreal

theorem double_intersection_sum_le_uniformConstant {ρ : ℕ → ℝ}
    (hρ : ∀ q, 0 ≤ ρ q) (S : Finset ℕ) (hS : ∀ q ∈ S, 1 ≤ q)
    (hmass : ∑ q ∈ S, ReducedFractions.paperWeight ρ q ≤ 3 / 2) :
    (∑ q ∈ S, ∑ r ∈ S,
      volume.real (ReducedFractions.paperEvent ρ q ∩ ReducedFractions.paperEvent ρ r)) ≤
        BlockSecondMoment.uniformBlockSecondMomentConstant := by
  classical
  have hdiag :
      (∑ q ∈ S, ∑ r ∈ S,
        if q = r then
          volume.real (ReducedFractions.paperEvent ρ q ∩ ReducedFractions.paperEvent ρ q)
        else 0) ≤
        2 * ∑ q ∈ S, ReducedFractions.paperWeight ρ q := by
    rw [BlockSecondMoment.diagonal_indicator_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q hqS
    rw [inter_self]
    exact volume_paperEvent_real_le hρ q
  have hdiagBound :
      (∑ q ∈ S, ∑ r ∈ S,
        if q = r then
          volume.real (ReducedFractions.paperEvent ρ q ∩ ReducedFractions.paperEvent ρ q)
        else 0) ≤ 3 := by
    calc
      _ ≤ 2 * ∑ q ∈ S, ReducedFractions.paperWeight ρ q := hdiag
      _ ≤ 3 := by linarith
  have hweighted := BlockSecondMoment.weighted_exceptionalProduct_sum_le hρ S hS hmass
  have hoffBound := mul_le_mul_of_nonneg_left hweighted
    BlockSecondMoment.offDiagonalOverlapConstant_nonneg
  have hpoint : ∀ q ∈ S, ∀ r ∈ S,
      volume.real (ReducedFractions.paperEvent ρ q ∩ ReducedFractions.paperEvent ρ r) ≤
        (if q = r then
          volume.real (ReducedFractions.paperEvent ρ q ∩ ReducedFractions.paperEvent ρ q)
        else 0) +
        BlockSecondMoment.offDiagonalOverlapConstant *
          (ReducedFractions.paperWeight ρ q * ReducedFractions.paperWeight ρ r *
            Overlap.exceptionalPrimeProduct ρ q r) := by
    intro q hqS r hrS
    by_cases hqr : q = r
    · subst r
      rw [if_pos rfl]
      apply le_add_of_nonneg_right
      exact mul_nonneg BlockSecondMoment.offDiagonalOverlapConstant_nonneg
        (mul_nonneg
          (mul_nonneg (BlockSecondMoment.paperWeight_nonneg hρ q)
            (BlockSecondMoment.paperWeight_nonneg hρ q))
          ((Overlap.one_le_exceptionalPrimeProduct ρ q q).trans' zero_le_one))
    · rw [if_neg hqr, zero_add]
      simpa only [mul_assoc] using
        (BlockSecondMoment.volume_paperEvent_inter_le_offDiagonal hρ
          (Nat.zero_lt_one.trans_le (hS q hqS))
          (Nat.zero_lt_one.trans_le (hS r hrS)) hqr)
  calc
    (∑ q ∈ S, ∑ r ∈ S,
        volume.real (ReducedFractions.paperEvent ρ q ∩ ReducedFractions.paperEvent ρ r)) ≤
        ∑ q ∈ S, ∑ r ∈ S,
          ((if q = r then
            volume.real (ReducedFractions.paperEvent ρ q ∩ ReducedFractions.paperEvent ρ q)
          else 0) +
          BlockSecondMoment.offDiagonalOverlapConstant *
            (ReducedFractions.paperWeight ρ q * ReducedFractions.paperWeight ρ r *
              Overlap.exceptionalPrimeProduct ρ q r)) := by
      apply Finset.sum_le_sum
      intro q hqS
      apply Finset.sum_le_sum
      intro r hrS
      exact hpoint q hqS r hrS
    _ = (∑ q ∈ S, ∑ r ∈ S,
          if q = r then
            volume.real (ReducedFractions.paperEvent ρ q ∩ ReducedFractions.paperEvent ρ q)
          else 0) +
        (∑ q ∈ S, ∑ r ∈ S,
          BlockSecondMoment.offDiagonalOverlapConstant *
            (ReducedFractions.paperWeight ρ q * ReducedFractions.paperWeight ρ r *
              Overlap.exceptionalPrimeProduct ρ q r)) := by
      simp only [Finset.sum_add_distrib]
    _ = (∑ q ∈ S, ∑ r ∈ S,
          if q = r then
            volume.real (ReducedFractions.paperEvent ρ q ∩ ReducedFractions.paperEvent ρ q)
          else 0) +
        BlockSecondMoment.offDiagonalOverlapConstant *
          (∑ q ∈ S, ∑ r ∈ S,
            ReducedFractions.paperWeight ρ q * ReducedFractions.paperWeight ρ r *
              Overlap.exceptionalPrimeProduct ρ q r) := by
      rw [BlockSecondMoment.constant_mul_double_sum]
    _ ≤ 3 + BlockSecondMoment.offDiagonalOverlapConstant *
        (BlockSecondMoment.blockOverlapBase * (9 / 4) +
          2 * BlockSecondMoment.blockOverlapBase * GCDGraph.exceptionalEdgeConstant) :=
      add_le_add hdiagBound hoffBound
    _ = BlockSecondMoment.uniformBlockSecondMomentConstant := rfl

lemma volume_largeRadiusEvent_real_ge_linear {ε : ℕ → ℝ}
    (hε : ∀ q, 0 ≤ ε q) {q : ℕ} (hq : 0 < q)
    (hrhalf : ReducedFractions.largeRadius ε q ≤ 1 / 2)
    (hweight : ReducedFractions.paperWeight (ReducedFractions.largeRadius ε) q ≤ 1 / 2) :
    (2 / denominatorLowerConstant) *
        ReducedFractions.paperWeight (ReducedFractions.largeRadius ε) q ≤
      volume.real (ReducedFractions.paperEvent (ReducedFractions.largeRadius ε) q) := by
  let ρ := ReducedFractions.largeRadius ε
  have hρ : ∀ q, 0 ≤ ρ q := ReducedFractions.largeRadius_nonneg hε
  rcases ReducedFractions.largeRadius_eq_zero_or_ψ_ge_half ε q with hzero | hlarge
  · have hweightZero : ReducedFractions.paperWeight ρ q = 0 := by
      unfold ReducedFractions.paperWeight
      rw [show ρ q = 0 by exact hzero]
      simp
    rw [hweightZero, mul_zero]
    exact measureReal_nonneg
  · exact volume_paperEvent_real_ge_linear hρ hq hrhalf hlarge hweight

lemma volume_largeRadiusEvent_real_ge_uniform {ε : ℕ → ℝ}
    (hε : ∀ q, 0 ≤ ε q) {q : ℕ} (hq : 0 < q)
    (hrhalf : ReducedFractions.largeRadius ε q ≤ 1 / 2)
    (hweight : 1 / 2 ≤
      ReducedFractions.paperWeight (ReducedFractions.largeRadius ε) q) :
    1 / denominatorLowerConstant ≤
      volume.real (ReducedFractions.paperEvent (ReducedFractions.largeRadius ε) q) := by
  let ρ := ReducedFractions.largeRadius ε
  have hρ : ∀ q, 0 ≤ ρ q := ReducedFractions.largeRadius_nonneg hε
  rcases ReducedFractions.largeRadius_eq_zero_or_ψ_ge_half ε q with hzero | hlarge
  · have hweightZero : ReducedFractions.paperWeight ρ q = 0 := by
      unfold ReducedFractions.paperWeight
      rw [show ρ q = 0 by exact hzero]
      simp
    rw [hweightZero] at hweight
    norm_num at hweight
  · exact volume_paperEvent_real_ge_uniform hρ hq hrhalf hlarge hweight

def tailWeight (a : ℕ → ℝ) (N₀ q : ℕ) : ℝ :=
  if N₀ ≤ q then a q else 0

lemma tailWeight_eventuallyEq (a : ℕ → ℝ) (N₀ : ℕ) :
    tailWeight a N₀ =ᶠ[atTop] a := by
  filter_upwards [eventually_ge_atTop N₀] with q hq
  rw [tailWeight, if_pos hq]

theorem exists_normalized_block_of_eventually_le {a : ℕ → ℝ}
    (ha_nonneg : ∀ q, 0 ≤ a q) (ha_diverges : ¬Summable a)
    {N₀ : ℕ} (ha_le : ∀ q, N₀ ≤ q → a q ≤ 1 / 2) (N : ℕ) :
    ∃ S : Finset ℕ,
      (∀ q ∈ S, N ≤ q) ∧ (∀ q ∈ S, N₀ ≤ q) ∧
      1 ≤ ∑ q ∈ S, a q ∧ ∑ q ∈ S, a q ≤ 3 / 2 := by
  let b := tailWeight a N₀
  have hb_nonneg : ∀ q, 0 ≤ b q := by
    intro q
    by_cases hq : N₀ ≤ q
    · simp only [b, tailWeight, if_pos hq]
      exact ha_nonneg q
    · simp only [b, tailWeight, if_neg hq]
      norm_num
  have hb_le : ∀ q, b q ≤ 1 / 2 := by
    intro q
    by_cases hq : N₀ ≤ q
    · simp only [b, tailWeight, if_pos hq]
      exact ha_le q hq
    · simp only [b, tailWeight, if_neg hq]
      norm_num
  have hb_diverges : ¬Summable b := by
    intro hb
    apply ha_diverges
    exact (summable_congr_atTop (tailWeight_eventuallyEq a N₀)).mp hb
  obtain ⟨S, hS, hlower, hupper⟩ :=
    ReducedFractions.exists_normalized_block hb_nonneg hb_le hb_diverges (max N N₀)
  have hSN : ∀ q ∈ S, N ≤ q := fun q hq => le_max_left N N₀ |>.trans (hS q hq)
  have hSN₀ : ∀ q ∈ S, N₀ ≤ q := fun q hq => le_max_right N N₀ |>.trans (hS q hq)
  have hsum : (∑ q ∈ S, b q) = ∑ q ∈ S, a q := by
    apply Finset.sum_congr rfl
    intro q hq
    simp only [b, tailWeight, if_pos (hSN₀ q hq)]
  rw [hsum] at hlower hupper
  exact ⟨S, hSN, hSN₀, hlower, hupper⟩

def linearEventLowerConstant : ℝ :=
  2 / denominatorLowerConstant

lemma linearEventLowerConstant_pos : 0 < linearEventLowerConstant := by
  unfold linearEventLowerConstant
  positivity [denominatorLowerConstant_pos]

def normalizedBlockUnionLower : ℝ :=
  linearEventLowerConstant ^ 2 /
    BlockSecondMoment.uniformBlockSecondMomentConstant

lemma normalizedBlockUnionLower_pos : 0 < normalizedBlockUnionLower := by
  unfold normalizedBlockUnionLower
  exact div_pos (sq_pos_of_pos linearEventLowerConstant_pos)
    BlockSecondMoment.uniformBlockSecondMomentConstant_pos

theorem volume_addWellApproximable_largeRadius_pos {ε : ℕ → ℝ}
    (hε : ∀ q, 0 ≤ ε q) (hε_zero : Tendsto ε atTop (𝓝 0))
    (hdiverges : ¬Summable fun q : ℕ =>
      q.totient * ReducedFractions.largeRadius ε q) :
    0 < volume (addWellApproximable UnitAddCircle
      (ReducedFractions.largeRadius ε)) := by
  let ρ := ReducedFractions.largeRadius ε
  let weight : ℕ → ℝ := fun q => ReducedFractions.paperWeight ρ q
  have hρ : ∀ q, 0 ≤ ρ q := ReducedFractions.largeRadius_nonneg hε
  have hρ_zero : Tendsto ρ atTop (𝓝 0) := by
    exact squeeze_zero hρ (PositiveMeasure.largeRadius_le hε) hε_zero
  obtain ⟨Nhalf, hhalf⟩ := Metric.tendsto_atTop.mp hρ_zero (1 / 2) (by norm_num)
  have hρ_half : ∀ q, Nhalf ≤ q → ρ q ≤ 1 / 2 := by
    intro q hq
    have hdist := hhalf q hq
    have habs : |ρ q| < 1 / 2 := by
      simpa only [Real.dist_eq, sub_zero] using hdist
    exact (le_abs_self (ρ q)).trans habs.le
  have hweight_nonneg : ∀ q, 0 ≤ weight q := by
    intro q
    exact BlockSecondMoment.paperWeight_nonneg hρ q
  have hdivergesWeight : ¬Summable weight := by
    simpa only [weight, ρ, ReducedFractions.paperWeight_eq_totient_mul] using hdiverges
  have hmeasurable : ∀ q, MeasurableSet (ReducedFractions.paperEvent ρ q) := by
    intro q
    rw [ReducedFractions.paperEvent_eq_approximationEvent]
    exact SecondMoment.measurableSet_approximationEvent ρ q
  have hlimsup : 0 < volume (limsup (ReducedFractions.paperEvent ρ) atTop) := by
    by_cases hfrequent : ∀ N : ℕ, ∃ q, N ≤ q ∧ 1 / 2 ≤ weight q
    · let c : ℝ≥0∞ := ENNReal.ofReal (1 / denominatorLowerConstant)
      have hc : 0 < c := by
        rw [ENNReal.ofReal_pos]
        positivity [denominatorLowerConstant_pos]
      apply SecondMoment.measure_limsup_pos_of_forall_exists_finset
        volume (ReducedFractions.paperEvent ρ) hmeasurable hc
      intro N
      obtain ⟨q, hqN, hqWeight⟩ := hfrequent (max N (max Nhalf 1))
      have hqN' : N ≤ q := le_max_left N (max Nhalf 1) |>.trans hqN
      have hqHalf : Nhalf ≤ q :=
        le_max_left Nhalf 1 |>.trans (le_max_right N (max Nhalf 1) |>.trans hqN)
      have hqOne : 1 ≤ q :=
        le_max_right Nhalf 1 |>.trans (le_max_right N (max Nhalf 1) |>.trans hqN)
      have hreal := volume_largeRadiusEvent_real_ge_uniform hε
        (Nat.zero_lt_one.trans_le hqOne) (hρ_half q hqHalf) hqWeight
      refine ⟨{q}, ?_, ?_⟩
      · intro n hn
        rw [Finset.mem_singleton.mp hn]
        exact hqN'
      · have hmeasure : c ≤ volume (ReducedFractions.paperEvent ρ q) := by
          apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top volume _)).2
          simpa only [c, measureReal_def] using hreal
        exact hmeasure.trans (measure_mono
          (Set.subset_iUnion_of_subset q
            (Set.subset_iUnion_of_subset (by simp) Subset.rfl)))
    · push Not at hfrequent
      obtain ⟨Nweight, hweightSmall⟩ := hfrequent
      let c : ℝ≥0∞ := ENNReal.ofReal normalizedBlockUnionLower
      have hc : 0 < c := by
        rw [ENNReal.ofReal_pos]
        exact normalizedBlockUnionLower_pos
      apply SecondMoment.measure_limsup_pos_of_forall_exists_finset
        volume (ReducedFractions.paperEvent ρ) hmeasurable hc
      intro N
      obtain ⟨S, hSN, hSweight, hlower, hupper⟩ :=
        exists_normalized_block_of_eventually_le hweight_nonneg hdivergesWeight
          (fun q hq => (hweightSmall q hq).le) (max N (max Nhalf 1))
      have hSN' : ∀ q ∈ S, N ≤ q := fun q hq =>
        le_max_left N (max Nhalf 1) |>.trans (hSN q hq)
      have hShalf : ∀ q ∈ S, Nhalf ≤ q := fun q hq =>
        le_max_left Nhalf 1 |>.trans
          (le_max_right N (max Nhalf 1) |>.trans (hSN q hq))
      have hSOne : ∀ q ∈ S, 1 ≤ q := fun q hq =>
        le_max_right Nhalf 1 |>.trans
          (le_max_right N (max Nhalf 1) |>.trans (hSN q hq))
      have hfirstPoint : ∀ q ∈ S,
          linearEventLowerConstant * weight q ≤
            volume.real (ReducedFractions.paperEvent ρ q) := by
        intro q hq
        simpa only [linearEventLowerConstant, weight, ρ] using
          volume_largeRadiusEvent_real_ge_linear hε
            (Nat.zero_lt_one.trans_le (hSOne q hq))
            (hρ_half q (hShalf q hq)) (hweightSmall q (hSweight q hq)).le
      have hfirst : linearEventLowerConstant ≤
          ∑ q ∈ S, volume.real (ReducedFractions.paperEvent ρ q) := by
        calc
          linearEventLowerConstant = linearEventLowerConstant * 1 := by ring
          _ ≤ linearEventLowerConstant * ∑ q ∈ S, weight q :=
            mul_le_mul_of_nonneg_left hlower linearEventLowerConstant_pos.le
          _ = ∑ q ∈ S, linearEventLowerConstant * weight q := by
            rw [Finset.mul_sum]
          _ ≤ ∑ q ∈ S, volume.real (ReducedFractions.paperEvent ρ q) := by
            apply Finset.sum_le_sum
            intro q hq
            exact hfirstPoint q hq
      have hdouble := double_intersection_sum_le_uniformConstant hρ S hSOne
        (by simpa only [weight] using hupper)
      have hsecond := SecondMoment.finite_family_second_moment volume
        (ReducedFractions.paperEvent ρ) S hmeasurable
      let first : ℝ := ∑ q ∈ S, volume.real (ReducedFractions.paperEvent ρ q)
      let unionMeasure : ℝ := volume.real (⋃ q ∈ S, ReducedFractions.paperEvent ρ q)
      let double : ℝ := ∑ q ∈ S, ∑ r ∈ S,
        volume.real (ReducedFractions.paperEvent ρ q ∩ ReducedFractions.paperEvent ρ r)
      have hfirst' : linearEventLowerConstant ≤ first := by simpa only [first] using hfirst
      have hdouble' : double ≤ BlockSecondMoment.uniformBlockSecondMomentConstant := by
        simpa only [double] using hdouble
      have hsecond' : first ^ 2 ≤ unionMeasure * double := by
        simpa only [first, unionMeasure, double] using hsecond
      have hfirstNonneg : 0 ≤ first := by
        exact Finset.sum_nonneg fun _ _ => measureReal_nonneg
      have hunionNonneg : 0 ≤ unionMeasure := measureReal_nonneg
      have hfirstSq : linearEventLowerConstant ^ 2 ≤ first ^ 2 := by
        nlinarith [linearEventLowerConstant_pos]
      have htoConstant : unionMeasure * double ≤
          unionMeasure * BlockSecondMoment.uniformBlockSecondMomentConstant :=
        mul_le_mul_of_nonneg_left hdouble' hunionNonneg
      have hreal : normalizedBlockUnionLower ≤ unionMeasure := by
        rw [normalizedBlockUnionLower,
          div_le_iff₀ BlockSecondMoment.uniformBlockSecondMomentConstant_pos]
        exact hfirstSq.trans (hsecond'.trans htoConstant)
      refine ⟨S, hSN', ?_⟩
      apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top volume _)).2
      simpa only [c, unionMeasure, measureReal_def] using hreal
  rw [Helpers.addWellApproximable_eq_limsup_approximationEvent]
  have hevents : ReducedFractions.paperEvent ρ = Helpers.approximationEvent ρ := by
    funext q
    exact ReducedFractions.paperEvent_eq_approximationEvent ρ q
  rw [← hevents]
  exact hlimsup

end

end Submission.LargeRadius
