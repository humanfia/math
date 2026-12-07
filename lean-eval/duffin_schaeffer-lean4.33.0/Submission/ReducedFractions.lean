import Submission.SecondMoment

open Set Metric MeasureTheory Filter

open scoped ENNReal MeasureTheory

namespace Submission.ReducedFractions

noncomputable section

def ψ (ε : ℕ → ℝ) (q : ℕ) : ℝ := q * ε q

def paperEvent (ε : ℕ → ℝ) (q : ℕ) : Set UnitAddCircle :=
  if 0 < q then
    {x | ∃ a < q, Nat.gcd a q = 1 ∧ ‖x - ↑((a : ℝ) / q)‖ < ψ ε q / q}
  else ∅

def paperWeight (ε : ℕ → ℝ) (q : ℕ) : ℝ := q.totient * ε q

lemma ψ_div (ε : ℕ → ℝ) {q : ℕ} (hq : 0 < q) : ψ ε q / q = ε q := by
  simp only [ψ]
  field_simp

lemma paperEvent_eq_approximationEvent (ε : ℕ → ℝ) (q : ℕ) :
    paperEvent ε q = Helpers.approximationEvent ε q := by
  by_cases hq : 0 < q
  · simp only [paperEvent, Helpers.approximationEvent, if_pos hq]
    ext x
    rw [UnitAddCircle.mem_approxAddOrderOf_iff hq]
    simp only [mem_setOf_eq, ψ_div ε hq]
    constructor <;> rintro ⟨a, ha, hcoprime, hdist⟩ <;>
      exact ⟨a, ha, hcoprime, hdist⟩
  · simp [paperEvent, Helpers.approximationEvent, hq]

lemma paperWeight_eq_totient_mul (ε : ℕ → ℝ) (q : ℕ) :
    paperWeight ε q = q.totient * ε q := rfl

lemma dist_exactOrder_ge_inv {q : ℕ} (hq : 0 < q) {y z : UnitAddCircle}
    (hy : addOrderOf y = q) (hz : addOrderOf z = q) (hyz : y ≠ z) :
    (q : ℝ)⁻¹ ≤ dist y z := by
  have hy0 : q • y = 0 := by
    rw [← hy]
    exact addOrderOf_nsmul_eq_zero y
  have hz0 : q • z = 0 := by
    rw [← hz]
    exact addOrderOf_nsmul_eq_zero z
  have hsub0 : q • (y - z) = 0 := by simp [nsmul_sub, hy0, hz0]
  have hsub_fin : IsOfFinAddOrder (y - z) :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨q, hq, hsub0⟩
  have hsub_ne : y - z ≠ 0 := sub_ne_zero.mpr hyz
  have horder_le : addOrderOf (y - z) ≤ q :=
    Nat.le_of_dvd hq (addOrderOf_dvd_of_nsmul_eq_zero hsub0)
  have hbase :=
    AddCircle.le_add_order_smul_norm_of_isOfFinAddOrder hsub_fin hsub_ne
  rw [nsmul_eq_mul] at hbase
  have horder_le_real : (addOrderOf (y - z) : ℝ) ≤ q := by exact_mod_cast horder_le
  have hqnorm : (1 : ℝ) ≤ q * ‖y - z‖ := by
    nlinarith [norm_nonneg (y - z)]
  rw [dist_eq_norm, inv_eq_one_div, div_le_iff₀ (by positivity : (0 : ℝ) < q)]
  simpa only [mul_comm] using hqnorm

lemma volume_approxAddOrderOf_eq (ε : ℕ → ℝ) {q : ℕ} (hq : 0 < q)
    (hsmall : ψ ε q ≤ 1 / 2) :
    volume (approxAddOrderOf UnitAddCircle q (ε q)) =
      ENNReal.ofReal (2 * (q.totient * ε q)) := by
  rw [approxAddOrderOf, thickening_eq_biUnion_ball, biUnion_eq_iUnion]
  letI : Fintype {y : UnitAddCircle // addOrderOf y = q} :=
    (AddCircle.finite_setOf_addOrderOf_eq (1 : ℝ) hq).fintype
  have hq_real : (0 : ℝ) < q := by positivity
  have hradius : ε q + ε q ≤ (q : ℝ)⁻¹ := by
    rw [← two_mul, inv_eq_one_div, le_div_iff₀ hq_real]
    simp only [ψ] at hsmall
    nlinarith
  have hdisjoint : Pairwise (Function.onFun Disjoint
      fun y : {y : UnitAddCircle // addOrderOf y = q} => ball (y : UnitAddCircle) (ε q)) := by
    intro y z hyz
    apply ball_disjoint_ball
    exact hradius.trans (dist_exactOrder_ge_inv hq y.property z.property (Subtype.coe_injective.ne hyz))
  change volume (⋃ y : {y : UnitAddCircle // addOrderOf y = q},
    ball (y : UnitAddCircle) (ε q)) = _
  have hmeasure : volume (⋃ y : {y : UnitAddCircle // addOrderOf y = q},
      ball (y : UnitAddCircle) (ε q)) =
      ∑' y : {y : UnitAddCircle // addOrderOf y = q},
        volume (ball (y : UnitAddCircle) (ε q)) :=
    measure_iUnion hdisjoint fun _ => measurableSet_ball
  rw [hmeasure, tsum_fintype]
  have htwo : 2 * ε q ≤ 1 := by
    have hinv_le_one : (q : ℝ)⁻¹ ≤ 1 := by
      exact (inv_le_one₀ hq_real).2 (by exact_mod_cast hq)
    linarith
  calc
    ∑ y : {y : UnitAddCircle // addOrderOf y = q},
        volume (ball (y : UnitAddCircle) (ε q)) =
        ∑ _y : {y : UnitAddCircle // addOrderOf y = q},
          ENNReal.ofReal (2 * ε q) := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [← measure_congr AddCircle.closedBall_ae_eq_ball,
        AddCircle.volume_closedBall, min_eq_right htwo]
    _ = q.totient * ENNReal.ofReal (2 * ε q) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      congr 1
      norm_cast
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
        AddCircle.card_addOrderOf_eq_totient]
    _ = ENNReal.ofReal (2 * (q.totient * ε q)) := by
      rw [show 2 * ((q.totient : ℝ) * ε q) = (q.totient : ℝ) * (2 * ε q) by ring,
        ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ q.totient),
        ENNReal.ofReal_natCast]

lemma volume_paperEvent_eq (ε : ℕ → ℝ) {q : ℕ} (hq : 0 < q)
    (hsmall : ψ ε q ≤ 1 / 2) :
    volume (paperEvent ε q) = ENNReal.ofReal (2 * (paperWeight ε q)) := by
  rw [paperEvent_eq_approximationEvent, Helpers.approximationEvent, if_pos hq,
    volume_approxAddOrderOf_eq ε hq hsmall, paperWeight_eq_totient_mul]

lemma volume_paperEvent_real_eq (ε : ℕ → ℝ) (hε : ∀ q, 0 ≤ ε q)
    {q : ℕ} (hq : 0 < q) (hsmall : ψ ε q ≤ 1 / 2) :
    volume.real (paperEvent ε q) = 2 * paperWeight ε q := by
  have hweight : 0 ≤ 2 * paperWeight ε q := by
    rw [paperWeight_eq_totient_mul]
    exact mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (hε q))
  rw [measureReal_def, volume_paperEvent_eq ε hq hsmall,
    ENNReal.toReal_ofReal hweight]

def smallRadius (ε : ℕ → ℝ) (q : ℕ) : ℝ :=
  if ψ ε q ≤ 1 / 2 then ε q else 0

def largeRadius (ε : ℕ → ℝ) (q : ℕ) : ℝ :=
  if 1 / 2 < ψ ε q then ε q else 0

lemma smallRadius_add_largeRadius (ε : ℕ → ℝ) (q : ℕ) :
    smallRadius ε q + largeRadius ε q = ε q := by
  by_cases hsmall : ψ ε q ≤ 1 / 2
  · rw [smallRadius, if_pos hsmall, largeRadius, if_neg (not_lt.mpr hsmall)]
    simp
  · have hlarge : 1 / 2 < ψ ε q := lt_of_not_ge hsmall
    rw [smallRadius, if_neg hsmall, largeRadius, if_pos hlarge]
    simp

lemma smallRadius_nonneg {ε : ℕ → ℝ} (hε : ∀ q, 0 ≤ ε q) (q : ℕ) :
    0 ≤ smallRadius ε q := by
  by_cases hsmall : ψ ε q ≤ 1 / 2
  · rw [smallRadius, if_pos hsmall]
    exact hε q
  · rw [smallRadius, if_neg hsmall]

lemma largeRadius_nonneg {ε : ℕ → ℝ} (hε : ∀ q, 0 ≤ ε q) (q : ℕ) :
    0 ≤ largeRadius ε q := by
  by_cases hlarge : 1 / 2 < ψ ε q
  · rw [largeRadius, if_pos hlarge]
    exact hε q
  · rw [largeRadius, if_neg hlarge]

lemma ψ_smallRadius_le_half (ε : ℕ → ℝ) (q : ℕ) :
    ψ (smallRadius ε) q ≤ 1 / 2 := by
  by_cases hsmall : ψ ε q ≤ 1 / 2
  · rw [ψ, smallRadius, if_pos hsmall]
    simpa only [ψ] using hsmall
  · rw [ψ, smallRadius, if_neg hsmall]
    simp

lemma largeRadius_eq_zero_or_ψ_ge_half (ε : ℕ → ℝ) (q : ℕ) :
    largeRadius ε q = 0 ∨ 1 / 2 ≤ ψ (largeRadius ε) q := by
  by_cases hlarge : 1 / 2 < ψ ε q
  · right
    rw [ψ, largeRadius, if_pos hlarge]
    simpa only [ψ] using hlarge.le
  · left
    rw [largeRadius, if_neg hlarge]

lemma notSummable_small_or_large {ε : ℕ → ℝ}
    (hnonsummable : ¬Summable fun q : ℕ => q.totient * ε q) :
    (¬Summable fun q : ℕ => q.totient * smallRadius ε q) ∨
      ¬Summable fun q : ℕ => q.totient * largeRadius ε q := by
  by_contra h
  rw [not_or] at h
  apply hnonsummable
  convert (of_not_not h.1).add (of_not_not h.2) using 1
  funext q
  rw [← mul_add, smallRadius_add_largeRadius]

lemma smallWeight_le_half {ε : ℕ → ℝ} (hε : ∀ q, 0 ≤ ε q) (q : ℕ) :
    q.totient * smallRadius ε q ≤ 1 / 2 := by
  by_cases hq : q = 0
  · subst q
    simp
  have hqpos : 0 < q := Nat.pos_of_ne_zero hq
  have htotient : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have hsmall_nonneg := smallRadius_nonneg hε q
  have hmul : (q.totient : ℝ) * smallRadius ε q ≤ q * smallRadius ε q :=
    mul_le_mul_of_nonneg_right htotient hsmall_nonneg
  exact hmul.trans (ψ_smallRadius_le_half ε q)

private lemma exists_interval_mass_one {a : ℕ → ℝ}
    (hdiv : Tendsto (fun n => ∑ i ∈ Finset.range n, a i) atTop atTop) (N : ℕ) :
    ∃ M, N < M ∧ 1 ≤ ∑ i ∈ Finset.Ico N M, a i := by
  obtain ⟨M, hNM, hM⟩ := exists_lt_of_tendsto_atTop hdiv N
    ((∑ i ∈ Finset.range N, a i) + 1)
  refine ⟨M, ?_, ?_⟩
  · exact hNM.lt_of_ne fun h => by
      subst M
      linarith
  · rw [Finset.sum_Ico_eq_sub _ hNM]
    linarith

theorem exists_normalized_block {a : ℕ → ℝ}
    (ha_nonneg : ∀ q, 0 ≤ a q) (ha_le : ∀ q, a q ≤ 1 / 2)
    (ha_diverges : ¬Summable a) (N : ℕ) :
    ∃ S : Finset ℕ,
      (∀ q ∈ S, N ≤ q) ∧ 1 ≤ ∑ q ∈ S, a q ∧ ∑ q ∈ S, a q ≤ 3 / 2 := by
  have hdiv : Tendsto (fun n => ∑ i ∈ Finset.range n, a i) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg ha_nonneg).mp ha_diverges
  let hex := exists_interval_mass_one hdiv N
  let M := Nat.find hex
  have hM : N < M ∧ 1 ≤ ∑ q ∈ Finset.Ico N M, a q := Nat.find_spec hex
  have hMpos : 0 < M := by omega
  obtain ⟨K, hMK⟩ := Nat.exists_eq_succ_of_ne_zero hMpos.ne'
  have hfind : Nat.find hex = K + 1 := by simpa only [M] using hMK
  have hM' : N < K + 1 ∧ 1 ≤ ∑ q ∈ Finset.Ico N (K + 1), a q := by
    simpa only [hMK] using hM
  have hNK : N ≤ K := Nat.le_of_lt_succ hM'.1
  have hprevious : ∑ q ∈ Finset.Ico N K, a q < 1 := by
    by_cases hNK' : N < K
    · by_contra hnot
      have hfound : N < K ∧ 1 ≤ ∑ q ∈ Finset.Ico N K, a q :=
        ⟨hNK', le_of_not_gt hnot⟩
      exact (Nat.find_min hex (by rw [hfind]; exact Nat.lt_succ_self K)) hfound
    · have hKN : K = N := Nat.le_antisymm (Nat.le_of_not_gt hNK') hNK
      subst K
      simp
  refine ⟨Finset.Ico N (K + 1), ?_, hM'.2, ?_⟩
  · intro q hq
    exact (Finset.mem_Ico.mp hq).1
  · rw [Finset.sum_Ico_succ_top hNK]
    linarith [ha_le K]

theorem exists_smallRadius_normalized_block {ε : ℕ → ℝ}
    (hε : ∀ q, 0 ≤ ε q)
    (hdiverges : ¬Summable fun q : ℕ => q.totient * smallRadius ε q) (N : ℕ) :
    ∃ S : Finset ℕ,
      (∀ q ∈ S, N ≤ q) ∧
      1 ≤ ∑ q ∈ S, q.totient * smallRadius ε q ∧
      ∑ q ∈ S, q.totient * smallRadius ε q ≤ 3 / 2 := by
  exact exists_normalized_block
    (fun q => mul_nonneg (Nat.cast_nonneg _) (smallRadius_nonneg hε q))
    (smallWeight_le_half hε) hdiverges N

theorem exists_smallRadius_firstMoment_block {ε : ℕ → ℝ}
    (hε : ∀ q, 0 ≤ ε q)
    (hdiverges : ¬Summable fun q : ℕ => q.totient * smallRadius ε q)
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ S : Finset ℕ,
      (∀ q ∈ S, N ≤ q) ∧
      2 ≤ ∑ q ∈ S, volume.real (paperEvent (smallRadius ε) q) ∧
      ∑ q ∈ S, volume.real (paperEvent (smallRadius ε) q) ≤ 3 := by
  obtain ⟨S, hSN, hlower, hupper⟩ :=
    exists_smallRadius_normalized_block hε hdiverges N
  have hsum :
      ∑ q ∈ S, volume.real (paperEvent (smallRadius ε) q) =
        2 * ∑ q ∈ S, q.totient * smallRadius ε q := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    rw [volume_paperEvent_real_eq (smallRadius ε) (smallRadius_nonneg hε)
      (hN.trans (hSN q hq)) (ψ_smallRadius_le_half ε q),
      paperWeight_eq_totient_mul]
  refine ⟨S, hSN, ?_, ?_⟩
  · rw [hsum]
    linarith
  · rw [hsum]
    linarith

end

end Submission.ReducedFractions
