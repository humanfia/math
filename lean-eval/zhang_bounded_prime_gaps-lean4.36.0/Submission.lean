import Mathlib
import Lake.Toml
import Lake.Util.Message
import Lean
import Submission.PrimeGapsCert.Gap246.Witness
import Submission.PrimeGapsTheory.Gap246.Endgame.Main
import Submission.BoundedGaps.BombieriVinogradov.Proof.MainTheorem
import Submission.PrimeGapsTheory.NumberTheory.BombieriVinogradov

/-! # The certified 246-gap consequence of Bombieri–Vinogradov -/

theorem bombieriVinogradov_implies_frequently_prime_gap_le_246 (hBV : BombieriVinogradov) :
    ∃ᶠ m in Filter.atTop, Nat.nth Nat.Prime (m + 1) - Nat.nth Nat.Prime m ≤ 246 :=
  Gaps246.thm_main hBV PrimeGaps.existsEpsCert50

theorem bombieriVinogradov_implies_prime_gap_le_246 :
    BombieriVinogradov → ∀ n₀ : ℕ, ∃ p q : ℕ, n₀ ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ q ≤ p + 246 :=
  (bombieriVinogradov_and_existsEpsCert50_imply_prime_gap_le_246 · PrimeGaps.existsEpsCert50)

theorem bombieriVinogradov_implies_nth_prime_gap_le_246 :
    BombieriVinogradov → ∀ n₀ : ℕ, ∃ n ≥ n₀, (n + 1).nth Nat.Prime ≤ n.nth Nat.Prime + 246 :=
  (bombieriVinogradov_and_existsEpsCert50_imply_nth_prime_gap_le_246 · PrimeGaps.existsEpsCert50)

/-
Copyright (c) 2026.
Released under Apache 2.0 license.
-/


/-!
# Connecting the two Bombieri–Vinogradov formulations

`BoundedGaps.Maynard.unconditional_bombieriVinogradov` uses natural endpoints and
finite maxima. The prime-gaps library uses real endpoints and suprema over
units of `ZMod q`. The lemmas below identify their counting functions.
-/

open BoundedGaps.Maynard

private theorem primeCountingZMod_eq_primeCountUpTo
    (x : ℝ) (q : ℕ) (hq : 0 < q) (a : ZMod q) :
    Real.primeCountingZMod x q a = primeCountUpTo ⌊x⌋₊ q a.val := by
  letI : NeZero q := ⟨Nat.ne_of_gt hq⟩
  rw [Real.primeCountingZMod_eq_card_finset_range, primeCountUpTo]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · intro ⟨hp, hprime, hcast⟩
    refine ⟨hp, hprime, ?_⟩
    exact (ZMod.natCast_eq_natCast_iff' p a.val q).mp
      (hcast.trans (ZMod.natCast_zmod_val a).symm)
  · intro ⟨hp, hprime, hmod⟩
    refine ⟨hp, hprime, ?_⟩
    exact ((ZMod.natCast_eq_natCast_iff' p a.val q).mpr hmod).trans
      (ZMod.natCast_zmod_val a)

private theorem pi_eq_primeCountTotal (x : ℝ) :
    pi x = (primeCountTotal ⌊x⌋₊ : ℝ) := by
  rfl

private theorem unit_discrepancy_eq (x : ℝ) (q : ℕ) (hq : 0 < q)
    (a : (ZMod q)ˣ) :
    |(Real.primeCountingZMod x q (a : ZMod q) : ℝ) -
        pi x / (Nat.totient q : ℝ)| =
      progressionDiscrepancy ⌊x⌋₊ q (a : ZMod q).val := by
  rw [progressionDiscrepancy, primeCountingZMod_eq_primeCountUpTo x q hq,
    pi_eq_primeCountTotal]

private theorem unit_discrepancy_le_max (x : ℝ) (q : ℕ) (hq : 0 < q)
    (a : (ZMod q)ˣ) :
    |(Real.primeCountingZMod x q (a : ZMod q) : ℝ) -
        pi x / (Nat.totient q : ℝ)| ≤
      maxProgressionDiscrepancy ⌊x⌋₊ q := by
  rw [unit_discrepancy_eq x q hq a, maxProgressionDiscrepancy, dif_pos hq]
  letI : NeZero q := ⟨Nat.ne_of_gt hq⟩
  exact Finset.le_sup' (f := progressionDiscrepancy ⌊x⌋₊ q)
    (show (a : ZMod q).val ∈ coprimeResidues q by
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _),
        ZMod.val_coe_unit_coprime a⟩)

private theorem unit_sup_le_max (x : ℝ) (q : ℕ) (hq : 0 < q) :
    (⨆ a : (ZMod q)ˣ,
      |(Real.primeCountingZMod x q (a : ZMod q) : ℝ) -
        pi x / (Nat.totient q : ℝ)|) ≤
      maxProgressionDiscrepancy ⌊x⌋₊ q := by
  exact ciSup_le fun a => unit_discrepancy_le_max x q hq a

private theorem progressionDiscrepancy_le_succ (m q a : ℕ) (hq : 0 < q) :
    progressionDiscrepancy m q a ≤ (m + 1 : ℕ) := by
  have hcount : primeCountUpTo m q a ≤ m + 1 := by
    unfold primeCountUpTo
    exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  have htotal : primeCountTotal m ≤ m + 1 := by
    simpa [primeCountTotal, Nat.primeCounting, Nat.primeCounting'] using
      (Nat.count_le (p := Nat.Prime) (n := m + 1))
  have hcount' : (primeCountUpTo m q a : ℝ) ≤ m + 1 := by exact_mod_cast hcount
  have htotient : (1 : ℝ) ≤ Nat.totient q := by
    exact_mod_cast (Nat.totient_pos.mpr hq)
  have hdiv : (primeCountTotal m : ℝ) / (Nat.totient q : ℝ) ≤ m + 1 :=
    (div_le_self (by positivity) htotient).trans (by exact_mod_cast htotal)
  have hdiv_nonneg : (0 : ℝ) ≤ (primeCountTotal m : ℝ) / Nat.totient q :=
    div_nonneg (by positivity) (by positivity)
  rw [progressionDiscrepancy]
  simp only [Nat.cast_add, Nat.cast_one]
  apply abs_le.mpr
  constructor <;> linarith [show (0 : ℝ) ≤ (primeCountUpTo m q a : ℝ) by positivity]

private theorem maxProgressionDiscrepancy_le_succ (m q : ℕ) (hq : 0 < q) :
    maxProgressionDiscrepancy m q ≤ (m + 1 : ℕ) := by
  rw [maxProgressionDiscrepancy, dif_pos hq]
  exact Finset.sup'_le _ _ (fun a _ => progressionDiscrepancy_le_succ m q a hq)

private theorem maxProgressionDiscrepancy_nonneg (m q : ℕ) (hq : 0 < q) :
    0 ≤ maxProgressionDiscrepancy m q := by
  rw [maxProgressionDiscrepancy, dif_pos hq]
  obtain ⟨a, ha⟩ := coprimeResidues_nonempty hq
  exact (abs_nonneg _).trans (Finset.le_sup' (progressionDiscrepancy m q) ha)

private theorem real_bv_sum_le_nat_sum (x θ ϑ : ℝ)
    (hcut : ⌊x ^ θ⌋₊ ≤ modulusCutoff ϑ ⌊x⌋₊) :
    (∑ q ∈ Finset.Icc (1 : ℕ) ⌊x ^ θ⌋₊,
      ⨆ a : (ZMod q)ˣ,
        |(Real.primeCountingZMod x q (a : ZMod q) : ℝ) -
          pi x / (Nat.totient q : ℝ)|) ≤
      ∑ q ∈ Finset.Icc 1 (modulusCutoff ϑ ⌊x⌋₊),
        maxProgressionDiscrepancy ⌊x⌋₊ q := by
  calc
    _ ≤ ∑ q ∈ Finset.Icc (1 : ℕ) ⌊x ^ θ⌋₊,
          maxProgressionDiscrepancy ⌊x⌋₊ q := by
            apply Finset.sum_le_sum
            intro q hq
            exact unit_sup_le_max x q (Finset.mem_Icc.mp hq).1
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right hcut)
      (fun q hq _ => maxProgressionDiscrepancy_nonneg ⌊x⌋₊ q (by
        have : 1 ≤ q := (Finset.mem_Icc.mp hq).1
        omega))

private theorem real_bv_sum_le_square (x θ : ℝ) (hx : 3 ≤ x) (hθ : θ ≤ 1) :
    (∑ q ∈ Finset.Icc (1 : ℕ) ⌊x ^ θ⌋₊,
      ⨆ a : (ZMod q)ˣ,
        |(Real.primeCountingZMod x q (a : ZMod q) : ℝ) -
          pi x / (Nat.totient q : ℝ)|) ≤
      ((⌊x⌋₊ + 1 : ℕ) : ℝ) ^ 2 := by
  have hcut : ⌊x ^ θ⌋₊ ≤ ⌊x⌋₊ :=
    Nat.floor_le_floor (Real.rpow_le_self_of_one_le (by linarith) hθ)
  have hcard : (Finset.Icc (1 : ℕ) ⌊x ^ θ⌋₊).card ≤ ⌊x⌋₊ + 1 := by
    have hs : Finset.Icc (1 : ℕ) ⌊x ^ θ⌋₊ ⊆ Finset.range (⌊x⌋₊ + 1) := by
      intro q hq
      simp only [Finset.mem_Icc, Finset.mem_range] at hq ⊢
      omega
    exact (Finset.card_le_card hs).trans_eq (Finset.card_range _)
  calc
    _ ≤ ∑ q ∈ Finset.Icc (1 : ℕ) ⌊x ^ θ⌋₊,
          ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by
            apply Finset.sum_le_sum
            intro q hq
            exact (unit_sup_le_max x q (Finset.mem_Icc.mp hq).1).trans
              (maxProgressionDiscrepancy_le_succ ⌊x⌋₊ q (Finset.mem_Icc.mp hq).1)
    _ = ((Finset.Icc (1 : ℕ) ⌊x ^ θ⌋₊).card : ℝ) * (⌊x⌋₊ + 1 : ℕ) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((⌊x⌋₊ + 1 : ℕ) : ℝ) ^ 2 := by
      have hcard' : ((Finset.Icc (1 : ℕ) ⌊x ^ θ⌋₊).card : ℝ) ≤ (⌊x⌋₊ + 1 : ℕ) :=
        by exact_mod_cast hcard
      nlinarith

private theorem real_cutoff_le_nat_cutoff
    {θ ϑ : ℝ} (hθ : 0 < θ) (hθϑ : θ < ϑ) :
    ∃ M : ℕ, ∀ x : ℝ, (M : ℝ) ≤ x →
      ⌊x ^ θ⌋₊ ≤ modulusCutoff ϑ ⌊x⌋₊ := by
  have hdelta : 0 < ϑ - θ := sub_pos.mpr hθϑ
  have ht : Filter.Tendsto (fun m : ℕ => (m : ℝ) ^ (ϑ - θ))
      Filter.atTop Filter.atTop :=
    (_root_.tendsto_rpow_atTop hdelta).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (ht.eventually_ge_atTop ((2 : ℝ) ^ θ))
  refine ⟨max N 2 + 1, fun x hx => ?_⟩
  let m := ⌊x⌋₊
  have hm : max N 2 + 1 ≤ m := Nat.le_floor hx
  have hmN : N ≤ m := (le_max_left N 2).trans (by omega)
  have hm2 : 2 ≤ m := (le_max_right N 2).trans (by omega)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hx0 : 0 ≤ x := (by positivity : (0 : ℝ) ≤ (max N 2 + 1 : ℕ)).trans hx
  have hmx : x ≤ 2 * (m : ℝ) := by
    have hlt := Nat.lt_floor_add_one x
    change x < (m : ℝ) + 1 at hlt
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    linarith
  have hpow : x ^ θ ≤ (m : ℝ) ^ ϑ := by
    calc
      x ^ θ ≤ (2 * (m : ℝ)) ^ θ :=
        Real.rpow_le_rpow hx0 hmx hθ.le
      _ = (2 : ℝ) ^ θ * (m : ℝ) ^ θ :=
        Real.mul_rpow (by norm_num) hmpos.le
      _ ≤ (m : ℝ) ^ (ϑ - θ) * (m : ℝ) ^ θ := by
        exact mul_le_mul_of_nonneg_right (hN m hmN) (Real.rpow_nonneg hmpos.le θ)
      _ = (m : ℝ) ^ ϑ := by
        rw [← Real.rpow_add hmpos]
        congr 1
        ring
  exact Nat.floor_le_floor hpow

private theorem nat_bv_rhs_le_real (C A x : ℝ) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hx : 3 ≤ x) :
    C * (⌊x⌋₊ : ℝ) / (Real.log (⌊x⌋₊ : ℝ)) ^ A ≤
      (C * (2 : ℝ) ^ A) * x / (Real.log x) ^ A := by
  let m := ⌊x⌋₊
  have hm3 : 3 ≤ m := Nat.le_floor hx
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
  have hmle : (m : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxle : x ≤ 2 * (m : ℝ) := by
    have hlt := Nat.lt_floor_add_one x
    change x < (m : ℝ) + 1 at hlt
    linarith
  have hlogm : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogle : Real.log x ≤ 2 * Real.log (m : ℝ) := by
    calc
      Real.log x ≤ Real.log (2 * (m : ℝ)) :=
        Real.log_le_log (by linarith) hxle
      _ = Real.log 2 + Real.log (m : ℝ) :=
        Real.log_mul (by norm_num) (ne_of_gt hmpos)
      _ ≤ 2 * Real.log (m : ℝ) := by
        have hlog2 : Real.log 2 ≤ Real.log (m : ℝ) :=
          Real.log_le_log (by norm_num) hm2
        linarith
  have hlogpow : (Real.log x) ^ A ≤
      (2 : ℝ) ^ A * (Real.log (m : ℝ)) ^ A := by
    calc
      (Real.log x) ^ A ≤ (2 * Real.log (m : ℝ)) ^ A :=
        Real.rpow_le_rpow hlogx.le hlogle hA
      _ = (2 : ℝ) ^ A * (Real.log (m : ℝ)) ^ A :=
        Real.mul_rpow (by norm_num) hlogm.le
  have hlogmpow : 0 < (Real.log (m : ℝ)) ^ A :=
    Real.rpow_pos_of_pos hlogm _
  have hlogxpow : 0 < (Real.log x) ^ A := Real.rpow_pos_of_pos hlogx _
  apply (div_le_div_iff₀ hlogmpow hlogxpow).2
  calc
    (C * (m : ℝ)) * (Real.log x) ^ A ≤
        (C * (m : ℝ)) * ((2 : ℝ) ^ A * (Real.log (m : ℝ)) ^ A) :=
      mul_le_mul_of_nonneg_left hlogpow (mul_nonneg hC (by positivity))
    _ = (C * (2 : ℝ) ^ A * (m : ℝ)) * (Real.log (m : ℝ)) ^ A := by ring
    _ ≤ (C * (2 : ℝ) ^ A * x) * (Real.log (m : ℝ)) ^ A := by
      gcongr

private theorem square_le_small_rhs (A T x : ℝ) (hA : 0 ≤ A)
    (hT : 3 ≤ T) (hx : 3 ≤ x) (hxT : x ≤ T) :
    (((⌊x⌋₊ + 1 : ℕ) : ℝ) ^ 2) ≤
      ((T + 1) ^ 2 * (Real.log T) ^ A) * x / (Real.log x) ^ A := by
  have hfloor : (((⌊x⌋₊ + 1 : ℕ) : ℝ)) ≤ T + 1 := by
    push_cast
    have hf : (⌊x⌋₊ : ℝ) ≤ T := (Nat.floor_le (by linarith)).trans hxT
    linarith
  have hsquare : (((⌊x⌋₊ + 1 : ℕ) : ℝ) ^ 2) ≤ (T + 1) ^ 2 := by
    gcongr
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hlogpow : (Real.log x) ^ A ≤ (Real.log T) ^ A :=
    Real.rpow_le_rpow hlogx.le (Real.log_le_log (by linarith) hxT) hA
  have hlogpowx : (Real.log x) ^ A ≤ (Real.log T) ^ A * x := by
    calc
      (Real.log x) ^ A ≤ (Real.log T) ^ A := hlogpow
      _ = (Real.log T) ^ A * 1 := by ring
      _ ≤ (Real.log T) ^ A * x :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hlogT.le A)
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hlogx A)).2
  calc
    (((⌊x⌋₊ + 1 : ℕ) : ℝ) ^ 2) * (Real.log x) ^ A ≤
        (T + 1) ^ 2 * (Real.log x) ^ A :=
      mul_le_mul_of_nonneg_right hsquare (Real.rpow_nonneg hlogx.le A)
    _ ≤ (T + 1) ^ 2 * ((Real.log T) ^ A * x) :=
      mul_le_mul_of_nonneg_left hlogpowx (sq_nonneg _)
    _ = ((T + 1) ^ 2 * (Real.log T) ^ A) * x := by ring

/-- The natural-endpoint Bombieri--Vinogradov theorem implies the
real-endpoint version used by the prime-gap sieve. -/
theorem unconditional_BombieriVinogradov : BombieriVinogradov := by
  intro θ hθ A hA
  let θ₀ : ℝ := max θ (1 / 4)
  let ϑ : ℝ := (θ₀ + 1 / 2) / 2
  have hθθ₀ : θ ≤ θ₀ := le_max_left _ _
  have hθ₀pos : 0 < θ₀ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hθ₀half : θ₀ < (1 / 2 : ℝ) := max_lt hθ (by norm_num)
  have hθ₀ϑ : θ₀ < ϑ := by dsimp [ϑ]; linarith
  have hϑpos : 0 < ϑ := by dsimp [ϑ]; linarith
  have hϑhalf : ϑ < (1 / 2 : ℝ) := by dsimp [ϑ]; linarith
  obtain ⟨M, hM⟩ := real_cutoff_le_nat_cutoff hθ₀pos hθ₀ϑ
  obtain ⟨C, hC, X₀, hX₀, hnat⟩ :=
    BoundedGaps.Maynard.unconditional_bombieriVinogradov ϑ hϑpos hϑhalf A
      (by linarith)
  let T : ℕ := max 3 (max M X₀)
  have hT3 : (3 : ℝ) ≤ T := by exact_mod_cast (le_max_left 3 (max M X₀))
  have hMT : M ≤ T := (le_max_left M X₀).trans (le_max_right 3 (max M X₀))
  have hX₀T : X₀ ≤ T := (le_max_right M X₀).trans (le_max_right 3 (max M X₀))
  let c : ℝ := C * 2 ^ A + ((T : ℝ) + 1) ^ 2 * (Real.log T) ^ A + 1
  have hlogT : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by linarith)
  have hlarge : C * 2 ^ A ≤ c := by
    dsimp [c]
    have : 0 ≤ (((T : ℝ) + 1) ^ 2 * (Real.log T) ^ A) :=
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hlogT A)
    linarith
  have hsmall : ((T : ℝ) + 1) ^ 2 * (Real.log T) ^ A ≤ c := by
    dsimp [c]
    have : 0 ≤ C * 2 ^ A := mul_nonneg hC (Real.rpow_nonneg (by norm_num) A)
    linarith
  have hcpos : 0 < c := by
    have hc1 : 0 ≤ C * 2 ^ A :=
      mul_nonneg hC (Real.rpow_nonneg (by norm_num) A)
    have hc2 : 0 ≤ ((T : ℝ) + 1) ^ 2 * (Real.log T) ^ A :=
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hlogT A)
    dsimp [c]
    linarith
  refine ⟨c, hcpos, ?_⟩
  intro x hx
  have hθone : θ ≤ 1 := by linarith
  have hA0 : 0 ≤ A := by linarith
  have hden : 0 ≤ x / (Real.log x) ^ A :=
    div_nonneg (by linarith) (Real.rpow_nonneg (Real.log_nonneg (by linarith)) A)
  by_cases hxT : x ≤ T
  · calc
      (∑ q ∈ Finset.Icc (1 : ℕ) ⌊x ^ θ⌋₊,
          ⨆ a : (ZMod q)ˣ,
            |(Real.primeCountingZMod x q (a : ZMod q) : ℝ) -
              pi x / (Nat.totient q : ℝ)|)
          ≤ ((⌊x⌋₊ + 1 : ℕ) : ℝ) ^ 2 := real_bv_sum_le_square x θ hx hθone
      _ ≤ (((T : ℝ) + 1) ^ 2 * (Real.log T) ^ A) * x / (Real.log x) ^ A :=
        square_le_small_rhs A T x hA0 hT3 hx hxT
      _ ≤ c * x / (Real.log x) ^ A := by
        rw [mul_div_assoc, mul_div_assoc]
        exact mul_le_mul_of_nonneg_right hsmall hden
  · have hTx : (T : ℝ) ≤ x := le_of_not_ge hxT
    have hMTreal : (M : ℝ) ≤ T := by exact_mod_cast hMT
    have hMx : (M : ℝ) ≤ x := hMTreal.trans hTx
    have hX₀floor : X₀ ≤ ⌊x⌋₊ :=
      (hX₀T.trans (Nat.le_floor hTx))
    have hcut : ⌊x ^ θ⌋₊ ≤ modulusCutoff ϑ ⌊x⌋₊ := by
      exact (Nat.floor_le_floor
        (Real.rpow_le_rpow_of_exponent_le (by linarith) hθθ₀)).trans (hM x hMx)
    calc
      (∑ q ∈ Finset.Icc (1 : ℕ) ⌊x ^ θ⌋₊,
          ⨆ a : (ZMod q)ˣ,
            |(Real.primeCountingZMod x q (a : ZMod q) : ℝ) -
              pi x / (Nat.totient q : ℝ)|)
          ≤ ∑ q ∈ Finset.Icc 1 (modulusCutoff ϑ ⌊x⌋₊),
              maxProgressionDiscrepancy ⌊x⌋₊ q :=
                real_bv_sum_le_nat_sum x θ ϑ hcut
      _ ≤ C * (⌊x⌋₊ : ℝ) / (Real.log (⌊x⌋₊ : ℝ)) ^ A := hnat _ hX₀floor
      _ ≤ (C * 2 ^ A) * x / (Real.log x) ^ A :=
        nat_bv_rhs_le_real C A x hC hA0 hx
      _ ≤ c * x / (Real.log x) ^ A := by
        rw [mul_div_assoc, mul_div_assoc]
        exact mul_le_mul_of_nonneg_right hlarge hden

open Filter Finset MeasureTheory
open scoped BigOperators Topology

namespace Submission

theorem zhang_bounded_prime_gaps :
    ∀ n : ℕ, ∃ p q : ℕ, n ≤ p ∧ p.Prime ∧ q.Prime ∧ p < q ∧ q - p ≤ 246 := by
  intro n
  obtain ⟨m, hm, hgap⟩ :=
    (Filter.frequently_atTop.mp
      (bombieriVinogradov_implies_frequently_prime_gap_le_246
        unconditional_BombieriVinogradov)) n
  refine ⟨Nat.nth Nat.Prime m, Nat.nth Nat.Prime (m + 1), ?_,
    Nat.prime_nth_prime m, Nat.prime_nth_prime (m + 1), ?_, hgap⟩
  · exact hm.trans ((Nat.le_add_right m 2).trans (Nat.add_two_le_nth_prime m))
  · exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (Nat.lt_succ_self m)

end Submission
