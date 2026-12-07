import Mathlib.Data.List.GetD
import Submission.PeriodFinite

namespace Submission.PeriodHigher

open scoped ZMod
open AddChar ZMod

def convolutionCounts {p : ℕ} [NeZero p] (S : Finset (ZMod p)) :
    ℕ → List ℕ
  | 0 => List.ofFn fun r : Fin p => if r.val = 0 then 1 else 0
  | k + 1 =>
      let previous := convolutionCounts S k
      List.ofFn fun r : Fin p =>
        ∑ s ∈ S, previous.getD (((r.val : ZMod p) - s).val) 0

def convolutionCount {p : ℕ} [NeZero p] (S : Finset (ZMod p))
    (k : ℕ) (r : ZMod p) : ℕ :=
  (convolutionCounts S k).getD r.val 0

@[simp] lemma convolutionCount_zero {p : ℕ} [NeZero p]
    (S : Finset (ZMod p)) (r : ZMod p) :
    convolutionCount S 0 r = if r = 0 then 1 else 0 := by
  rw [convolutionCount, convolutionCounts,
    List.getD_eq_getElem _ 0 (by simpa using r.val_lt)]
  simp only [List.getElem_ofFn]
  simp only [ZMod.val_eq_zero]

@[simp] lemma convolutionCount_succ {p : ℕ} [NeZero p]
    (S : Finset (ZMod p)) (k : ℕ) (r : ZMod p) :
    convolutionCount S (k + 1) r =
      ∑ s ∈ S, convolutionCount S k (r - s) := by
  rw [convolutionCount, convolutionCounts,
    List.getD_eq_getElem _ 0 (by simpa using r.val_lt)]
  simp only [List.getElem_ofFn]
  apply Finset.sum_congr rfl
  intro s _
  rw [convolutionCount]
  congr 2
  rw [ZMod.natCast_zmod_val]

def convolutionEnergyEleven {p : ℕ} [NeZero p]
    (S : Finset (ZMod p)) : ℕ :=
  ∑ r : ZMod p, convolutionCount S 11 r ^ 2

def belowHouseTwentySecondMomentThreshold {p : ℕ} [NeZero p]
    (S : Finset (ZMod p)) : Prop :=
  (33 ^ 20 : ℤ) *
      (((p * convolutionEnergyEleven S : ℕ) : ℤ) - (S.card ^ 22 : ℕ)) <
    (76 ^ 20 : ℤ) *
      (((p * S.card : ℕ) : ℤ) - (S.card ^ 2 : ℕ))

lemma fourier_convolutionCount
    {p : ℕ} [NeZero p] {ω : ℂ} (hω : IsPrimitiveRoot ω p)
    (S : Finset (ZMod p)) (q : ZMod p) (k : ℕ) :
    (∑ r : ZMod p,
        AddChar.zmodChar p hω.pow_eq_one (-(r * q)) *
          (convolutionCount S k r : ℂ)) =
      PeriodEnergy.periodValue hω S q ^ k := by
  classical
  let χ : AddChar (ZMod p) ℂ := AddChar.zmodChar p hω.pow_eq_one
  induction k with
  | zero =>
      simp
  | succ k ih =>
      have hshift (s : ZMod p) :
          (∑ r : ZMod p, χ (-(r * q)) *
              (convolutionCount S k (r - s) : ℂ)) =
            χ (-(s * q)) *
              ∑ r : ZMod p, χ (-(r * q)) *
                (convolutionCount S k r : ℂ) := by
        rw [← Equiv.sum_comp (Equiv.addRight s)]
        rw [Finset.mul_sum]
        apply Fintype.sum_congr
        intro r
        change χ (-((r + s) * q)) *
            (convolutionCount S k (r + s - s) : ℂ) = _
        rw [show r + s - s = r by abel]
        rw [show -((r + s) * q) = -(s * q) + -(r * q) by ring]
        rw [map_add_eq_mul]
        ring
      rw [pow_succ, ← ih]
      simp only [convolutionCount_succ, Nat.cast_sum]
      calc
        (∑ r : ZMod p, χ (-(r * q)) *
            ∑ s ∈ S, (convolutionCount S k (r - s) : ℂ)) =
            ∑ r : ZMod p, ∑ s ∈ S,
              χ (-(r * q)) * (convolutionCount S k (r - s) : ℂ) := by
                apply Fintype.sum_congr
                intro r
                rw [Finset.mul_sum]
        _ = ∑ s ∈ S, ∑ r : ZMod p,
              χ (-(r * q)) * (convolutionCount S k (r - s) : ℂ) := by
                rw [Finset.sum_comm]
        _ = ∑ s ∈ S, χ (-(s * q)) *
              ∑ r : ZMod p, χ (-(r * q)) *
                (convolutionCount S k r : ℂ) := by
                apply Finset.sum_congr rfl
                intro s _
                exact hshift s
        _ = (∑ s ∈ S, χ (-(s * q))) *
              ∑ r : ZMod p, χ (-(r * q)) *
                (convolutionCount S k r : ℂ) := by
                rw [Finset.sum_mul]
        _ = PeriodEnergy.periodValue hω S q *
              ∑ r : ZMod p,
                AddChar.zmodChar p hω.pow_eq_one (-(r * q)) *
                  (convolutionCount S k r : ℂ) := by
                rfl
      ring

lemma normSq_pow (z : ℂ) (k : ℕ) :
    Complex.normSq (z ^ k) = Complex.normSq z ^ k := by
  simp only [Complex.normSq_eq_norm_sq, norm_pow]
  ring

lemma normSq_natCast (n : ℕ) :
    Complex.normSq (n : ℂ) = (n : ℝ) ^ 2 := by
  rw [Complex.normSq_eq_norm_sq, Complex.norm_natCast]

set_option maxHeartbeats 1000000 in
theorem sum_periodValue_normSq_pow_eleven
    {p : ℕ} [NeZero p] {ω : ℂ} (hω : IsPrimitiveRoot ω p)
    (S : Finset (ZMod p)) :
    ∑ q : ZMod p, Complex.normSq (PeriodEnergy.periodValue hω S q) ^ 11 =
      p * convolutionEnergyEleven S := by
  classical
  let Φ : ZMod p → ℂ := fun r => convolutionCount S 11 r
  have hvalue (q : ZMod p) :
      (∑ r : ZMod p,
          AddChar.zmodChar p hω.pow_eq_one (-(r * q)) * Φ r) =
        PeriodEnergy.periodValue hω S q ^ 11 := by
    simpa only [Φ] using fourier_convolutionCount hω S q 11
  have hparseval := Cassels.sum_normSq_zmodChar hω Φ
  simp_rw [hvalue, normSq_pow] at hparseval
  calc
    ∑ q : ZMod p,
        Complex.normSq (PeriodEnergy.periodValue hω S q) ^ 11 =
        p * ∑ r : ZMod p, Complex.normSq (Φ r) := hparseval
    _ = p * convolutionEnergyEleven S := by
      congr 1
      rw [convolutionEnergyEleven]
      push_cast
      apply Finset.sum_congr rfl
      intro r _
      dsimp only [Φ]
      exact normSq_natCast _

theorem belowHouseTwentySecondMomentThreshold_of_period_norm_lt
    {p : ℕ} [NeZero p] {ω : ℂ} (hω : IsPrimitiveRoot ω p)
    (S : Finset (ZMod p)) (hne : S.Nonempty) (hproper : S.card < p)
    (hupper : ∀ q : ZMod p, q ≠ 0 →
      ‖PeriodEnergy.periodValue hω S q‖ < (76 : ℝ) / 33) :
    belowHouseTwentySecondMomentThreshold S := by
  classical
  let T : Finset (ZMod p) := Finset.univ.erase 0
  let x : ZMod p → ℝ := fun q =>
    Complex.normSq (PeriodEnergy.periodValue hω S q)
  have hzero : x 0 = (S.card : ℝ) ^ 2 := by
    simp [x, PeriodEnergy.periodValue_zero, Complex.normSq_apply]
    ring
  have hsecond : ∑ q ∈ T, x q =
      (S.card : ℝ) * ((p : ℝ) - S.card) := by
    have htotal := PeriodEnergy.sum_periodValue_normSq hω S
    have hsplit := Finset.sum_erase_add
      (s := (Finset.univ : Finset (ZMod p))) (f := x)
      (Finset.mem_univ (0 : ZMod p))
    change (∑ q ∈ T, x q) + x 0 = ∑ q : ZMod p, x q at hsplit
    rw [hzero] at hsplit
    rw [show (∑ q : ZMod p, x q) = (p : ℝ) * S.card by
      simpa only [x] using htotal] at hsplit
    nlinarith
  have hhigher : ∑ q ∈ T, x q ^ 11 =
      ((p * convolutionEnergyEleven S : ℕ) : ℝ) -
        (S.card ^ 22 : ℕ) := by
    have htotal := sum_periodValue_normSq_pow_eleven hω S
    have hsplit := Finset.sum_erase_add
      (s := (Finset.univ : Finset (ZMod p))) (f := fun q => x q ^ 11)
      (Finset.mem_univ (0 : ZMod p))
    change (∑ q ∈ T, x q ^ 11) + x 0 ^ 11 =
      ∑ q : ZMod p, x q ^ 11 at hsplit
    rw [hzero] at hsplit
    rw [show (∑ q : ZMod p, x q ^ 11) =
        ((p * convolutionEnergyEleven S : ℕ) : ℝ) by
      calc
        ∑ q : ZMod p, x q ^ 11 =
            (p : ℝ) * convolutionEnergyEleven S := by
              simpa only [x] using htotal
        _ = ((p * convolutionEnergyEleven S : ℕ) : ℝ) := by norm_num] at hsplit
    push_cast at hsplit ⊢
    nlinarith
  have hsecond_pos : 0 < ∑ q ∈ T, x q := by
    rw [hsecond]
    have hkpos : 0 < S.card := Finset.card_pos.mpr hne
    have hkposR : (0 : ℝ) < S.card := by exact_mod_cast hkpos
    have hkltR : (S.card : ℝ) < p := by exact_mod_cast hproper
    positivity
  have hexists : ∃ q ∈ T, 0 < x q := by
    by_contra h
    push Not at h
    have hall (q : ZMod p) (hq : q ∈ T) : x q = 0 := by
      apply le_antisymm
      · exact h q hq
      · exact Complex.normSq_nonneg _
    have : ∑ q ∈ T, x q = 0 := by
      apply Finset.sum_eq_zero
      intro q hq
      exact hall q hq
    linarith
  have hpoint_le (q : ZMod p) (hq : q ∈ T) :
      x q ^ 11 ≤ ((76 : ℝ) / 33) ^ 20 * x q := by
    have hq0 : q ≠ 0 := Finset.ne_of_mem_erase hq
    have hxnonneg : 0 ≤ x q := Complex.normSq_nonneg _
    have hxupper : x q < ((76 : ℝ) / 33) ^ 2 := by
      have hn := hupper q hq0
      dsimp [x]
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg (PeriodEnergy.periodValue hω S q)]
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
    have hxnonneg : 0 ≤ x q := hxpos.le
    have hxupper : x q < ((76 : ℝ) / 33) ^ 2 := by
      have hn := hupper q (Finset.ne_of_mem_erase hq)
      dsimp [x]
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg (PeriodEnergy.periodValue hω S q)]
    have hp : x q ^ 10 < (((76 : ℝ) / 33) ^ 2) ^ 10 :=
      pow_lt_pow_left₀ hxupper hxnonneg (by norm_num)
    calc
      x q ^ 11 = x q ^ 10 * x q := by ring
      _ < (((76 : ℝ) / 33) ^ 2) ^ 10 * x q :=
        mul_lt_mul_of_pos_right hp hxpos
      _ = ((76 : ℝ) / 33) ^ 20 * x q := by ring
  rw [hhigher, ← Finset.mul_sum, hsecond] at hsum_lt
  have hcleared :
      (33 ^ 20 : ℝ) *
          (((p * convolutionEnergyEleven S : ℕ) : ℝ) -
            (S.card ^ 22 : ℕ)) <
        (76 ^ 20 : ℝ) *
          (((p * S.card : ℕ) : ℝ) - (S.card ^ 2 : ℕ)) := by
    norm_num at hsum_lt ⊢
    nlinarith
  unfold belowHouseTwentySecondMomentThreshold
  exact_mod_cast hcleared

def cardsElevenHigher : List ℕ := [4, 5, 6, 7]

def belowHouseTwentySecondMomentThresholdBool
    (S : Finset (ZMod 11)) : Bool :=
  decide ((33 ^ 20 : ℤ) *
      (((11 * convolutionEnergyEleven S : ℕ) : ℤ) - (S.card ^ 22 : ℕ)) <
    (76 ^ 20 : ℤ) *
      (((11 * S.card : ℕ) : ℤ) - (S.card ^ 2 : ℕ)))

def higherPeriodCheckEleven (S : Finset (ZMod 11)) : Bool :=
  !PeriodFinite.negationStableBool 11 S ||
    !(decide (S.card ∈ cardsElevenHigher)) ||
    !belowHouseTwentySecondMomentThresholdBool S ||
      decide ((PeriodEnergy.nonzeroDilationOrbit S).card ≤ 4)

lemma belowHouseTwentySecondMomentThresholdBool_eq_true
    (S : Finset (ZMod 11)) :
    belowHouseTwentySecondMomentThresholdBool S = true ↔
      belowHouseTwentySecondMomentThreshold S := by
  unfold belowHouseTwentySecondMomentThresholdBool
    belowHouseTwentySecondMomentThreshold
  simp only [decide_eq_true_eq]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem certificateElevenHigher :
    (PeriodFinite.eligibleCandidateSets 11 5 cardsElevenHigher).all
      higherPeriodCheckEleven = true := by
  decide

theorem small_dilation_orbit_eleven
    (S : Finset (ZMod 11)) (hneg : PeriodEnergy.NegationStable S)
    (hcard : S.card ∈ cardsElevenHigher)
    (hthreshold : belowHouseTwentySecondMomentThreshold S) :
    (PeriodEnergy.nonzeroDilationOrbit S).card ≤ 4 := by
  have hchecked : higherPeriodCheckEleven S = true :=
    PeriodEnergy.List.mem_of_all_eq_true certificateElevenHigher (by
      simp only [PeriodFinite.eligibleCandidateSets, List.mem_filter]
      exact ⟨PeriodFinite.mem_candidateSets PeriodFinite.positive_cover_eleven.1
        PeriodFinite.positive_cover_eleven.2 S hneg, by simpa⟩)
  have hneg_bool : PeriodFinite.negationStableBool 11 S = true := by
    apply PeriodEnergy.List.all_eq_true_of_forall
    intro r _
    simp only [decide_eq_true_eq]
    exact hneg r
  have hthreshold_bool :
      belowHouseTwentySecondMomentThresholdBool S = true :=
    (belowHouseTwentySecondMomentThresholdBool_eq_true S).2 hthreshold
  simp [higherPeriodCheckEleven, hneg_bool, hcard, hthreshold_bool] at hchecked
  exact hchecked

end Submission.PeriodHigher
