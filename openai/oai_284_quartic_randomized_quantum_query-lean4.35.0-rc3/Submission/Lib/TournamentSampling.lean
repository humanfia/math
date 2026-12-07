import Mathlib

/-!
# Finite sampling analysis for probabilistic tournaments

Original proofs from the supplied paper, Section 3. This module proves the
fractional-weight drift, the ideal miss bound, and the additive bound for
adaptive sampler failures, using only finite real sums.
-/

set_option linter.unusedVariables false

namespace Submission.Lib.TournamentSampling

open Finset

variable {ι : Type*} [Fintype ι]

/-- The total mass of a vector of fractional candidate weights. -/
def totalWeight (w : ι → ℝ) : ℝ := ∑ i, w i

/-- The fractional-weight update after sampling pivot `p`. -/
def updateWeights (a : ι → ι → ℝ) (w : ι → ℝ) (p : ι) : ι → ℝ :=
  fun i => w i * a i p

/-- The quadratic sum appearing in the one-step drift. -/
theorem comparison_quadratic_le
    (a : ι → ι → ℝ) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hdiag : ∀ i, a i i = 0)
    (hcomp : ∀ i j, i ≠ j → a i j + a j i = 1) :
    2 * (∑ p, ∑ i, w p * w i * a i p) ≤ totalWeight w ^ 2 := by
  classical
  have hswap : (∑ p, ∑ i, w p * w i * a p i) =
      ∑ p, ∑ i, w p * w i * a i p := by
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    apply sum_congr rfl
    intro i _
    ring
  calc
    2 * (∑ p, ∑ i, w p * w i * a i p) =
        ∑ p, ∑ i, w p * w i * (a i p + a p i) := by
      simp_rw [mul_add, sum_add_distrib]
      rw [hswap]
      ring
    _ ≤ ∑ p, ∑ i, w p * w i := by
      apply sum_le_sum
      intro p _
      apply sum_le_sum
      intro i _
      have ha : a i p + a p i ≤ 1 := by
        by_cases hip : i = p
        · subst i
          simp [hdiag]
        · exact le_of_eq (hcomp i p hip)
      simpa using mul_le_mul_of_nonneg_left ha (mul_nonneg (hw p) (hw i))
    _ = totalWeight w ^ 2 := by
      simp_rw [← mul_sum]
      rw [← sum_mul]
      dsimp [totalWeight]
      ring

/-- One step of the ideal process halves expected total weight. -/
theorem weighted_drift_le
    (a : ι → ι → ℝ) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hdiag : ∀ i, a i i = 0)
    (hcomp : ∀ i j, i ≠ j → a i j + a j i = 1) :
    (∑ p, w p / totalWeight w * totalWeight (updateWeights a w p)) ≤
      totalWeight w / 2 := by
  have hW : 0 ≤ totalWeight w := sum_nonneg fun i _ => hw i
  by_cases hzero : totalWeight w = 0
  · simp [hzero]
  · have hpos : 0 < totalWeight w := lt_of_le_of_ne hW (Ne.symm hzero)
    have hquad := comparison_quadratic_le a w hw hdiag hcomp
    have heq : (∑ p, w p / totalWeight w * totalWeight (updateWeights a w p)) =
        (∑ p, ∑ i, w p * w i * a i p) / totalWeight w := by
      simp only [totalWeight, updateWeights, mul_sum, div_mul_eq_mul_div, ← sum_div]
      apply congrArg (fun r : ℝ => r / ∑ i, w i)
      apply sum_congr rfl
      intro p _
      apply sum_congr rfl
      intro i _
      ring
    rw [heq, div_le_iff₀ hpos]
    nlinarith

/-- Sampling weights normalized by their sum has mass at most one, even if
all weights vanish. -/
theorem normalized_weights_mass_le_one (w : ι → ℝ) :
    (∑ p, w p / totalWeight w) ≤ 1 := by
  rw [← sum_div]
  change totalWeight w / totalWeight w ≤ 1
  by_cases h : totalWeight w = 0
  · simp [h]
  · exact le_of_eq (div_self h)

/-- Miss probability of the ideal process, dropping paths once the target
has been selected. Zero total weight contributes zero to this expression. -/
noncomputable def idealMiss (a : ι → ι → ℝ) (i : ι) : ℕ → (ι → ℝ) → ℝ
  | 0, _ => 1
  | t + 1, w => by
      classical
      exact ∑ p, if p = i then 0 else
        w p / totalWeight w * idealMiss a i t (updateWeights a w p)

/-- All contributions to the ideal miss probability are nonnegative. -/
theorem idealMiss_nonneg (a : ι → ι → ℝ) (i : ι)
    (ha : ∀ j p, 0 ≤ a j p) (t : ℕ) (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j) :
    0 ≤ idealMiss a i t w := by
  classical
  induction t generalizing w with
  | zero => simp [idealMiss]
  | succ t ih =>
      unfold idealMiss
      apply sum_nonneg
      intro p _
      split_ifs
      · rfl
      · exact mul_nonneg (div_nonneg (hw p) (sum_nonneg fun j _ => hw j))
          (ih (updateWeights a w p) fun j => mul_nonneg (hw j) (ha j p))

/-- The ideal miss expression is a subprobability. -/
theorem idealMiss_le_one (a : ι → ι → ℝ) (i : ι)
    (ha : ∀ j p, 0 ≤ a j p) (t : ℕ) (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j) :
    idealMiss a i t w ≤ 1 := by
  classical
  induction t generalizing w with
  | zero => simp [idealMiss]
  | succ t ih =>
      calc
        idealMiss a i (t + 1) w ≤ ∑ p, w p / totalWeight w := by
          unfold idealMiss
          apply sum_le_sum
          intro p _
          have hp : 0 ≤ w p / totalWeight w :=
            div_nonneg (hw p) (sum_nonneg fun j _ => hw j)
          split_ifs
          · exact hp
          · simpa using mul_le_mul_of_nonneg_left
              (ih (updateWeights a w p) fun j => mul_nonneg (hw j) (ha j p)) hp
        _ ≤ 1 := normalized_weights_mass_le_one w

/-- The surviving target weight times the miss probability is bounded by
the halving drift. This is the finite-sum form of the paper's Markov argument. -/
theorem idealMiss_retention_le
    (a : ι → ι → ℝ) (i : ι) (e : ℝ)
    (ha : ∀ j p, 0 ≤ a j p)
    (hdiag : ∀ j, a j j = 0)
    (hcomp : ∀ j p, j ≠ p → a j p + a p j = 1)
    (he : 0 ≤ e) (hdom : ∀ p, p ≠ i → e ≤ a i p)
    (t : ℕ) (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j) :
    w i * e ^ t * idealMiss a i t w ≤ totalWeight w / 2 ^ t := by
  classical
  induction t generalizing w with
  | zero =>
      simpa [idealMiss, totalWeight] using
        (single_le_sum (fun j (_ : j ∈ (univ : Finset ι)) => hw j) (mem_univ i))
  | succ t ih =>
      have hW : 0 ≤ totalWeight w := sum_nonneg fun j _ => hw j
      have htwo : 0 < (2 : ℝ) ^ t := by positivity
      calc
        w i * e ^ (t + 1) * idealMiss a i (t + 1) w =
            ∑ p, if p = i then 0 else
              w p / totalWeight w *
                (w i * e ^ (t + 1) * idealMiss a i t (updateWeights a w p)) := by
          simp only [idealMiss, mul_sum]
          apply sum_congr rfl
          intro p _
          split_ifs <;> ring
        _ ≤ ∑ p, w p / totalWeight w * (totalWeight (updateWeights a w p) / 2 ^ t) := by
          apply sum_le_sum
          intro p _
          have hup : ∀ j, 0 ≤ updateWeights a w p j :=
            fun j => mul_nonneg (hw j) (ha j p)
          have hp : 0 ≤ w p / totalWeight w := div_nonneg (hw p) hW
          split_ifs with hpi
          · exact mul_nonneg hp (div_nonneg (sum_nonneg fun j _ => hup j) htwo.le)
          · apply mul_le_mul_of_nonneg_left _ hp
            calc
              w i * e ^ (t + 1) * idealMiss a i t (updateWeights a w p) ≤
                  updateWeights a w p i * e ^ t * idealMiss a i t (updateWeights a w p) := by
                dsimp [updateWeights]
                rw [pow_succ]
                have hm := idealMiss_nonneg a i ha t (updateWeights a w p) hup
                nlinarith [mul_nonneg (hw i) (pow_nonneg he t),
                  mul_le_mul_of_nonneg_left (hdom p hpi)
                    (mul_nonneg (mul_nonneg (hw i) (pow_nonneg he t)) hm)]
              _ ≤ totalWeight (updateWeights a w p) / 2 ^ t := ih _ hup
        _ = (∑ p, w p / totalWeight w * totalWeight (updateWeights a w p)) / 2 ^ t := by
          simp only [mul_div_assoc, sum_div]
        _ ≤ (totalWeight w / 2) / 2 ^ t := by
          exact div_le_div_of_nonneg_right (weighted_drift_le a w hw hdiag hcomp) htwo.le
        _ = totalWeight w / 2 ^ (t + 1) := by rw [pow_succ]; ring

/-- Starting with unit weights, a dominant target is missed with probability
at most `2 * card / 2^t` whenever its total comparison error is at most `1/2`. -/
theorem idealMiss_unit_le
    (a : ι → ι → ℝ) (i : ι) (ε : ℝ)
    (ha : ∀ j p, 0 ≤ a j p)
    (hdiag : ∀ j, a j j = 0)
    (hcomp : ∀ j p, j ≠ p → a j p + a p j = 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hdom : ∀ p, p ≠ i → 1 - ε ≤ a i p)
    (t : ℕ) (hbudget : (t : ℝ) * ε ≤ 1 / 2) :
    idealMiss a i t (fun _ => 1) ≤ 2 * (Fintype.card ι : ℝ) / 2 ^ t := by
  have hbern : 1 - (t : ℝ) * ε ≤ (1 - ε) ^ t := by
    simpa only [mul_neg, sub_eq_add_neg] using
      (one_add_mul_le_pow (show (-2 : ℝ) ≤ -ε by linarith) t)
  have hhalf : (1 / 2 : ℝ) ≤ (1 - ε) ^ t := by linarith
  have hn := idealMiss_nonneg a i ha t (fun _ => 1) (fun _ => zero_le_one)
  have hret := idealMiss_retention_le a i (1 - ε) ha hdiag hcomp
    (sub_nonneg.mpr hε1) hdom t (fun _ => 1) (fun _ => zero_le_one)
  simp only [one_mul, totalWeight, sum_const, card_univ, nsmul_eq_mul, mul_one] at hret
  calc
    idealMiss a i t (fun _ => 1) ≤ 2 * ((Fintype.card ι : ℝ) / 2 ^ t) := by
      nlinarith [mul_le_mul_of_nonneg_right hhalf hn]
    _ = 2 * (Fintype.card ι : ℝ) / 2 ^ t := by ring

/-- Candidate weights determined by the pivots already selected. -/
def historyWeights (a : ι → ι → ℝ) : List ι → (ι → ℝ)
  | [] => fun _ => 1
  | p :: h => updateWeights a (historyWeights a h) p

omit [Fintype ι] in
/-- History weights are nonnegative. -/
theorem historyWeights_nonneg (a : ι → ι → ℝ)
    (ha : ∀ j p, 0 ≤ a j p) (h : List ι) (i : ι) :
    0 ≤ historyWeights a h i := by
  induction h with
  | nil => exact zero_le_one
  | cons p h ih => exact mul_nonneg ih (ha i p)

omit [Fintype ι] in
/-- Unless the target has been selected, its weight retains a factor `e`
per round. -/
theorem historyWeights_target_lower (a : ι → ι → ℝ) (i : ι) (e : ℝ)
    (ha : ∀ j p, 0 ≤ a j p) (he : 0 ≤ e)
    (hdom : ∀ p, p ≠ i → e ≤ a i p)
    (h : List ι) (hnot : i ∉ h) :
    e ^ h.length ≤ historyWeights a h i := by
  induction h with
  | nil => simp [historyWeights]
  | cons p h ih =>
      have hpi : p ≠ i := by intro hp; subst p; simp at hnot
      have hih := ih (fun hi => hnot (List.mem_cons_of_mem p hi))
      calc
        e ^ (p :: h).length = e ^ h.length * e := by simp [pow_succ]
        _ ≤ historyWeights a h i * e := mul_le_mul_of_nonneg_right hih he
        _ ≤ historyWeights a h i * a i p := mul_le_mul_of_nonneg_left (hdom p hpi)
          (historyWeights_nonneg a ha h i)
        _ = historyWeights a (p :: h) i := rfl

/-- Probability of missing a target for a finite procedure which either
halts at the current list or samples one further pivot. -/
noncomputable def kernelMiss (pivot : List ι → ι → ℝ) (halt : List ι → ℝ)
    (i : ι) : ℕ → List ι → ℝ
  | 0, h => by classical exact if i ∈ h then 0 else 1
  | t + 1, h => by
      classical
      exact if i ∈ h then 0 else
        halt h + ∑ p, pivot h p * kernelMiss pivot halt i t (p :: h)

/-- Once the target is in the list, stopping or sampling cannot remove it. -/
theorem kernelMiss_of_mem (pivot : List ι → ι → ℝ) (halt : List ι → ℝ)
    (i : ι) (t : ℕ) (h : List ι) (hi : i ∈ h) :
    kernelMiss pivot halt i t h = 0 := by
  cases t <;> simp [kernelMiss, hi]

/-- A sampler whose successful pivot masses are dominated by the ideal law
and whose premature stopping probability is at most `ε` incurs at most
`T * ε` extra miss probability. Histories and failure rates may be adaptive. -/
theorem kernelMiss_le_ideal_add
    (a : ι → ι → ℝ) (i : ι) (ε : ℝ) (T : ℕ)
    (pivot : List ι → ι → ℝ) (halt : List ι → ℝ)
    (ha : ∀ j p, 0 ≤ a j p) (hε : 0 ≤ ε)
    (hp0 : ∀ h p, 0 ≤ pivot h p)
    (hp_le : ∀ h p, pivot h p ≤ historyWeights a h p / totalWeight (historyWeights a h))
    (hh_le : ∀ h, i ∉ h → h.length < T → halt h ≤ ε)
    (t : ℕ) (h : List ι) (ht : h.length + t ≤ T) (hi : i ∉ h) :
    kernelMiss pivot halt i t h ≤
      idealMiss a i t (historyWeights a h) + (t : ℝ) * ε := by
  classical
  induction t generalizing h with
  | zero => simp [kernelMiss, idealMiss, hi]
  | succ t ih =>
      have hterr : 0 ≤ (t : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) hε
      have hweights : ∀ j, 0 ≤ historyWeights a h j := historyWeights_nonneg a ha h
      have hpoint : ∀ p,
          pivot h p * kernelMiss pivot halt i t (p :: h) ≤
            (if p = i then 0 else
              historyWeights a h p / totalWeight (historyWeights a h) *
                idealMiss a i t (historyWeights a (p :: h))) +
            historyWeights a h p / totalWeight (historyWeights a h) * ((t : ℝ) * ε) := by
        intro p
        have hfrac : 0 ≤ historyWeights a h p / totalWeight (historyWeights a h) :=
          div_nonneg (hweights p) (sum_nonneg fun j _ => hweights j)
        by_cases hpi : p = i
        · subst p
          simpa [kernelMiss_of_mem pivot halt i t (i :: h) (by simp)] using
            mul_nonneg hfrac hterr
        · rw [if_neg hpi]
          have hnot : i ∉ p :: h := by simpa [List.mem_cons, eq_comm] using And.intro hpi hi
          have hchild := ih (p :: h) (by simp only [List.length_cons]; omega) hnot
          have hid : 0 ≤ idealMiss a i t (historyWeights a (p :: h)) :=
            idealMiss_nonneg a i ha t _ (historyWeights_nonneg a ha (p :: h))
          calc
            pivot h p * kernelMiss pivot halt i t (p :: h) ≤
                pivot h p * (idealMiss a i t (historyWeights a (p :: h)) + (t : ℝ) * ε) :=
              mul_le_mul_of_nonneg_left hchild (hp0 h p)
            _ ≤ historyWeights a h p / totalWeight (historyWeights a h) *
                (idealMiss a i t (historyWeights a (p :: h)) + (t : ℝ) * ε) :=
              mul_le_mul_of_nonneg_right (hp_le h p) (add_nonneg hid hterr)
            _ = _ := by ring
      calc
        kernelMiss pivot halt i (t + 1) h =
            halt h + ∑ p, pivot h p * kernelMiss pivot halt i t (p :: h) := by
          simp [kernelMiss, hi]
        _ ≤ ε + ∑ p,
            ((if p = i then 0 else
              historyWeights a h p / totalWeight (historyWeights a h) *
                idealMiss a i t (historyWeights a (p :: h))) +
              historyWeights a h p / totalWeight (historyWeights a h) * ((t : ℝ) * ε)) :=
          add_le_add (hh_le h hi (by omega)) (sum_le_sum fun p _ => hpoint p)
        _ = ε + (idealMiss a i (t + 1) (historyWeights a h) +
            (∑ p, historyWeights a h p / totalWeight (historyWeights a h)) * ((t : ℝ) * ε)) := by
          simp only [sum_add_distrib, ← sum_mul, idealMiss, historyWeights]
        _ ≤ ε + (idealMiss a i (t + 1) (historyWeights a h) + (t : ℝ) * ε) := by
          have hmass := mul_le_mul_of_nonneg_right
            (normalized_weights_mass_le_one (historyWeights a h)) hterr
          simp only [one_mul] at hmass
          linarith
        _ = idealMiss a i (t + 1) (historyWeights a h) + ((t + 1 : ℕ) : ℝ) * ε := by
          push_cast
          ring

/-- Before a dominant candidate is selected, every short history leaves at
least half a unit of total weight. -/
theorem history_totalWeight_half
    (a : ι → ι → ℝ) (i : ι) (ε : ℝ) (T : ℕ)
    (ha : ∀ j p, 0 ≤ a j p) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hdom : ∀ p, p ≠ i → 1 - ε ≤ a i p)
    (hbudget : (T : ℝ) * ε ≤ 1 / 2)
    (h : List ι) (ht : h.length ≤ T) (hi : i ∉ h) :
    (1 / 2 : ℝ) ≤ totalWeight (historyWeights a h) := by
  have hbern : 1 - (h.length : ℝ) * ε ≤ (1 - ε) ^ h.length := by
    simpa only [mul_neg, sub_eq_add_neg] using
      (one_add_mul_le_pow (show (-2 : ℝ) ≤ -ε by linarith) h.length)
  have hlen : (h.length : ℝ) * ε ≤ (T : ℝ) * ε :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) hε0
  have hret := historyWeights_target_lower a i (1 - ε) ha (sub_nonneg.mpr hε1) hdom h hi
  have hsum : historyWeights a h i ≤ totalWeight (historyWeights a h) :=
    single_le_sum (fun j _ => historyWeights_nonneg a ha h j) (mem_univ i)
  linarith

/-- The finite weighted tournament succeeds except for the ideal tail
`2 * card / 2^T` and the sum of the at most `T` sampler failure probabilities. -/
theorem kernelMiss_bound
    (a : ι → ι → ℝ) (i : ι) (ε : ℝ) (T : ℕ)
    (pivot : List ι → ι → ℝ) (halt : List ι → ℝ)
    (ha : ∀ j p, 0 ≤ a j p)
    (hdiag : ∀ j, a j j = 0)
    (hcomp : ∀ j p, j ≠ p → a j p + a p j = 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hdom : ∀ p, p ≠ i → 1 - ε ≤ a i p)
    (hbudget : (T : ℝ) * ε ≤ 1 / 2)
    (hp0 : ∀ h p, 0 ≤ pivot h p)
    (hp_le : ∀ h p, pivot h p ≤ historyWeights a h p / totalWeight (historyWeights a h))
    (hh_le : ∀ h, h.length < T → (1 / 2 : ℝ) ≤ totalWeight (historyWeights a h) → halt h ≤ ε) :
    kernelMiss pivot halt i T [] ≤ 2 * (Fintype.card ι : ℝ) / 2 ^ T + (T : ℝ) * ε := by
  have hh : ∀ h, i ∉ h → h.length < T → halt h ≤ ε := by
    intro h hi ht
    exact hh_le h ht (history_totalWeight_half a i ε T ha hε0 hε1 hdom hbudget h ht.le hi)
  have hc := kernelMiss_le_ideal_add a i ε T pivot halt ha hε0 hp0 hp_le hh T [] (by simp) (by simp)
  have hi := idealMiss_unit_le a i ε ha hdiag hcomp hε0 hε1 hdom T hbudget
  simp only [historyWeights] at hc
  linarith

/-- An interface using only real-valued finite-history recurrences. The
weight formula is explicit, so this statement does not expose helper definitions. -/
theorem finite_tournament_miss_bound
    (m T : ℕ) (a : Fin m → Fin m → ℝ) (ε : ℝ)
    (pivot : List (Fin m) → Fin m → ℝ) (halt : List (Fin m) → ℝ)
    (ha : ∀ j p, 0 ≤ a j p)
    (hdiag : ∀ j, a j j = 0)
    (hcomp : ∀ j p, j ≠ p → a j p + a p j = 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hbudget : (T : ℝ) * ε ≤ 1 / 2)
    (hp0 : ∀ h p, 0 ≤ pivot h p)
    (hp_le : ∀ h p, pivot h p ≤ (h.map (fun q => a p q)).prod /
      ∑ j : Fin m, (h.map (fun q => a j q)).prod)
    (hh_le : ∀ h, h.length < T → (1 / 2 : ℝ) ≤
      (∑ j : Fin m, (h.map (fun q => a j q)).prod) → halt h ≤ ε)
    (i : Fin m) (hdom : ∀ p, p ≠ i → 1 - ε ≤ a i p)
    (miss : ℕ → List (Fin m) → ℝ)
    (hbase : ∀ h, miss 0 h = if i ∈ h then 0 else 1)
    (hstep : ∀ t h, miss (t + 1) h = if i ∈ h then 0 else
      halt h + ∑ p, pivot h p * miss t (p :: h)) :
    miss T [] ≤ 2 * (m : ℝ) / 2 ^ T + (T : ℝ) * ε := by
  have hweights : ∀ h j, historyWeights a h j = (h.map (fun q => a j q)).prod := by
    intro h j
    induction h with
    | nil => simp [historyWeights]
    | cons p h ih => simp [historyWeights, updateWeights, ih, mul_comm]
  have hmiss : ∀ t h, miss t h = kernelMiss pivot halt i t h := by
    intro t
    induction t with
    | zero =>
        intro h
        by_cases hi : i ∈ h <;> simp [kernelMiss, hbase, hi]
    | succ t ih =>
        intro h
        by_cases hi : i ∈ h <;> simp [hstep, kernelMiss, ih, hi]
  rw [hmiss]
  simpa using kernelMiss_bound a i ε T pivot halt ha hdiag hcomp hε0 hε1 hdom hbudget hp0
    (by intro h p; simpa only [totalWeight, hweights] using hp_le h p)
    (by intro h ht hw; apply hh_le h ht; simpa only [totalWeight, hweights] using hw)

end Submission.Lib.TournamentSampling
