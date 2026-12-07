-- Adapted from this LOT tree, o202, x0830 commit 11caf62074d3354e94c3b311610821986352b46a.
-- Source: Submission/Obl/br3_rw_fibre_excess_with_chosen_point_allowance/PopulationRestoration/Finite.lean.
-- Existing source and provenance comments are retained below.
-- Adapted from this LOT tree o146, x0738 at 004053fd399b0d2830d12b4885796b81522adfa6, Submission/Obl/br3_rw_fibre_prefix_excess_gain/PopulationRestoration/Finite.lean.
import Submission.Lib.BR3AffineGain.SamplingCore.Finite

/-!
# Sampling translated populations with weighted local caps

A translation contributes an entire population to a ball, rather than a single
point. Its contribution is bounded by the original absolute ball bound. The
exponential moment below retains that bound, independently of the normalized
constant of the restricted source population.
-/

namespace Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.PopulationRestoration

open Finset
open Submission.Lib.BR3AffineGain.SamplingCore

variable {X : Type*} [DecidableEq X]

/-- The chord bound for the exponential on the unit interval. -/
theorem exp_le_one_add_two_mul {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + 2 * x := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (show 0 ≤ 1 - x by linarith) hx (show (1 - x) + x = 1 by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at h
  nlinarith [Real.exp_one_lt_three]

/-- Exponential moment for independent selection of bounded nonnegative
weights. The original absolute weight cap is the unit of normalization. -/
theorem weighted_exp_sum_le (G : Finset X) (a : X → ℝ)
    {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (ha : ∀ x ∈ G, 0 ≤ a x ∧ a x ≤ 1) :
    (∑ W ∈ G.powerset, weight G p W * Real.exp (∑ x ∈ W, a x)) ≤
      Real.exp (2 * p * ∑ x ∈ G, a x) := by
  simp_rw [Real.exp_sum]
  rw [weighted_prod]
  have hb (x : X) (hx : x ∈ G) :
      p * Real.exp (a x) + (1 - p) ≤ Real.exp (2 * p * a x) := by
    have h := mul_le_mul_of_nonneg_left
      (exp_le_one_add_two_mul (ha x hx).1 (ha x hx).2) hp
    have he := Real.add_one_le_exp (2 * p * a x)
    linarith
  calc
    _ ≤ ∏ x ∈ G, Real.exp (2 * p * a x) := by
      exact Finset.prod_le_prod₀
        (fun x _ => by positivity) hb
    _ = Real.exp (2 * p * ∑ x ∈ G, a x) := by
      rw [← Real.exp_sum, Finset.mul_sum]

/-- A weighted upper constraint at four times its mean has a small expected
exponential penalty. -/
theorem weighted_upper_penalty_le (G : Finset X) (a : X → ℝ)
    {p B H : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hB : 0 < B)
    (ha : ∀ x ∈ G, 0 ≤ a x ∧ a x ≤ B)
    (hH : 4 * p * (∑ x ∈ G, a x) ≤ H) :
    (∑ W ∈ G.powerset, weight G p W *
      Real.exp (((∑ x ∈ W, a x) - H) / B)) ≤ Real.exp (-H / (2 * B)) := by
  have hmoment := weighted_exp_sum_le G (fun x => a x / B) hp hp1
    (fun x hx => ⟨div_nonneg (ha x hx).1 hB.le, (div_le_one hB).mpr (ha x hx).2⟩)
  have hmean : 0 ≤ p * (∑ x ∈ G, a x) :=
    mul_nonneg hp (sum_nonneg fun x hx => (ha x hx).1)
  calc
    _ = Real.exp (-H / B) *
        ∑ W ∈ G.powerset, weight G p W * Real.exp (∑ x ∈ W, a x / B) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro W _
      rw [← sum_div, show ((∑ x ∈ W, a x) - H) / B =
        -H / B + (∑ x ∈ W, a x) / B by ring, Real.exp_add]
      ring
    _ ≤ Real.exp (-H / B) * Real.exp (2 * p * ∑ x ∈ G, a x / B) :=
      mul_le_mul_of_nonneg_left hmoment (Real.exp_nonneg _)
    _ = Real.exp (-H / B + 2 * p * ((∑ x ∈ G, a x) / B)) := by
      rw [sum_div, ← Real.exp_add]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      apply (le_div_iff₀ (show 0 < 2 * B by positivity)).mpr
      field_simp
      linarith

/-- Splitting independent selection according to one object. -/
theorem weighted_sum_insert (G : Finset X) {x : X} (hx : x ∉ G)
    (p : ℝ) (F : Finset X → ℝ) :
    (∑ W ∈ (insert x G).powerset, weight (insert x G) p W * F W) =
      (1 - p) * (∑ W ∈ G.powerset, weight G p W * F W) +
      p * (∑ W ∈ G.powerset, weight G p W * F (insert x W)) := by
  rw [sum_powerset_insert hx, mul_sum, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro W hW
    have hcard := card_le_card (mem_powerset.mp hW)
    have hsub : G.card + 1 - W.card = (G.card - W.card) + 1 := by omega
    simp only [weight, card_insert_of_notMem hx, hsub, pow_succ]
    ring
  · apply sum_congr rfl
    intro W hW
    have hxW : x ∉ W := fun h => hx (mem_powerset.mp hW h)
    simp only [weight, card_insert_of_notMem hx, card_insert_of_notMem hxW,
      Nat.add_sub_add_right, pow_succ]
    ring

/-- The selection indicator of a single object has expectation `p`. -/
theorem weighted_mem (G : Finset X) {x : X} (hx : x ∈ G) (p : ℝ) :
    (∑ W ∈ G.powerset, weight G p W * (if x ∈ W then (1 : ℝ) else 0)) = p := by
  have hsplit := weighted_sum_insert (G.erase x) (notMem_erase x G) p
    (fun W => if x ∈ W then (1 : ℝ) else 0)
  rw [insert_erase hx] at hsplit
  have hzero : (∑ W ∈ (G.erase x).powerset,
      weight (G.erase x) p W * (if x ∈ W then (1 : ℝ) else 0)) = 0 := by
    apply sum_eq_zero
    intro W hW
    have hxW : x ∉ W := fun h => (notMem_erase x G) (mem_powerset.mp hW h)
    simp only [ite_eq_right hxW, mul_zero]
  simpa only [hzero, mul_zero, mem_insert_self, ite_true, mul_one,
    sum_weight, zero_add] using hsplit

/-- Two distinct selection indicators have expectation `p²`. -/
theorem weighted_mem_pair (G : Finset X) {x y : X}
    (hx : x ∈ G) (hy : y ∈ G) (hxy : x ≠ y) (p : ℝ) :
    (∑ W ∈ G.powerset, weight G p W *
      (if x ∈ W ∧ y ∈ W then (1 : ℝ) else 0)) = p ^ 2 := by
  have hsplit := weighted_sum_insert (G.erase x) (notMem_erase x G) p
    (fun W => if x ∈ W ∧ y ∈ W then (1 : ℝ) else 0)
  rw [insert_erase hx] at hsplit
  have hzero : (∑ W ∈ (G.erase x).powerset,
      weight (G.erase x) p W * (if x ∈ W ∧ y ∈ W then (1 : ℝ) else 0)) = 0 := by
    apply sum_eq_zero
    intro W hW
    have hxW : x ∉ W := fun h => (notMem_erase x G) (mem_powerset.mp hW h)
    simp only [hxW, false_and, ite_false, mul_zero]
  simp only [hzero, mul_zero, mem_insert_self, mem_insert, true_and,
    Ne.symm hxy, false_or, zero_add] at hsplit
  rw [weighted_mem _ (mem_erase.mpr ⟨Ne.symm hxy, hy⟩)] at hsplit
  simpa only [pow_two] using hsplit

/-- Any nonnegative pair cost on distinct selected objects has exactly its
independent-selection mean. -/
theorem weighted_pair_sum (G : Finset X) (a : X → X → ℝ) (p : ℝ) :
    (∑ W ∈ G.powerset, weight G p W *
      ∑ x ∈ W, ∑ y ∈ W.erase x, a x y) =
      p ^ 2 * ∑ x ∈ G, ∑ y ∈ G.erase x, a x y := by
  have hterm (W : Finset X) (hW : W ∈ G.powerset) :
      (∑ x ∈ W, ∑ y ∈ W.erase x, a x y) =
        ∑ x ∈ G, ∑ y ∈ G.erase x, if x ∈ W ∧ y ∈ W then a x y else 0 := by
    rw [← sum_subset (mem_powerset.mp hW)]
    · apply sum_congr rfl
      intro x hx
      rw [← sum_subset (erase_subset_erase _ (mem_powerset.mp hW))]
      · apply sum_congr rfl
        intro y hy
        simp only [hx, (mem_erase.mp hy).2, and_self, ite_true]
      · intro y hyG hyW
        have hy : y ∉ W := by
          intro h
          exact hyW (mem_erase.mpr ⟨(mem_erase.mp hyG).1, h⟩)
        simp only [hy, and_false, ite_false]
    · intro x hxG hxW
      apply sum_eq_zero
      intro y _
      simp only [hxW, false_and, ite_false]
  calc
    _ = ∑ W ∈ G.powerset, ∑ x ∈ G, ∑ y ∈ G.erase x,
        weight G p W * (if x ∈ W ∧ y ∈ W then a x y else 0) := by
      apply sum_congr rfl
      intro W hW
      rw [hterm W hW, mul_sum]
      apply sum_congr rfl
      intro x _
      rw [mul_sum]
    _ = ∑ x ∈ G, ∑ y ∈ G.erase x, ∑ W ∈ G.powerset,
        weight G p W * (if x ∈ W ∧ y ∈ W then a x y else 0) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
    _ = ∑ x ∈ G, ∑ y ∈ G.erase x, p ^ 2 * a x y := by
      apply sum_congr rfl
      intro x hx
      apply sum_congr rfl
      intro y hy
      have hfactor : (∑ W ∈ G.powerset,
          weight G p W * (if x ∈ W ∧ y ∈ W then a x y else 0)) =
          (∑ W ∈ G.powerset, weight G p W *
            (if x ∈ W ∧ y ∈ W then (1 : ℝ) else 0)) * a x y := by
        rw [sum_mul]
        apply sum_congr rfl
        intro W _
        split_ifs <;> ring
      rw [hfactor, weighted_mem_pair G hx (mem_of_mem_erase hy)
        (Ne.symm (mem_erase.mp hy).1)]
    _ = _ := by simp_rw [← mul_sum]

/-- One sample satisfies all weighted upper caps and a nonnegative auxiliary
cost constraint. The auxiliary cost may count close pairs between translates. -/
theorem exists_weighted_sample_with_cost {I : Type*} (G : Finset X) (K : Finset I)
    (a : I → X → ℝ) (B H : I → ℝ) (cost : Finset X → ℝ)
    {p C E : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hC : 0 < C)
    (hB : ∀ i ∈ K, 0 < B i)
    (ha : ∀ i ∈ K, ∀ x ∈ G, 0 ≤ a i x ∧ a i x ≤ B i)
    (hH : ∀ i ∈ K, 4 * p * (∑ x ∈ G, a i x) ≤ H i)
    (hcost : ∀ W ⊆ G, 0 ≤ cost W)
    (hmeanCost : (∑ W ∈ G.powerset, weight G p W * cost W) ≤ E)
    (hbudget : Real.exp (-(p * G.card) / 4) + Real.exp (-2 * p * G.card) +
      (∑ i ∈ K, Real.exp (-H i / (2 * B i))) + E / C < 1) :
    ∃ W ⊆ G, p * G.card / 4 ≤ (W.card : ℝ) ∧ (W.card : ℝ) ≤ 4 * p * G.card ∧
      (∀ i ∈ K, (∑ x ∈ W, a i x) ≤ H i) ∧ cost W < C := by
  classical
  let lo (W : Finset X) := Real.exp (p * G.card / 4 - ((W ∩ G).card : ℝ))
  let hi (W : Finset X) := Real.exp (((W ∩ G).card : ℝ) - 4 * p * G.card)
  let caps (W : Finset X) := ∑ i ∈ K, Real.exp (((∑ x ∈ W, a i x) - H i) / B i)
  let F (W : Finset X) := lo W + hi W + caps W + cost W / C
  have hlo : (∑ W ∈ G.powerset, weight G p W * lo W) ≤
      Real.exp (-(p * G.card) / 4) := lower_penalty_le G G Subset.rfl hp hp1
  have hhi : (∑ W ∈ G.powerset, weight G p W * hi W) ≤
      Real.exp (-2 * p * G.card) := by
    have h := upper_penalty_le G G Subset.rfl hp hp1 (le_refl (4 * p * (G.card : ℝ)))
    convert h using 1 <;> congr 1 <;> ring
  have hcaps : (∑ W ∈ G.powerset, weight G p W * caps W) ≤
      ∑ i ∈ K, Real.exp (-H i / (2 * B i)) := by
    simp only [caps, mul_sum]
    rw [sum_comm]
    exact sum_le_sum fun i hi =>
      weighted_upper_penalty_le G (a i) hp hp1 (hB i hi) (ha i hi) (hH i hi)
  have hmean : (∑ W ∈ G.powerset, weight G p W * F W) < 1 := by
    calc
      _ = (∑ W ∈ G.powerset, weight G p W * lo W) +
          (∑ W ∈ G.powerset, weight G p W * hi W) +
          (∑ W ∈ G.powerset, weight G p W * caps W) +
          (∑ W ∈ G.powerset, weight G p W * cost W) / C := by
        simp only [F, mul_add, mul_div_assoc, sum_add_distrib, sum_div]
      _ ≤ Real.exp (-(p * G.card) / 4) + Real.exp (-2 * p * G.card) +
          (∑ i ∈ K, Real.exp (-H i / (2 * B i))) + E / C := by
        exact add_le_add (add_le_add (add_le_add hlo hhi) hcaps)
          (div_le_div_of_nonneg_right hmeanCost hC.le)
      _ < 1 := hbudget
  obtain ⟨W, hWG, hF⟩ := exists_lt_one_of_average_lt_one G hp hp1 F hmean
  have hsub := mem_powerset.mp hWG
  have hcost0 : 0 ≤ cost W / C := div_nonneg (hcost W hsub) hC.le
  have hlo0 : 0 ≤ lo W := Real.exp_nonneg _
  have hhi0 : 0 ≤ hi W := Real.exp_nonneg _
  have hcaps0 : 0 ≤ caps W := sum_nonneg fun i hi => Real.exp_nonneg _
  have hloF : lo W ≤ F W := by dsimp only [F]; linarith
  have hhiF : hi W ≤ F W := by dsimp only [F]; linarith
  have hcapsF : caps W ≤ F W := by dsimp only [F]; linarith
  have hcostF : cost W / C ≤ F W := by dsimp only [F]; linarith
  have hlower := Real.exp_lt_one_iff.mp (hloF.trans_lt hF)
  have hupper := Real.exp_lt_one_iff.mp (hhiF.trans_lt hF)
  simp only [inter_eq_left.mpr hsub] at hlower hupper
  refine ⟨W, hsub, by linarith, by linarith, ?_, ?_⟩
  · intro i hi
    have hterm : Real.exp (((∑ x ∈ W, a i x) - H i) / B i) ≤ caps W := by
      exact single_le_sum
        (f := fun j => Real.exp (((∑ x ∈ W, a j x) - H j) / B j))
        (fun j hj => Real.exp_nonneg _) hi
    have hneg := Real.exp_lt_one_iff.mp ((hterm.trans hcapsF).trans_lt hF)
    have := (div_lt_iff₀ (hB i hi)).mp hneg
    linarith
  · exact (div_lt_one hC).mp (hcostF.trans_lt hF)

end Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.PopulationRestoration
