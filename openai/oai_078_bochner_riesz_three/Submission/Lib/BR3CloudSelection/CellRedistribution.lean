-- Adapted from: here:o163
-- Own code of x0596, developed in Submission/Obl/br3_eps_regular_pin_chart/CellRedistribution.lean.
import Submission.Lib.BR3CloudSelection.CloudLaws

set_option linter.unusedSectionVars false

/-!
# Redistributing old-cell mass over refined cells

A fixed set of representatives is chosen independently of the direction tag.
Each source anchor splits its original mass equally among all its refined-cell
labels. Thus every event with one good refined cell per good old anchor keeps a
controlled fraction, while the probability law moves only within old cells.
-/

namespace Submission.Lib.BR3CloudSelection

open Finset

section Redistribute

variable {X D Y : Type*} [DecidableEq X] [DecidableEq D] [DecidableEq Y]

/-- The actual law after uniform splitting over all refined-cell labels. -/
noncomputable def uniformSplitPush (A : Finset X) (F : X → Finset D)
    (μ : X → ℝ) (rep : X → D → Y) : Y → ℝ :=
  cloudPush A F (fun x => μ x / (F x).card) rep

theorem uniform_split_mass (A : Finset X) (F : X → Finset D) (μ : X → ℝ)
    (hF : ∀ x ∈ A, (F x).Nonempty) :
    cloudMass A F (fun x => μ x / (F x).card) = ∑ x ∈ A, μ x := by
  unfold cloudMass
  apply sum_congr rfl
  intro x hx
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (card_ne_zero.mpr (hF x hx)))

theorem uniformSplitPush_nonneg (A : Finset X) (F : X → Finset D)
    (μ : X → ℝ) (rep : X → D → Y) (hμ : ∀ x ∈ A, 0 ≤ μ x) (y : Y) :
    0 ≤ uniformSplitPush A F μ rep y := by
  apply cloudPush_nonneg
  intro x hx
  exact div_nonneg (hμ x hx) (Nat.cast_nonneg _)

theorem sum_uniformSplitPush (A : Finset X) (F : X → Finset D)
    (μ : X → ℝ) (rep : X → D → Y) (hF : ∀ x ∈ A, (F x).Nonempty)
    (hprob : (∑ x ∈ A, μ x) = 1) :
    ∑ y ∈ cloudSupport A F rep, uniformSplitPush A F μ rep y = 1 := by
  apply sum_cloudPush
  rw [uniform_split_mass A F μ hF, hprob]
  norm_num

/-- Exact event formula, including collisions between representatives chosen
for different original anchors. -/
theorem sum_uniformSplitPush_filter (A : Finset X) (F : X → Finset D)
    (μ : X → ℝ) (rep : X → D → Y) (hF : ∀ x ∈ A, (F x).Nonempty)
    (hprob : (∑ x ∈ A, μ x) = 1)
    (V : Y → Prop) [DecidablePred V] :
    ∑ y ∈ (cloudSupport A F rep).filter V, uniformSplitPush A F μ rep y =
      ∑ x ∈ A, (μ x / (F x).card) * ((F x).filter (fun d => V (rep x d))).card := by
  unfold uniformSplitPush cloudPush cloudSupport
  rw [sum_normalizedPush_filter]
  have hden : (∑ p ∈ A.sigma F, μ p.1 / (F p.1).card) = 1 := by
    calc
      _ = cloudMass A F (fun x => μ x / (F x).card) :=
        (cloudMass_eq_sum_labels A F (fun x => μ x / (F x).card)).symm
      _ = 1 := by rw [uniform_split_mass A F μ hF, hprob]
  rw [hden, div_one, filter_sigma, sum_sigma]
  simp only [sum_const, nsmul_eq_mul, mul_comm]

/-- A moved event is bounded by any old event containing all its sources. -/
theorem uniformSplitPush_event_le (A : Finset X) (F : X → Finset D)
    (μ : X → ℝ) (rep : X → D → Y) (hμ : ∀ x ∈ A, 0 ≤ μ x)
    (hF : ∀ x ∈ A, (F x).Nonempty) (hprob : (∑ x ∈ A, μ x) = 1)
    (U : X → Prop) [DecidablePred U] (V : Y → Prop) [DecidablePred V]
    (hpre : ∀ x ∈ A, ∀ d ∈ F x, V (rep x d) → U x) :
    ∑ y ∈ (cloudSupport A F rep).filter V, uniformSplitPush A F μ rep y ≤
      ∑ x ∈ A.filter U, μ x := by
  rw [sum_uniformSplitPush_filter A F μ rep hF hprob V, sum_filter]
  apply sum_le_sum
  intro x hx
  by_cases hU : U x
  · rw [ite_eq_left hU]
    calc
      _ ≤ (μ x / (F x).card) * (F x).card :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_filter_le _ _))
          (div_nonneg (hμ x hx) (Nat.cast_nonneg _))
      _ = μ x := div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (card_ne_zero.mpr (hF x hx)))
  · rw [ite_eq_right hU]
    have he : (F x).filter (fun d => V (rep x d)) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro d hd
      obtain ⟨hdF, hdV⟩ := mem_filter.mp hd
      exact hU (hpre x hx d hdF hdV)
    rw [he, card_empty, Nat.cast_zero, mul_zero]

/-- If each good old anchor has at least one good refined cell, uniform
redistribution preserves at least `1/C` of its original mass. This uses one
fixed new probability law for every later direction-dependent good event. -/
theorem uniformSplitPush_event_ge (A : Finset X) (F : X → Finset D)
    (μ : X → ℝ) (rep : X → D → Y) (hμ : ∀ x ∈ A, 0 ≤ μ x)
    (hF : ∀ x ∈ A, (F x).Nonempty) (hprob : (∑ x ∈ A, μ x) = 1)
    {C : ℝ} (_hC : 0 < C) (hcard : ∀ x ∈ A, ((F x).card : ℝ) ≤ C)
    (U : X → Prop) [DecidablePred U] (V : Y → Prop) [DecidablePred V]
    (hgood : ∀ x ∈ A, U x → ∃ d ∈ F x, V (rep x d)) :
    (∑ x ∈ A.filter U, μ x) / C ≤
      ∑ y ∈ (cloudSupport A F rep).filter V, uniformSplitPush A F μ rep y := by
  rw [sum_uniformSplitPush_filter A F μ rep hF hprob V, sum_div, sum_filter]
  apply sum_le_sum
  intro x hx
  have hw : 0 ≤ μ x / (F x).card := div_nonneg (hμ x hx) (Nat.cast_nonneg _)
  by_cases hU : U x
  · rw [ite_eq_left hU]
    obtain ⟨d, hd, hdV⟩ := hgood x hx hU
    have hcount : (1 : ℝ) ≤ ((F x).filter (fun d => V (rep x d))).card := by
      exact_mod_cast (card_pos.mpr ⟨d, mem_filter.mpr ⟨hd, hdV⟩⟩)
    calc
      μ x / C ≤ μ x / (F x).card :=
        div_le_div_of_nonneg_left (hμ x hx)
          (Nat.cast_pos.mpr (card_pos.mpr (hF x hx))) (hcard x hx)
      _ ≤ _ := le_mul_of_one_le_right hw hcount
  · rw [ite_eq_right hU]
    exact mul_nonneg hw (Nat.cast_nonneg _)

/-- The same transported law preserves all direction-dependent good events
simultaneously, hence their weighted product-law average. -/
theorem uniformSplitPush_average_ge {I : Type*} (A : Finset X) (F : X → Finset D)
    (μ : X → ℝ) (rep : X → D → Y) (hμ : ∀ x ∈ A, 0 ≤ μ x)
    (hF : ∀ x ∈ A, (F x).Nonempty) (hprob : (∑ x ∈ A, μ x) = 1)
    {C : ℝ} (hC : 0 < C) (hcard : ∀ x ∈ A, ((F x).card : ℝ) ≤ C)
    (K : Finset I) (ω : I → ℝ) (hω : ∀ k ∈ K, 0 ≤ ω k)
    (U : I → X → Prop) [∀ k, DecidablePred (U k)]
    (V : I → Y → Prop) [∀ k, DecidablePred (V k)]
    (hgood : ∀ k ∈ K, ∀ x ∈ A, U k x → ∃ d ∈ F x, V k (rep x d)) :
    (∑ k ∈ K, ω k * ∑ x ∈ A.filter (U k), μ x) / C ≤
      ∑ k ∈ K, ω k * ∑ y ∈ (cloudSupport A F rep).filter (V k),
        uniformSplitPush A F μ rep y := by
  rw [sum_div]
  apply sum_le_sum
  intro k hk
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (uniformSplitPush_event_ge A F μ rep hμ hF hprob hC hcard
      (U k) (V k) (hgood k hk)) (hω k hk)

/-- The actual moved interval law is dominated by the original law on the
expanded interval. This transports NC without changing the source marginal. -/
theorem uniformSplitPush_interval_le (A : Finset X) (F : X → Finset D)
    (μ : X → ℝ) (rep : X → D → Y) (v : X → ℝ) (w : Y → ℝ)
    (hμ : ∀ x ∈ A, 0 ≤ μ x) (hF : ∀ x ∈ A, (F x).Nonempty)
    (hprob : (∑ x ∈ A, μ x) = 1) {e : ℝ}
    (hclose : ∀ x ∈ A, ∀ d ∈ F x, |w (rep x d) - v x| ≤ e) (z R : ℝ) :
    ∑ y ∈ (cloudSupport A F rep).filter (fun y => |w y - z| ≤ R),
      uniformSplitPush A F μ rep y ≤
        ∑ x ∈ A.filter (fun x => |v x - z| ≤ R + e), μ x := by
  apply uniformSplitPush_event_le A F μ rep hμ hF hprob
    (fun x => |v x - z| ≤ R + e) (fun y => |w y - z| ≤ R)
  intro x hx d hd hdz
  calc
    _ ≤ |v x - w (rep x d)| + |w (rep x d) - z| := abs_sub_le _ _ _
    _ ≤ e + R := add_le_add (by simpa only [abs_sub_comm] using hclose x hx d hd) hdz
    _ = _ := add_comm _ _

end Redistribute

end Submission.Lib.BR3CloudSelection
