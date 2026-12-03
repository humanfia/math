/-
Adapted from: here:o032
Finite conditioning begun by session x0226; arbitrary observations and
countable retained profiles developed by session x0295.
-/

import Submission.Lib.BR3Homogenization.Homogenization
import Submission.Lib.BR3PacketFinite.Information

/-!
Finite observations on an arbitrary finite sample space.  This adapter lets
the table conditioning estimates apply to an exact particle parent, joint
observations, and laws obtained by further restrictions.  There is no bound
on the cardinality of the parent alphabet.

The table conditioning and scalar binning modules were developed on this
same obligation by session x0226 (API post 2026-10-20T13:44Z).
-/

namespace Submission.Lib.BR3Homogenization
namespace FiniteObservations

open Finset
open FiniteConditioning

variable {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]

/-- The joint mass table of two observations, including repeated values. -/
noncomputable def table (p : Ω → ℝ) (X : Ω → α) (Y : Ω → β) : α → β → ℝ :=
  fun x y => Submission.Lib.BR3PacketFinite.Information.fiberMass p
    (fun ω => (X ω, Y ω)) (x, y)

omit [Fintype α] [Fintype β] in
theorem table_nonneg {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (X : Ω → α) (Y : Ω → β) (x : α) (y : β) : 0 ≤ table p X Y x y := by
  classical
  apply sum_nonneg
  intro ω _
  split_ifs
  · exact hp ω
  · exact le_rfl

omit [Fintype α] in
theorem table_row (p : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (x : α) :
    row (table p X Y) x =
      Submission.Lib.BR3PacketFinite.Information.fiberMass p X x := by
  classical
  unfold row table Submission.Lib.BR3PacketFinite.Information.fiberMass
  rw [sum_comm]
  apply sum_congr rfl
  intro ω _
  simp only [Prod.mk.injEq]
  by_cases h : X ω = x <;> simp [h, eq_comm]

theorem table_expectation (p : Ω → ℝ) (X : Ω → α) (Y : Ω → β)
    (f : α → β → ℝ) :
    (∑ x, ∑ y, table p X Y x y * f x y) = ∑ ω, p ω * f (X ω) (Y ω) := by
  simpa only [Fintype.sum_prod_type, table] using
    Submission.Lib.BR3PacketFinite.Information.fiber_sum_mul p
      (fun ω => (X ω, Y ω)) (fun z : α × β => f z.1 z.2)

theorem table_total (p : Ω → ℝ) (X : Ω → α) (Y : Ω → β) :
    (∑ x, ∑ y, table p X Y x y) = ∑ ω, p ω := by
  simpa only [mul_one] using table_expectation p X Y (fun _ _ => 1)

theorem table_event (p : Ω → ℝ) (X : Ω → α) (Y : Ω → β)
    (P : α → β → Prop) [∀ x y, Decidable (P x y)] :
    (∑ x, ∑ y, if P x y then table p X Y x y else 0) =
      ∑ ω, if P (X ω) (Y ω) then p ω else 0 := by
  classical
  simpa only [mul_ite, mul_one, mul_zero] using
    table_expectation p X Y (fun x y => if P x y then 1 else 0)

omit [Fintype α] [Fintype β] in
theorem table_domination {p q : Ω → ℝ} {K : ℝ}
    (hdom : ∀ ω, q ω ≤ K * p ω) (X : Ω → α) (Y : Ω → β) (x : α) (y : β) :
    table q X Y x y ≤ K * table p X Y x y := by
  classical
  unfold table Submission.Lib.BR3PacketFinite.Information.fiberMass
  rw [mul_sum]
  apply sum_le_sum
  intro ω _
  split_ifs
  · exact hdom ω
  · simp

omit [Fintype α] [Fintype β] in
theorem table_pos_iff {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (X : Ω → α) (Y : Ω → β) (x : α) (y : β) :
    0 < table p X Y x y ↔ ∃ ω, X ω = x ∧ Y ω = y ∧ 0 < p ω := by
  classical
  unfold table Submission.Lib.BR3PacketFinite.Information.fiberMass
  rw [sum_pos_iff_of_nonneg (fun ω _ => by split_ifs; exact hp ω; exact le_rfl)]
  simp only [mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨ω, hω⟩
    split_ifs at hω with h
    · exact ⟨ω, h.1, h.2, hω⟩
    · exact False.elim (lt_irrefl _ hω)
  · rintro ⟨ω, hX, hY, hpω⟩
    exact ⟨ω, by simpa only [hX, hY, and_self, ite_true] using hpω⟩

omit [Fintype α] [Fintype β] in
/-- A support statement on samples descends to every positive table entry. -/
theorem table_property_of_support {q : Ω → ℝ} (hq : ∀ ω, 0 ≤ q ω)
    (X : Ω → α) (Y : Ω → β) (P : α → β → Prop)
    (hP : ∀ ω, 0 < q ω → P (X ω) (Y ω)) :
    ∀ x y, 0 < table q X Y x y → P x y := by
  intro x y hxy
  obtain ⟨ω, rfl, rfl, hω⟩ := (table_pos_iff hq X Y x y).mp hxy
  exact hP ω hω

/-- The sampled normalized conditional surprise. -/
noncomputable def surprise (e : ℝ) (p : Ω → ℝ) (X : Ω → α) (Y : Ω → β)
    (ω : Ω) : ℝ :=
  Homogenization.conditionalSurprise e (table p X Y) (X ω) (Y ω)

/-- Natural-log conditional entropy of observations on the sample space. -/
noncomputable def entropy (p : Ω → ℝ) (X : Ω → α) (Y : Ω → β) : ℝ :=
  conditionalEntropy (table p X Y)

theorem entropy_eq_expectation (e : ℝ) (p : Ω → ℝ) (X : Ω → α) (Y : Ω → β) :
    entropy p X Y / Real.log (1 / e) = ∑ ω, p ω * surprise e p X Y ω := by
  unfold surprise
  rw [← table_expectation p X Y
    (fun x y => Homogenization.conditionalSurprise e (table p X Y) x y)]
  simp only [entropy, conditionalEntropy, Homogenization.conditionalSurprise,
    ← mul_div_assoc, mul_neg, ← sum_neg_distrib, ← sum_div]

omit [Fintype α] in
theorem surprise_nonneg {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    {e : ℝ} (he : 0 < e) (he1 : e < 1) (X : Ω → α) (Y : Ω → β) (ω : Ω) :
    0 ≤ surprise e p X Y ω :=
  Homogenization.conditionalSurprise_nonneg (table_nonneg hp X Y) he he1 _ _

/-- All large-surprise events are controlled uniformly in the parent. -/
theorem surprise_tail {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    {e A σ : ℝ} (he : 0 < e) (he1 : e < 1)
    (X : Ω → α) (Y : Ω → β) (hcard : (Fintype.card β : ℝ) ≤ e ^ (-A)) :
    (∑ ω, if A + σ < surprise e p X Y ω then p ω else 0) ≤ e ^ σ := by
  classical
  unfold surprise
  rw [← table_event p X Y (fun x y =>
    A + σ < Homogenization.conditionalSurprise e (table p X Y) x y)]
  exact Homogenization.conditionalSurprise_tail (table_nonneg hp X Y)
    (by rw [table_total, hp1]) he he1 hcard

/-- Uniform bins on the retained support survive every dominated law. -/
theorem entropy_bounds_of_sample_bin {p q : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ ω, 0 ≤ q ω)
    (hp1 : ∑ ω, p ω = 1) (hq1 : ∑ ω, q ω = 1)
    {e K d a : ℝ} (he : 0 < e) (he1 : e < 1) (hK : 0 < K)
    (X : Ω → α) (Y : Ω → β)
    (hdom : ∀ ω, q ω ≤ K * p ω)
    (hbin : ∀ ω, 0 < q ω →
      e ^ (d + a) ≤ table p X Y (X ω) (Y ω) / row (table p X Y) (X ω) ∧
      table p X Y (X ω) (Y ω) / row (table p X Y) (X ω) ≤ e ^ d) :
    d - Real.log K / Real.log (1 / e) ≤ entropy q X Y / Real.log (1 / e) ∧
      entropy q X Y / Real.log (1 / e) ≤ d + a := by
  apply normalized_entropy_bounds_of_bin (table_nonneg hp X Y) (table_nonneg hq X Y)
    (by rw [table_total, hp1]) (by rw [table_total, hq1]) he he1 hK
    (table_domination hdom X Y)
  exact table_property_of_support hq X Y _ hbin

omit [Fintype α] in
/-- The reverse strict inequality for normalized surprise. -/
theorem conditionalSurprise_lt_iff {p : α → β → ℝ}
    (hp : ∀ x y, 0 ≤ p x y) {e H : ℝ} (he : 0 < e) (he1 : e < 1)
    {x : α} {y : β} (hxy : 0 < p x y) :
    Homogenization.conditionalSurprise e p x y < H ↔ e ^ H * row p x < p x y := by
  have hr := row_pos hp hxy
  have hell : 0 < Real.log (1 / e) := Real.log_pos ((one_lt_div he).mpr he1)
  have hlog : Real.log e = -Real.log (1 / e) := by simp only [one_div, Real.log_inv, neg_neg]
  rw [← lt_div_iff₀ hr, ← Real.log_lt_log_iff (Real.rpow_pos_of_pos he H)
    (div_pos hxy hr), Real.log_rpow he, hlog]
  unfold Homogenization.conditionalSurprise
  rw [div_lt_iff₀ hell]
  constructor <;> intro h <;> nlinarith

theorem probability_bounds_of_surprise_bin {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    {e d a : ℝ} (he : 0 < e) (he1 : e < 1) (X : Ω → α) (Y : Ω → β)
    {ω : Ω} (hω : 0 < p ω)
    (hbin : d ≤ surprise e p X Y ω ∧ surprise e p X Y ω ≤ d + a) :
    e ^ (d + a) ≤ table p X Y (X ω) (Y ω) / row (table p X Y) (X ω) ∧
      table p X Y (X ω) (Y ω) / row (table p X Y) (X ω) ≤ e ^ d := by
  have htab := (table_pos_iff hp X Y (X ω) (Y ω)).mpr ⟨ω, rfl, rfl, hω⟩
  have hr := row_pos (table_nonneg hp X Y) htab
  constructor
  · apply le_of_not_gt
    intro h
    have h' := (Homogenization.conditionalSurprise_gt_iff
      (table_nonneg hp X Y) he he1 htab).mpr ((div_lt_iff₀ hr).mp h)
    exact (not_lt_of_ge hbin.2) h'
  · apply le_of_not_gt
    intro h
    have h' := (conditionalSurprise_lt_iff
      (table_nonneg hp X Y) he he1 htab).mpr ((lt_div_iff₀ hr).mp h)
    exact (not_lt_of_ge hbin.1) h'

/-- A uniform surprise bin on the original samples is also an entropy bin
under every normalized law with a specified density loss. -/
theorem entropy_bounds_of_surprise_bin {p q : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ ω, 0 ≤ q ω)
    (hp1 : ∑ ω, p ω = 1) (hq1 : ∑ ω, q ω = 1)
    {e K d a : ℝ} (he : 0 < e) (he1 : e < 1) (hK : 0 < K)
    (X : Ω → α) (Y : Ω → β) (hdom : ∀ ω, q ω ≤ K * p ω)
    (hbin : ∀ ω, 0 < q ω →
      d ≤ surprise e p X Y ω ∧ surprise e p X Y ω ≤ d + a) :
    d - Real.log K / Real.log (1 / e) ≤ entropy q X Y / Real.log (1 / e) ∧
      entropy q X Y / Real.log (1 / e) ≤ d + a := by
  apply entropy_bounds_of_sample_bin hp hq hp1 hq1 he he1 hK X Y hdom
  intro ω hω
  have hpω : 0 < p ω := by nlinarith [hdom ω, hp ω]
  exact probability_bounds_of_surprise_bin hp he he1 X Y hpω (hbin ω hω)

/-- Two-sided concentration of sampled surprises, including density changes
that alter the parent law. The exceptional probability is at most `2η`. -/
theorem surprise_concentration {p q : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ ω, 0 ≤ q ω)
    (hp1 : ∑ ω, p ω = 1) (hq1 : ∑ ω, q ω = 1)
    {e K d a η : ℝ} (he : 0 < e) (he1 : e < 1) (hK : 0 < K) (hη : 0 < η)
    (X : Ω → α) (Y : Ω → β) (hdom : ∀ ω, q ω ≤ K * p ω)
    (hbin : ∀ ω, 0 < q ω →
      d ≤ surprise e p X Y ω ∧ surprise e p X Y ω ≤ d + a) :
    (∑ ω, if surprise e q X Y ω < d - Real.log (K / η) / Real.log (1 / e) ∨
      d + a + Real.log (1 / η) / Real.log (1 / e) < surprise e q X Y ω
      then q ω else 0) ≤ 2 * η := by
  classical
  let P := table p X Y
  let Q := table q X Y
  have hP := table_nonneg hp X Y
  have hQ := table_nonneg hq X Y
  have hell : 0 < Real.log (1 / e) := Real.log_pos ((one_lt_div he).mpr he1)
  have heLog : Real.log e = -Real.log (1 / e) := by simp only [one_div, Real.log_inv, neg_neg]
  have hrat : 0 < K / η := div_pos hK hη
  have htabbin : ∀ x y, 0 < Q x y →
      e ^ (d + a) ≤ P x y / row P x ∧ P x y / row P x ≤ e ^ d := by
    apply table_property_of_support hq X Y
    intro ω hω
    have hpω : 0 < p ω := by nlinarith [hdom ω, hp ω]
    exact probability_bounds_of_surprise_bin hp he he1 X Y hpω (hbin ω hω)
  have htail := conditional_bin_mass_tail hP hQ
    (by rw [table_total, hp1]) (by rw [table_total, hq1]) hK
    (Real.rpow_pos_of_pos he (d + a)) hη (table_domination hdom X Y) htabbin
  rw [table_event q X Y (fun x y =>
    Q x y / row Q x < η * e ^ (d + a) ∨ (K / η) * e ^ d < Q x y / row Q x)] at htail
  apply le_trans (sum_le_sum (s := univ) (fun ω _ => ?_)) htail
  by_cases hω : q ω = 0
  · simp only [hω, ite_self, le_refl]
  have hqω : 0 < q ω := lt_of_le_of_ne (hq ω) (Ne.symm hω)
  have htab := (table_pos_iff hq X Y (X ω) (Y ω)).mpr ⟨ω, rfl, rfl, hqω⟩
  have hr := row_pos hQ htab
  have hcond : 0 < Q (X ω) (Y ω) / row Q (X ω) := div_pos htab hr
  let value := Q (X ω) (Y ω) / row Q (X ω)
  have hgood (hl : η * e ^ (d + a) ≤ value) (hu : value ≤ (K / η) * e ^ d) :
      d - Real.log (K / η) / Real.log (1 / e) ≤ surprise e q X Y ω ∧
        surprise e q X Y ω ≤ d + a + Real.log (1 / η) / Real.log (1 / e) := by
    have hlogl := Real.log_le_log (mul_pos hη (Real.rpow_pos_of_pos he _)) hl
    have hlogu := Real.log_le_log hcond hu
    rw [Real.log_mul hη.ne' (Real.rpow_pos_of_pos he _).ne', Real.log_rpow he,
      heLog] at hlogl
    rw [Real.log_mul hrat.ne' (Real.rpow_pos_of_pos he _).ne', Real.log_rpow he,
      heLog] at hlogu
    change Real.log value ≤ _ at hlogu
    change _ ≤ -Real.log value / Real.log (1 / e) ∧
      -Real.log value / Real.log (1 / e) ≤ _
    rw [show Real.log (1 / η) = -Real.log η by simp]
    constructor
    · apply (le_div_iff₀ hell).mpr
      rw [sub_mul, div_mul_cancel₀ _ hell.ne']
      linarith
    · apply (div_le_iff₀ hell).mpr
      rw [add_mul, div_mul_cancel₀ _ hell.ne']
      linarith
  split_ifs with hbad hmass hmass
  · exact le_rfl
  · exact False.elim (by
      have hg := hgood (le_of_not_gt (not_or.mp hmass).1)
        (le_of_not_gt (not_or.mp hmass).2)
      rcases hbad with hbad | hbad
      · exact (not_lt_of_ge hg.1) hbad
      · exact (not_lt_of_ge hg.2) hbad)
  · exact hq ω
  · exact le_rfl

end FiniteObservations
end Submission.Lib.BR3Homogenization
