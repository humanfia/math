import Mathlib

namespace Submission.Obl.br3_rw_two_scale_projection_exclusion

open Finset

/-- Jensen's quadratic lower bound, with a finite original point probability. -/
theorem weighted_square_mean {X : Type*} (S : Finset X) (μ d : X → ℝ)
    (hμ : ∀ x ∈ S, 0 ≤ μ x) (hprob : ∑ x ∈ S, μ x = 1)
    {q : ℝ} (hq : 0 ≤ q) (hmean : q ≤ ∑ x ∈ S, μ x * d x) :
    q ^ 2 ≤ ∑ x ∈ S, μ x * d x ^ 2 := by
  have hh := sum_sq_le_sum_mul_sum_of_sq_le_mul S hμ
    (fun x hx => mul_nonneg (hμ x hx) (sq_nonneg (d x)))
    (fun x hx => show (μ x * d x) ^ 2 ≤ μ x * (μ x * d x ^ 2) from
      le_of_eq (by ring))
  rw [hprob, one_mul] at hh
  nlinarith

/-- Substantial average retention forces quadratic average overlap, with
the original point and direction weights unchanged. -/
theorem weighted_pair_overlap {X K : Type*} (S : Finset X) (C : Finset K)
    (μ : X → ℝ) (ω : K → ℝ) (E : K → X → ℝ)
    (hμ : ∀ x ∈ S, 0 ≤ μ x) (hprob : ∑ x ∈ S, μ x = 1)
    {q : ℝ} (hq : 0 ≤ q)
    (hmean : q ≤ ∑ k ∈ C, ω k * (∑ x ∈ S, μ x * E k x)) :
    q ^ 2 ≤ ∑ k ∈ C, ∑ l ∈ C,
      ω k * ω l * (∑ x ∈ S, μ x * E k x * E l x) := by
  have hmean' : q ≤ ∑ x ∈ S, μ x * (∑ k ∈ C, ω k * E k x) := by
    calc
      q ≤ ∑ k ∈ C, ω k * (∑ x ∈ S, μ x * E k x) := hmean
      _ = ∑ k ∈ C, ∑ x ∈ S, μ x * (ω k * E k x) := by
        simp_rw [mul_sum]
        apply sum_congr rfl
        intro k hk
        apply sum_congr rfl
        intro x hx
        ring
      _ = ∑ x ∈ S, μ x * (∑ k ∈ C, ω k * E k x) := by
        rw [sum_comm]
        simp_rw [mul_sum]
  have hh := weighted_square_mean S μ (fun x => ∑ k ∈ C, ω k * E k x)
    hμ hprob hq hmean'
  refine hh.trans_eq ?_
  calc
    (∑ x ∈ S, μ x * (∑ k ∈ C, ω k * E k x) ^ 2) =
        ∑ x ∈ S, ∑ k ∈ C, ∑ l ∈ C,
          ω k * ω l * (μ x * E k x * E l x) := by
      simp only [pow_two, mul_sum, sum_mul]
      apply sum_congr rfl
      intro x hx
      apply sum_congr rfl
      intro k hk
      apply sum_congr rfl
      intro l hl
      ring
    _ = ∑ k ∈ C, ∑ l ∈ C, ∑ x ∈ S,
        ω k * ω l * (μ x * E k x * E l x) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro k hk
      rw [sum_comm]
    _ = _ := by simp_rw [mul_sum]

/-- At least half of a symmetric nonnegative pair sum has its coordinates
in the prescribed weak order; equal coordinates are allowed. -/
theorem sum_le_twice_ordered_sum {K : Type*} (C : Finset K)
    (w : K → ℝ) (t : K → K → ℝ)
    (ht : ∀ k ∈ C, ∀ l ∈ C, 0 ≤ t k l)
    (hsym : ∀ k ∈ C, ∀ l ∈ C, t k l = t l k) :
    (∑ k ∈ C, ∑ l ∈ C, t k l) ≤
      2 * (∑ k ∈ C, ∑ l ∈ C.filter (fun l => w l ≤ w k), t k l) := by
  classical
  have hpoint (k : K) (hk : k ∈ C) (l : K) (hl : l ∈ C) :
      t k l ≤ (if w l ≤ w k then t k l else 0) +
        (if w k ≤ w l then t k l else 0) := by
    rcases le_total (w l) (w k) with h | h
    · rw [if_pos h]
      exact le_add_of_nonneg_right (ite_nonneg (ht k hk l hl) (le_refl 0))
    · rw [if_pos h]
      exact le_add_of_nonneg_left (ite_nonneg (ht k hk l hl) (le_refl 0))
  have hswap : (∑ k ∈ C, ∑ l ∈ C, if w k ≤ w l then t k l else 0) =
      ∑ k ∈ C, ∑ l ∈ C, if w l ≤ w k then t k l else 0 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro k hk
    apply sum_congr rfl
    intro l hl
    rw [hsym l hl k hk]
  calc
    _ ≤ ∑ k ∈ C, ∑ l ∈ C,
        ((if w l ≤ w k then t k l else 0) +
          (if w k ≤ w l then t k l else 0)) :=
      sum_le_sum fun k hk => sum_le_sum fun l hl => hpoint k hk l hl
    _ = 2 * (∑ k ∈ C, ∑ l ∈ C, if w l ≤ w k then t k l else 0) := by
      simp_rw [sum_add_distrib]
      rw [hswap]
      ring
    _ = _ := by simp_rw [sum_filter]

/-- An averaged ratio strictly above a threshold has a positive-weight,
positive-mass witness above the same threshold. -/
theorem exists_weighted_ratio_gt {K : Type*} (C : Finset K) (ω m d : K → ℝ)
    {t : ℝ} (_ht : 0 ≤ t) (hω : ∀ k ∈ C, 0 ≤ ω k)
    (hm : ∀ k ∈ C, 0 ≤ m k) (hd : ∀ k ∈ C, d k ≤ m k)
    (havg : t * (∑ k ∈ C, ω k * m k) < ∑ k ∈ C, ω k * d k) :
    ∃ k ∈ C, 0 < ω k ∧ 0 < m k ∧ t * m k < d k := by
  have hh : (∑ k ∈ C, ω k * (t * m k)) < ∑ k ∈ C, ω k * d k := by
    calc
      _ = t * (∑ k ∈ C, ω k * m k) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro k hk
        ring
      _ < _ := havg
  obtain ⟨k, hk, hkd⟩ := exists_lt_of_sum_lt hh
  have hωk : 0 < ω k := by
    by_contra h
    have hz : ω k = 0 := le_antisymm (le_of_not_gt h) (hω k hk)
    simp only [hz, zero_mul, lt_self_iff_false] at hkd
  have hratio := (mul_lt_mul_iff_right₀ hωk).mp hkd
  have hmk : 0 < m k := by
    by_contra h
    have hz : m k = 0 := le_antisymm (le_of_not_gt h) (hm k hk)
    rw [hz, mul_zero] at hratio
    have := hd k hk
    linarith
  exact ⟨k, hk, hωk, hmk, hratio⟩

/-- The ordered overlap estimate for actual retained finite populations. -/
theorem ordered_retained_overlap {X K : Type*} [DecidableEq X]
    (S : Finset X) (C : Finset K) (μ : X → ℝ) (ω w : K → ℝ)
    (F : K → Finset X) (hF : ∀ k ∈ C, F k ⊆ S)
    (hμ : ∀ x ∈ S, 0 ≤ μ x) (hprob : ∑ x ∈ S, μ x = 1)
    (hω : ∀ k ∈ C, 0 ≤ ω k) {q : ℝ} (hq : 0 ≤ q)
    (hmean : q ≤ ∑ k ∈ C, ω k * (∑ x ∈ F k, μ x)) :
    q ^ 2 ≤ 2 * (∑ k ∈ C, ω k *
      (∑ l ∈ C.filter (fun l => w l ≤ w k), ω l * (∑ x ∈ F k ∩ F l, μ x))) := by
  classical
  let E : K → X → ℝ := fun k x => if x ∈ F k then 1 else 0
  have hsingle (k : K) (hk : k ∈ C) :
      (∑ x ∈ S, μ x * E k x) = ∑ x ∈ F k, μ x := by
    simp only [E, mul_ite, mul_one, mul_zero]
    rw [← sum_filter]
    congr 1
    ext x
    simp only [mem_filter]
    exact ⟨fun hx => hx.2, fun hx => ⟨hF k hk hx, hx⟩⟩
  have hpair (k : K) (hk : k ∈ C) (l : K) (hl : l ∈ C) :
      (∑ x ∈ S, μ x * E k x * E l x) = ∑ x ∈ F k ∩ F l, μ x := by
    have hfilter : S.filter (fun x => x ∈ F k ∧ x ∈ F l) = F k ∩ F l := by
      ext x
      simp only [mem_filter, mem_inter]
      exact ⟨fun hx => hx.2, fun hx => ⟨hF k hk hx.1, hx⟩⟩
    rw [← hfilter, sum_filter]
    apply sum_congr rfl
    intro x hx
    by_cases hkx : x ∈ F k <;> by_cases hlx : x ∈ F l <;> simp [E, hkx, hlx]
  have hmean' : q ≤ ∑ k ∈ C, ω k * (∑ x ∈ S, μ x * E k x) := by
    convert hmean using 1
    exact sum_congr rfl fun k hk => congrArg (fun z => ω k * z) (hsingle k hk)
  have hh := weighted_pair_overlap S C μ ω E hμ hprob hq hmean'
  have hrewrite : (∑ k ∈ C, ∑ l ∈ C,
      ω k * ω l * (∑ x ∈ S, μ x * E k x * E l x)) =
      ∑ k ∈ C, ∑ l ∈ C, ω k * ω l * (∑ x ∈ F k ∩ F l, μ x) := by
    apply sum_congr rfl
    intro k hk
    apply sum_congr rfl
    intro l hl
    rw [hpair k hk l hl]
  rw [hrewrite] at hh
  have horder := sum_le_twice_ordered_sum C w
    (fun k l => ω k * ω l * (∑ x ∈ F k ∩ F l, μ x))
    (fun k hk l hl => mul_nonneg (mul_nonneg (hω k hk) (hω l hl))
      (sum_nonneg fun x hx => hμ x (hF k hk (mem_inter.mp hx).1)))
    (fun k hk l hl => by rw [inter_comm, mul_comm (ω k) (ω l)])
  exact (hh.trans horder).trans_eq (by simp only [mul_sum, mul_assoc])

/-- Remove a small amount of bad-cell mass from every pair overlap and
charge the loss once against the normalized direction probability. -/
theorem ordered_good_average {X K : Type*} [DecidableEq X]
    (S : Finset X) (C : Finset K) (μ : X → ℝ) (ω w : K → ℝ)
    (F G : K → Finset X) (Good : K → K → X → Prop)
    [∀ k l x, Decidable (Good k l x)]
    (hF : ∀ k ∈ C, F k ⊆ S) (hG : ∀ k ∈ C, G k ⊆ F k)
    (hμ : ∀ x ∈ S, 0 ≤ μ x) (hpoint : ∑ x ∈ S, μ x = 1)
    (hω : ∀ k ∈ C, 0 ≤ ω k) (hdir : ∑ k ∈ C, ω k = 1)
    {q τ : ℝ} (hq : 0 ≤ q) (hτ : 0 ≤ τ)
    (hmean : q ≤ ∑ k ∈ C, ω k * (∑ x ∈ G k, μ x))
    (hbad : ∀ k ∈ C, ∀ l ∈ C,
      (∑ x ∈ (G k ∩ G l).filter (fun x => ¬ Good k l x), μ x) ≤ τ) :
    q ^ 2 / 2 - τ ≤ ∑ k ∈ C, ω k *
      (∑ l ∈ C.filter (fun l => w l ≤ w k),
        ω l * (∑ x ∈ (F k).filter (Good k l), μ x)) := by
  classical
  have htransfer (D : Finset K) (hD : D ⊆ C) (p d : K → ℝ)
      (hpd : ∀ k ∈ D, p k ≤ d k + τ) :
      (∑ k ∈ D, ω k * p k) ≤ (∑ k ∈ D, ω k * d k) + τ := by
    have hmass : (∑ k ∈ D, ω k) ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg hD (fun k hk _ => hω k hk)).trans_eq hdir
    calc
      _ ≤ ∑ k ∈ D, ω k * (d k + τ) := sum_le_sum fun k hk =>
        mul_le_mul_of_nonneg_left (hpd k hk) (hω k (hD hk))
      _ = (∑ k ∈ D, ω k * d k) + τ * (∑ k ∈ D, ω k) := by
        simp_rw [mul_add]
        rw [sum_add_distrib, ← sum_mul]
        ring
      _ ≤ (∑ k ∈ D, ω k * d k) + τ :=
        add_le_add_right (mul_le_of_le_one_right hτ hmass) _
  have hpair (k : K) (hk : k ∈ C) (l : K) (hl : l ∈ C) :
      (∑ x ∈ G k ∩ G l, μ x) ≤
        (∑ x ∈ (F k).filter (Good k l), μ x) + τ := by
    have hh := sum_filter_add_sum_filter_not (G k ∩ G l) (Good k l) μ
    have hsub : (G k ∩ G l).filter (Good k l) ⊆ (F k).filter (Good k l) :=
      filter_subset_filter _ (inter_subset_left.trans (hG k hk))
    have hle := sum_le_sum_of_subset_of_nonneg hsub
      (fun x hx _ => hμ x (hF k hk (mem_filter.mp hx).1))
    linarith [hbad k hk l hl]
  have hinner (k : K) (hk : k ∈ C) :
      (∑ l ∈ C.filter (fun l => w l ≤ w k), ω l * (∑ x ∈ G k ∩ G l, μ x)) ≤
        (∑ l ∈ C.filter (fun l => w l ≤ w k),
          ω l * (∑ x ∈ (F k).filter (Good k l), μ x)) + τ :=
    htransfer _ (filter_subset _ _) _ _
      (fun l hl => hpair k hk l (mem_filter.mp hl).1)
  have hh := htransfer C Subset.rfl _ _ hinner
  have hp := ordered_retained_overlap S C μ ω w G
    (fun k hk => (hG k hk).trans (hF k hk)) hμ hpoint hω hq hmean
  nlinarith

end Submission.Obl.br3_rw_two_scale_projection_exclusion
