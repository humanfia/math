/- Adapted from: here:o161

Own o161/x0586 proofs, commits 5e7d0c8, d3c7ceb, 04eebc0, fe805bc, 1d8e738;
promoted from `Submission/Obl/br3_rw_saturated_small_slope_normalization/Collision.lean`.
-/

import Submission.Lib.BR3TwoSided.Basic

namespace Submission.Lib.BR3TwoSided

open scoped BigOperators

/-- A collision lower bound forces mass onto a small set of heavy tags. -/
theorem heavy_tags_of_collision {I : Type*} (B : Finset I) (ν : I → ℝ)
    {A θ τ : ℝ} (hν : ∀ i ∈ B, 0 ≤ ν i) (hprob : ∑ i ∈ B, ν i = 1)
    (hA : 0 < A) (hmax : ∀ i ∈ B, ν i ≤ A) (hθ : 0 ≤ θ)
    (hcollision : θ + 2 * A * τ ≤ ∑ i ∈ B, (ν i) ^ 2) :
    ∃ J ⊆ B, θ * (J.card : ℝ) ≤ 1 ∧ 2 * τ ≤ ∑ i ∈ J, ν i := by
  classical
  let J := B.filter (fun i => θ ≤ ν i)
  have hJ : J ⊆ B := Finset.filter_subset _ _
  have hmass : (∑ i ∈ J, ν i) ≤ 1 := by
    rw [← hprob]
    exact Finset.sum_le_sum_of_subset_of_nonneg hJ (fun i hi _ => hν i hi)
  have hcard : θ * (J.card : ℝ) ≤ 1 := by
    calc
      θ * (J.card : ℝ) = ∑ _i ∈ J, θ := by simp [mul_comm]
      _ ≤ ∑ i ∈ J, ν i := Finset.sum_le_sum (fun i hi => (Finset.mem_filter.mp hi).2)
      _ ≤ 1 := hmass
  have hpoint (i : I) (hi : i ∈ B) :
      (ν i) ^ 2 ≤ (if θ ≤ ν i then A * ν i else 0) + θ * ν i := by
    by_cases hh : θ ≤ ν i
    · rw [if_pos hh]
      nlinarith [hν i hi, hmax i hi, mul_nonneg hθ (hν i hi)]
    · rw [if_neg hh]
      nlinarith [hν i hi, lt_of_not_ge hh]
  have hupper : (∑ i ∈ B, (ν i) ^ 2) ≤ A * (∑ i ∈ J, ν i) + θ := by
    calc
      _ ≤ ∑ i ∈ B, ((if θ ≤ ν i then A * ν i else 0) + θ * ν i) :=
        Finset.sum_le_sum hpoint
      _ = A * (∑ i ∈ J, ν i) + θ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hprob, mul_one]
        congr 1
        simp only [J, Finset.sum_filter, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        split_ifs <;> simp
  refine ⟨J, hJ, hcard, ?_⟩
  nlinarith

noncomputable def incidenceLaw {X Y K : Type*} [DecidableEq K] (P : Finset X) (m : ℕ)
    (T : X → Finset Y) (tag : Y → K) (k : K) : ℝ :=
  (∑ x ∈ P, (((T x).filter (fun l => tag l = k)).card : ℝ)) /
    ((P.card : ℝ) * m)

theorem incidenceLaw_nonneg {X Y K : Type*} [DecidableEq K] (P : Finset X) (m : ℕ)
    (T : X → Finset Y) (tag : Y → K) (k : K) :
    0 ≤ incidenceLaw P m T tag k := by
  classical
  unfold incidenceLaw
  positivity

/-- The tag law uses the ORIGINAL uniform incidence table. -/
theorem incidenceLaw_total {X Y K : Type*} [DecidableEq K] (P : Finset X) (m : ℕ)
    (T : X → Finset Y) (tag : Y → K) (B : Finset K)
    (hP : P.Nonempty) (hm : 0 < m) (hcard : ∀ x ∈ P, (T x).card = m)
    (hB : ∀ x ∈ P, ∀ l ∈ T x, tag l ∈ B) :
    ∑ k ∈ B, incidenceLaw P m T tag k = 1 := by
  classical
  have hfib (x : X) (hx : x ∈ P) :
      (∑ k ∈ B, (((T x).filter (fun l => tag l = k)).card : ℝ)) = m := by
    have hh := Finset.card_eq_sum_card_fiberwise (f := tag) (s := T x) (t := B) (hB x hx)
    rw [hcard x hx] at hh
    exact_mod_cast hh.symm
  have hsum : (∑ k ∈ B, ∑ x ∈ P,
      (((T x).filter (fun l => tag l = k)).card : ℝ)) = (P.card : ℝ) * m := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ _x ∈ P, (m : ℝ) := Finset.sum_congr rfl hfib
      _ = _ := by simp
  have hmass : (P.card : ℝ) * m ≠ 0 :=
    ne_of_gt (mul_pos (Nat.cast_pos.mpr hP.card_pos) (Nat.cast_pos.mpr hm))
  simp only [incidenceLaw, ← Finset.sum_div, hsum, div_self hmass]

theorem incidenceLaw_mass {X Y K : Type*} [DecidableEq K] (P : Finset X) (m : ℕ)
    (T : X → Finset Y) (tag : Y → K) (J : Finset K) :
    (∑ k ∈ J, incidenceLaw P m T tag k) =
      (∑ x ∈ P, (((T x).filter (fun l => tag l ∈ J)).card : ℝ)) /
        ((P.card : ℝ) * m) := by
  classical
  simp only [incidenceLaw, ← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  exact_mod_cast Finset.sum_card_fiberwise_eq_card_filter (T x) J tag

/-- Heavy tags select many actual points, each retaining many actual lines.
No claim that the pencils have identical tag supports is needed. -/
theorem retain_heavy_tags {X Y K : Type*} [DecidableEq Y] [DecidableEq K]
    (P : Finset X) (m : ℕ) (T : X → Finset Y) (tag : Y → K) (B : Finset K)
    (hP : P.Nonempty) (hm : 0 < m) (hcard : ∀ x ∈ P, (T x).card = m)
    (hB : ∀ x ∈ P, ∀ l ∈ T x, tag l ∈ B)
    {A θ τ : ℝ} (hA : 0 < A) (hθ : 0 ≤ θ) (hτ : 0 < τ)
    (hmax : ∀ k ∈ B, incidenceLaw P m T tag k ≤ A)
    (hcollision : θ + 2 * A * τ ≤ ∑ k ∈ B, (incidenceLaw P m T tag k) ^ 2) :
    ∃ (Q : Finset X) (V : X → Finset Y) (J : Finset K),
      Q ⊆ P ∧ Q.Nonempty ∧ τ * P.card ≤ (Q.card : ℝ) ∧
      (∀ x ∈ Q, V x ⊆ T x ∧ τ * m ≤ ((V x).card : ℝ)) ∧
      J ⊆ B ∧ θ * (J.card : ℝ) ≤ 1 ∧
      ((Q.biUnion V).image tag) ⊆ J := by
  classical
  obtain ⟨J, hJB, hJcard, hJmass⟩ := heavy_tags_of_collision B (incidenceLaw P m T tag)
    (fun k _ => incidenceLaw_nonneg P m T tag k)
    (incidenceLaw_total P m T tag B hP hm hcard hB) hA hmax hθ hcollision
  let V := fun x => (T x).filter (fun l => tag l ∈ J)
  let Q := P.filter (fun x => τ * m ≤ ((V x).card : ℝ))
  have hm0 : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hP0 : 0 < (P.card : ℝ) := Nat.cast_pos.mpr hP.card_pos
  have hret : 2 * τ * ((P.card : ℝ) * m) ≤ ∑ x ∈ P, ((V x).card : ℝ) := by
    rw [incidenceLaw_mass] at hJmass
    exact (le_div_iff₀ (mul_pos hP0 hm0)).mp hJmass
  have hpoint (x : X) (hx : x ∈ P) :
      ((V x).card : ℝ) ≤ τ * m + if τ * m ≤ ((V x).card : ℝ) then (m : ℝ) else 0 := by
    have hc : ((V x).card : ℝ) ≤ m := by
      exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (hcard x hx)
    split_ifs with hh
    · nlinarith
    · linarith [lt_of_not_ge hh]
  have hupper : (∑ x ∈ P, ((V x).card : ℝ)) ≤
      τ * m * P.card + (Q.card : ℝ) * m := by
    calc
      _ ≤ ∑ x ∈ P, (τ * m + if τ * m ≤ ((V x).card : ℝ) then (m : ℝ) else 0) :=
        Finset.sum_le_sum hpoint
      _ = _ := by
        rw [Finset.sum_add_distrib]
        simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        dsimp [Q]
        ring
  have hQret : τ * P.card ≤ (Q.card : ℝ) := by nlinarith
  have hQne : Q.Nonempty :=
    Finset.card_pos.mp (Nat.cast_pos.mp ((mul_pos hτ hP0).trans_le hQret))
  refine ⟨Q, V, J, Finset.filter_subset _ _, hQne, hQret, ?_, hJB, hJcard, ?_⟩
  · intro x hx
    exact ⟨Finset.filter_subset _ _, (Finset.mem_filter.mp hx).2⟩
  · intro k hk
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨x, hx, hl⟩ := Finset.mem_biUnion.mp hl
    exact (Finset.mem_filter.mp hl).2

/-- Deleting mass from a law with capped atoms loses at most twice the atom
cap times the deleted mass in collision. Both laws use the same denominator. -/
theorem collision_loss_le {K : Type*} (B : Finset K) (ν μ : K → ℝ) {A : ℝ}
    (hμ : ∀ k ∈ B, 0 ≤ μ k) (hsub : ∀ k ∈ B, μ k ≤ ν k)
    (hcap : ∀ k ∈ B, ν k ≤ A) :
    (∑ k ∈ B, ν k ^ 2) ≤ (∑ k ∈ B, μ k ^ 2) +
      2 * A * ((∑ k ∈ B, ν k) - ∑ k ∈ B, μ k) := by
  have hp : ∀ k ∈ B, ν k ^ 2 ≤ μ k ^ 2 + 2 * A * (ν k - μ k) := by
    intro k hk
    have hprod := mul_nonneg (sub_nonneg.mpr (hsub k hk))
      (show 0 ≤ 2 * A - ν k - μ k by linarith [hsub k hk, hcap k hk])
    nlinarith only [hprod]
  calc
    (∑ k ∈ B, ν k ^ 2) ≤ ∑ k ∈ B, (μ k ^ 2 + 2 * A * (ν k - μ k)) :=
      Finset.sum_le_sum hp
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]

/-- A retained sublaw preserves a collision lower bound after an explicitly
charged amount of lost original mass. -/
theorem collision_retained_lower {K : Type*} (B : Finset K) (ν μ : K → ℝ)
    {A τ L : ℝ} (hA : 0 ≤ A)
    (hμ : ∀ k ∈ B, 0 ≤ μ k) (hsub : ∀ k ∈ B, μ k ≤ ν k)
    (hcap : ∀ k ∈ B, ν k ≤ A) (hcoll : L ≤ ∑ k ∈ B, ν k ^ 2)
    (hloss : (∑ k ∈ B, ν k) - (∑ k ∈ B, μ k) ≤ τ) :
    L - 2 * A * τ ≤ ∑ k ∈ B, μ k ^ 2 := by
  have hb := collision_loss_le B ν μ hμ hsub hcap
  have hl := mul_le_mul_of_nonneg_left hloss (show 0 ≤ 2 * A by positivity)
  linarith

end Submission.Lib.BR3TwoSided
