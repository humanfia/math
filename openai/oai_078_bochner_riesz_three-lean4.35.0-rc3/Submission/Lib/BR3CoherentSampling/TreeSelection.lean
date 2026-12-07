/-
Adapted from: here:o191
Own finite coherent sampling proof, session x0712, commits c9b2f43 through
3691e05. Original file: Submission/Obl/br3_rw_lower_edge_fine_collision/TreeSelection.lean.
Only module and namespace paths changed for this shared library.
-/
import Submission.Lib.BR3CoherentSampling.MomentSelection

namespace Submission.Lib.BR3CoherentSampling.TreeSelection

open Finset

/-- Retain rows with useful mass, a bounded second moment contribution,
and bounded critical potential. -/
def good {Ω X : Type*} (f E : Ω → X → ℝ) (C D : ℝ) (ω : Ω) (x : X) : Prop :=
  1 / 4 ≤ f ω x ∧ f ω x ≤ 8 * C ∧ E ω x ≤ 64 * C * D

/-- Coherent sampling of an entire set system. The rows may be arbitrarily
dependent: only each row's first and second moments and potential mean enter.
The same outcome obeys an additional nonnegative penalty bound. -/
theorem exists_good_rows {Ω X : Type*} (O : Finset Ω) (P : Finset X)
    (w : Ω → ℝ) (f E : Ω → X → ℝ) (B : Ω → ℝ)
    (hP : P.Nonempty)
    (hw : ∀ ω ∈ O, 0 ≤ w ω) (hprob : ∑ ω ∈ O, w ω = 1)
    (hf : ∀ ω ∈ O, ∀ x ∈ P, 0 ≤ f ω x)
    (hE : ∀ ω ∈ O, ∀ x ∈ P, 0 ≤ E ω x)
    (hB : ∀ ω ∈ O, 0 ≤ B ω)
    {C D : ℝ} (hC : 0 < C) (hD : 0 < D)
    (hmean : ∀ x ∈ P, ∑ ω ∈ O, w ω * f ω x = 1)
    (hsecond : ∀ x ∈ P, (∑ ω ∈ O, w ω * (f ω x) ^ 2) ≤ C)
    (henergy : ∀ x ∈ P, (∑ ω ∈ O, w ω * E ω x) ≤ D)
    (hbudget : 32 * C * (∑ ω ∈ O, w ω * B ω) ≤ 1) :
    ∃ ω ∈ O, ∃ Q ⊆ P,
      (P.card : ℝ) ≤ 32 * C * Q.card ∧
      (∀ x ∈ Q, 1 / 4 ≤ f ω x ∧ f ω x ≤ 8 * C ∧
        E ω x ≤ 64 * C * D) ∧ B ω < 1 := by
  classical
  let a : Ω → X → ℝ := fun ω x => if good f E C D ω x then f ω x else 0
  let Z : Ω → ℝ := fun ω => ∑ x ∈ P, a ω x
  have ha (ω : Ω) (hω : ω ∈ O) (x : X) (hx : x ∈ P) :
      0 ≤ a ω x ∧ a ω x ≤ f ω x := by
    dsimp [a]
    split_ifs
    · exact ⟨hf ω hω x hx, le_rfl⟩
    · exact ⟨le_rfl, hf ω hω x hx⟩
  have hpoint (ω : Ω) (hω : ω ∈ O) (x : X) (hx : x ∈ P) :
      f ω x ≤ 1 / 4 + (f ω x) ^ 2 / (8 * C) +
        E ω x / (8 * D) + a ω x := by
    have hf0 := hf ω hω x hx
    have hE0 := hE ω hω x hx
    have hsq0 : 0 ≤ (f ω x) ^ 2 / (8 * C) := by positivity
    have hen0 : 0 ≤ E ω x / (8 * D) := by positivity
    have ha0 := (ha ω hω x hx).1
    by_cases hlo : 1 / 4 ≤ f ω x
    · by_cases hhi : f ω x ≤ 8 * C
      · by_cases he : E ω x ≤ 64 * C * D
        · have hg : good f E C D ω x := ⟨hlo, hhi, he⟩
          simp only [a, ite_eq_left hg]
          linarith
        · have hen : f ω x ≤ E ω x / (8 * D) := by
            apply (le_div_iff₀ (by positivity : 0 < 8 * D)).mpr
            have hh := mul_le_mul_of_nonneg_right hhi (show 0 ≤ 8 * D by positivity)
            nlinarith [lt_of_not_ge he]
          linarith
      · have hlarge : 8 * C ≤ f ω x := (lt_of_not_ge hhi).le
        have hsq : f ω x ≤ (f ω x) ^ 2 / (8 * C) := by
          apply (le_div_iff₀ (by positivity : 0 < 8 * C)).mpr
          nlinarith [mul_le_mul_of_nonneg_right hlarge hf0]
        linarith
    · linarith [lt_of_not_ge hlo]
  have hrow (x : X) (hx : x ∈ P) :
      (1 / 2 : ℝ) ≤ ∑ ω ∈ O, w ω * a ω x := by
    have hineq : (1 : ℝ) ≤
        1 / 4 + (∑ ω ∈ O, w ω * (f ω x) ^ 2) / (8 * C) +
          (∑ ω ∈ O, w ω * E ω x) / (8 * D) + ∑ ω ∈ O, w ω * a ω x := by
      calc
        _ = ∑ ω ∈ O, w ω * f ω x := (hmean x hx).symm
        _ ≤ ∑ ω ∈ O, w ω *
            (1 / 4 + (f ω x) ^ 2 / (8 * C) + E ω x / (8 * D) + a ω x) :=
          sum_le_sum (fun ω hω => mul_le_mul_of_nonneg_left (hpoint ω hω x hx) (hw ω hω))
        _ = _ := by
          simp only [mul_add, sum_add_distrib, ← mul_div_assoc, ← sum_div, ← sum_mul, hprob]
          ring
    have hsq : (∑ ω ∈ O, w ω * (f ω x) ^ 2) / (8 * C) ≤ 1 / 8 := by
      apply (div_le_iff₀ (by positivity : 0 < 8 * C)).mpr
      nlinarith [hsecond x hx]
    have hen : (∑ ω ∈ O, w ω * E ω x) / (8 * D) ≤ 1 / 8 := by
      apply (div_le_iff₀ (by positivity : 0 < 8 * D)).mpr
      nlinarith [henergy x hx]
    linarith
  have hZ0 (ω : Ω) (hω : ω ∈ O) : 0 ≤ Z ω :=
    sum_nonneg (fun x hx => (ha ω hω x hx).1)
  have hZmean : (P.card : ℝ) / 2 ≤ ∑ ω ∈ O, w ω * Z ω := by
    calc
      _ = ∑ x ∈ P, (1 / 2 : ℝ) := by simp; ring
      _ ≤ ∑ x ∈ P, ∑ ω ∈ O, w ω * a ω x := sum_le_sum hrow
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro ω _
        exact (mul_sum _ _ _).symm
  have hZsecond : (∑ ω ∈ O, w ω * (Z ω) ^ 2) ≤ C * (P.card : ℝ) ^ 2 := by
    have hpoint2 (ω : Ω) (hω : ω ∈ O) :
        (Z ω) ^ 2 ≤ (P.card : ℝ) * ∑ x ∈ P, (f ω x) ^ 2 := by
      have hh := sq_sum_le_card_mul_sum_sq (s := P) (f := a ω)
      exact hh.trans (mul_le_mul_of_nonneg_left
        (sum_le_sum (fun x hx => pow_le_pow_left₀ (ha ω hω x hx).1 (ha ω hω x hx).2 2))
        (Nat.cast_nonneg _))
    calc
      _ ≤ ∑ ω ∈ O, w ω * ((P.card : ℝ) * ∑ x ∈ P, (f ω x) ^ 2) :=
        sum_le_sum (fun ω hω => mul_le_mul_of_nonneg_left (hpoint2 ω hω) (hw ω hω))
      _ = (P.card : ℝ) * ∑ x ∈ P, ∑ ω ∈ O, w ω * (f ω x) ^ 2 := by
        simp only [mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro x _
        apply sum_congr rfl
        intro ω _
        ring
      _ ≤ (P.card : ℝ) * ∑ _x ∈ P, C :=
        mul_le_mul_of_nonneg_left (sum_le_sum hsecond) (Nat.cast_nonneg _)
      _ = _ := by simp; ring
  have hPpos : 0 < (P.card : ℝ) := Nat.cast_pos.mpr hP.card_pos
  have hBavg0 : 0 ≤ ∑ ω ∈ O, w ω * B ω :=
    sum_nonneg (fun ω hω => mul_nonneg (hw ω hω) (hB ω hω))
  have hsmall : 4 * (C * (P.card : ℝ) ^ 2) * (∑ ω ∈ O, w ω * B ω) <
      ((P.card : ℝ) / 2) ^ 2 := by
    have hscale := mul_le_mul_of_nonneg_right hbudget (sq_nonneg (P.card : ℝ))
    nlinarith [sq_pos_of_pos hPpos]
  obtain ⟨ω, hω, hZω, hBω⟩ :=
    MomentSelection.exists_half_mean_small_penalty O w Z B hw hZ0 hB hprob
      (show 0 < (P.card : ℝ) / 2 by positivity)
      (show 0 ≤ C * (P.card : ℝ) ^ 2 by positivity)
      hZmean hZsecond hsmall
  let Q := P.filter (fun x => good f E C D ω x)
  have hQsub : Q ⊆ P := filter_subset _ _
  have hZQ : Z ω = ∑ x ∈ Q, f ω x := by simp only [Z, a, Q, sum_filter]
  have hZcap : Z ω ≤ 8 * C * Q.card := by
    rw [hZQ]
    calc
      _ ≤ ∑ _x ∈ Q, 8 * C := sum_le_sum (fun x hx => (mem_filter.mp hx).2.2.1)
      _ = _ := by simp; ring
  refine ⟨ω, hω, Q, hQsub, ?_, ?_, hBω⟩
  · nlinarith
  · intro x hx
    exact (mem_filter.mp hx).2

end Submission.Lib.BR3CoherentSampling.TreeSelection
