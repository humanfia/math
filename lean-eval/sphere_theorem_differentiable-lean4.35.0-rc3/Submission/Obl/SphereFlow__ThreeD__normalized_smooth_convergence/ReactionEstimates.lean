import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.BundleCalculus
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.ThreeDRicciAlgebra

/-!
# Component estimates for tensor reaction terms

All constants here are deliberately coarse. Their purpose is to turn the
exact tensor evolution identities into inequalities with a uniform Type I
coefficient, without requiring a spectral tensor-norm API.
-/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset

section FiniteArrays

variable {κ : Type*} [Fintype κ]

/-- Squared Euclidean norm of a finite component array. -/
def arraySqNorm (u : κ → ℝ) : ℝ := ∑ a, u a ^ 2

lemma arraySqNorm_nonneg (u : κ → ℝ) : 0 ≤ arraySqNorm u :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma abs_array_component_le_sqrt (u : κ → ℝ) (a : κ) :
    |u a| ≤ Real.sqrt (arraySqNorm u) := by
  apply Real.le_sqrt_of_sq_le
  simp only [sq_abs, arraySqNorm]
  exact single_le_sum (fun _ _ => sq_nonneg _) (mem_univ a)

lemma abs_sum_le_card_bound (f : κ → ℝ) (C : ℝ) (h : ∀ a, |f a| ≤ C) :
    |∑ a, f a| ≤ Fintype.card κ * C := by
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum fun a _ => h a).trans_eq (by simp))

/-- A coefficient bound controls a quadratic pairing by the squared array norm. -/
theorem abs_bundlePair_le_component_bound (C : κ → κ → ℝ) (u : κ → ℝ)
    {D : ℝ} (hD : 0 ≤ D) (hC : ∀ a b, |C a b| ≤ D) :
    |bundlePair C u u| ≤ (Fintype.card κ : ℝ) ^ 2 * D * arraySqNorm u := by
  have hs := Real.mul_self_sqrt (arraySqNorm_nonneg u)
  have hterm (a b : κ) : |C a b * u a * u b| ≤ D * arraySqNorm u := by
    rw [abs_mul, abs_mul]
    calc
      _ ≤ D * Real.sqrt (arraySqNorm u) * Real.sqrt (arraySqNorm u) := by
        gcongr
        · exact hC a b
        · exact abs_array_component_le_sqrt u a
        · exact abs_array_component_le_sqrt u b
      _ = _ := by rw [mul_assoc, hs]
  calc
    _ ≤ ∑ a, |∑ b, C a b * u a * u b| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : κ, (Fintype.card κ : ℝ) * (D * arraySqNorm u) :=
      sum_le_sum fun a _ => abs_sum_le_card_bound _ _ (hterm a)
    _ = _ := by simp; ring

/-- A componentwise reaction bound gives an energy reaction bound. -/
theorem abs_reaction_pairing_le (J u : κ → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hJ : ∀ a, |J a| ≤ D * Real.sqrt (arraySqNorm u)) :
    |∑ a, J a * u a| ≤ Fintype.card κ * D * arraySqNorm u := by
  have hterm (a : κ) : |J a * u a| ≤ D * arraySqNorm u := by
    rw [abs_mul]
    calc
      _ ≤ (D * Real.sqrt (arraySqNorm u)) * Real.sqrt (arraySqNorm u) := by
        gcongr
        · exact hJ a
        · exact abs_array_component_le_sqrt u a
      _ = _ := by rw [mul_assoc, Real.mul_self_sqrt (arraySqNorm_nonneg u)]
  exact (abs_sum_le_card_bound _ _ hterm).trans_eq (by ring)

end FiniteArrays

/-- The tracefree Ricci reaction, expressed in its scalar and tracefree variables. -/
noncomputable def tracefreeReactionPolynomial (S : ℝ) (A : Fin 3 → Fin 3 → ℝ)
    (i j : Fin 3) : ℝ :=
  -6 * (∑ k, A i k * A k j) - S / 3 * A i j +
    (4 / 3 : ℝ) * (∑ k, ∑ l, A k l ^ 2) * (if i = j then 1 else 0)

/-- A coarse linear bound for the tracefree reaction at a bounded curvature scale. -/
theorem abs_tracefreeReactionPolynomial_le
    (S : ℝ) (A : Fin 3 → Fin 3 → ℝ) {C U : ℝ}
    (hC : 0 ≤ C) (hU : 0 ≤ U) (hS : |S| ≤ C)
    (hAC : ∀ i j, |A i j| ≤ C) (hAU : ∀ i j, |A i j| ≤ U) (i j : Fin 3) :
    |tracefreeReactionPolynomial S A i j| ≤ 32 * C * U := by
  have hp : |∑ k, A i k * A k j| ≤ 3 * (C * U) := by
    apply (abs_sum_le_card_bound _ (C * U) ?_).trans_eq (by norm_num)
    intro k
    rw [abs_mul]
    exact mul_le_mul (hAC i k) (hAU k j) (abs_nonneg _) hC
  have hn : (∑ k, ∑ l, A k l ^ 2) ≤ 9 * C * U := by
    calc
      _ ≤ ∑ _k : Fin 3, ∑ _l : Fin 3, C * U := by
        refine sum_le_sum fun k _ => sum_le_sum fun l _ => ?_
        have h := mul_le_mul (hAC k l) (hAU k l) (abs_nonneg _) hC
        simpa only [← sq, sq_abs] using h
      _ = _ := by simp; ring
  have hn0 : 0 ≤ ∑ k, ∑ l, A k l ^ 2 := by positivity
  have hi : |(if i = j then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
  have h1 : |-6 * (∑ k, A i k * A k j)| ≤ 18 * C * U := by
    rw [abs_mul]
    norm_num
    nlinarith
  have h2 : |S / 3 * A i j| ≤ C * U / 3 := by
    rw [abs_mul, abs_div]
    norm_num
    have h := mul_le_mul hS (hAU i j) (abs_nonneg _) hC
    nlinarith
  have h3 : |(4 / 3 : ℝ) * (∑ k, ∑ l, A k l ^ 2) * (if i = j then 1 else 0)| ≤
      12 * C * U := by
    rw [abs_mul, abs_mul, abs_of_nonneg hn0,
      abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
    calc
      _ ≤ (4 / 3 : ℝ) * (9 * C * U) * 1 := by gcongr
      _ = _ := by ring
  unfold tracefreeReactionPolynomial
  calc
    _ ≤ |-6 * (∑ k, A i k * A k j)| + |S / 3 * A i j| +
        |(4 / 3 : ℝ) * (∑ k, ∑ l, A k l ^ 2) * (if i = j then 1 else 0)| :=
      (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ 18 * C * U + C * U / 3 + 12 * C * U := add_le_add (add_le_add h1 h2) h3
    _ ≤ _ := by nlinarith [mul_nonneg hC hU]

/-- Covariant linearization of the tracefree reaction polynomial. The metric
factors are parallel, so only the scalar and tensor variables contribute. -/
noncomputable def tracefreeReactionDifferential (S : ℝ) (A : Fin 3 → Fin 3 → ℝ)
    (s : ℝ) (B : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  -6 * (∑ k, (B i k * A k j + A i k * B k j)) - s / 3 * A i j - S / 3 * B i j +
    (8 / 3 : ℝ) * (∑ k, ∑ l, A k l * B k l) * (if i = j then 1 else 0)

theorem abs_tracefreeReactionDifferential_le
    (S : ℝ) (A : Fin 3 → Fin 3 → ℝ) (s : ℝ) (B : Fin 3 → Fin 3 → ℝ)
    {C V : ℝ} (hC : 0 ≤ C) (hV : 0 ≤ V)
    (hS : |S| ≤ C) (hs : |s| ≤ 18 * V)
    (hA : ∀ i j, |A i j| ≤ C) (hB : ∀ i j, |B i j| ≤ V) (i j : Fin 3) :
    |tracefreeReactionDifferential S A s B i j| ≤ 67 * C * V := by
  have hprod (i j k l : Fin 3) : |A i j * B k l| ≤ C * V := by
    rw [abs_mul]
    exact mul_le_mul (hA i j) (hB k l) (abs_nonneg _) hC
  have hquad : |∑ k, (B i k * A k j + A i k * B k j)| ≤ 6 * C * V := by
    have h := abs_sum_le_card_bound
      (fun k => B i k * A k j + A i k * B k j) (2 * C * V) (by
        intro k
        have hp := hprod k j i k
        rw [mul_comm (A k j) (B i k)] at hp
        exact (abs_add_le _ _).trans ((add_le_add hp (hprod i k k j)).trans_eq (by ring)))
    simpa only [Fintype.card_fin, Nat.cast_ofNat, show (3 : ℝ) * (2 * C * V) = 6 * C * V by ring]
      using h
  have hpair : |∑ k, ∑ l, A k l * B k l| ≤ 9 * C * V := by
    have h := abs_sum_le_card_bound (fun k => ∑ l, A k l * B k l) (3 * (C * V)) (by
      intro k
      simpa using abs_sum_le_card_bound (fun l => A k l * B k l) (C * V)
        (fun l => hprod k l k l))
    convert h using 1 <;> norm_num <;> ring
  have hi : |(if i = j then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
  have h1 : |-6 * (∑ k, (B i k * A k j + A i k * B k j))| ≤ 36 * C * V := by
    rw [abs_mul]
    norm_num
    nlinarith
  have h2 : |s / 3 * A i j| ≤ 6 * C * V := by
    rw [abs_mul, abs_div]
    norm_num
    have h := mul_le_mul hs (hA i j) (abs_nonneg _) (by positivity : 0 ≤ 18 * V)
    nlinarith
  have h3 : |S / 3 * B i j| ≤ C * V / 3 := by
    rw [abs_mul, abs_div]
    norm_num
    have h := mul_le_mul hS (hB i j) (abs_nonneg _) hC
    nlinarith
  have h4 : |(8 / 3 : ℝ) * (∑ k, ∑ l, A k l * B k l) * (if i = j then 1 else 0)| ≤
      24 * C * V := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8 / 3)]
    calc
      _ ≤ (8 / 3 : ℝ) * (9 * C * V) * 1 := by gcongr
      _ = _ := by ring
  unfold tracefreeReactionDifferential
  calc
    _ ≤ |-6 * (∑ k, (B i k * A k j + A i k * B k j)) - s / 3 * A i j - S / 3 * B i j| +
        |(8 / 3 : ℝ) * (∑ k, ∑ l, A k l * B k l) * (if i = j then 1 else 0)| := abs_add_le _ _
    _ ≤ (|-6 * (∑ k, (B i k * A k j + A i k * B k j)) - s / 3 * A i j| + |S / 3 * B i j|) +
        |(8 / 3 : ℝ) * (∑ k, ∑ l, A k l * B k l) * (if i = j then 1 else 0)| :=
      add_le_add (abs_sub _ _) le_rfl
    _ ≤ (|-6 * (∑ k, (B i k * A k j + A i k * B k j))| + |s / 3 * A i j|) + |S / 3 * B i j| +
        |(8 / 3 : ℝ) * (∑ k, ∑ l, A k l * B k l) * (if i = j then 1 else 0)| :=
      add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl
    _ ≤ 36 * C * V + 6 * C * V + C * V / 3 + 24 * C * V :=
      add_le_add (add_le_add (add_le_add h1 h2) h3) h4
    _ ≤ _ := by nlinarith [mul_nonneg hC hV]

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
