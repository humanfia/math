import Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.Bianchi

/-!
# Three-dimensional curvature algebra

In an orthonormal frame the Ricci contraction determines the entire curvature
tensor. We use twice the identity to avoid division in a differential ring.
-/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset

set_option linter.unusedSectionVars false

variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- Ricci contraction of an orthonormal curvature array. -/
def frameRicci (Rm : Fin 3 → Fin 3 → Fin 3 → Fin 3 → R) (j k : Fin 3) : R :=
  ∑ i, Rm i j k i

/-- Scalar contraction of an orthonormal curvature array. -/
def frameScalarCurvature (Rm : Fin 3 → Fin 3 → Fin 3 → Fin 3 → R) : R :=
  ∑ j, frameRicci Rm j j

theorem frameRicci_symm (Rm : Fin 3 → Fin 3 → Fin 3 → Fin 3 → R)
    (hfirst : ∀ i j k l, Rm i j k l = -Rm j i k l)
    (hlast : ∀ i j k l, Rm i j k l = -Rm i j l k)
    (hpair : ∀ i j k l, Rm i j k l = Rm k l i j) (i j : Fin 3) :
    frameRicci Rm i j = frameRicci Rm j i := by
  unfold frameRicci
  refine sum_congr rfl fun k _ => ?_
  rw [hpair k i j k, hfirst j k k i, hlast k j k i, neg_neg]

/-- In dimension three, a curvature array with the metric symmetries is
determined by its Ricci contraction. -/
theorem riemann_eq_ricci_three (Rm : Fin 3 → Fin 3 → Fin 3 → Fin 3 → R)
    (hfirst : ∀ i j k l, Rm i j k l = -Rm j i k l)
    (hlast : ∀ i j k l, Rm i j k l = -Rm i j l k)
    (hpair : ∀ i j k l, Rm i j k l = Rm k l i j) (i j k l : Fin 3) :
    2 * Rm i j k l =
      2 * (frameRicci Rm i l * (if j = k then 1 else 0) +
        frameRicci Rm j k * (if i = l then 1 else 0) -
        frameRicci Rm i k * (if j = l then 1 else 0) -
        frameRicci Rm j l * (if i = k then 1 else 0)) -
      frameScalarCurvature Rm *
        ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
          (if i = k then 1 else 0) * (if j = l then 1 else 0)) := by
  have hz₁ (i k l : Fin 3) : Rm i i k l = 0 :=
    Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.BianchiAux.eq_zero_of_eq_neg
      _ (hfirst i i k l)
  have hz₂ (i j k : Fin 3) : Rm i j k k = 0 :=
    Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.BianchiAux.eq_zero_of_eq_neg
      _ (hlast i j k k)
  have h10 (k l) := hfirst 1 0 k l
  have h20 (k l) := hfirst 2 0 k l
  have h21 (k l) := hfirst 2 1 k l
  have h10' (i j) := hlast i j 1 0
  have h20' (i j) := hlast i j 2 0
  have h21' (i j) := hlast i j 2 1
  have h0102 := hpair 0 2 0 1
  have h0112 := hpair 1 2 0 1
  have h0212 := hpair 1 2 0 2
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [frameRicci, frameScalarCurvature, Fin.sum_univ_succ,
      hz₁, hz₂, h10, h20, h21, h10', h20', h21', h0102, h0112, h0212] <;> ring

/-- The curvature-Ricci contraction in dimension three is a polynomial in Ricci. -/
theorem riemann_ricci_contraction_three (Rm : Fin 3 → Fin 3 → Fin 3 → Fin 3 → R)
    (hfirst : ∀ i j k l, Rm i j k l = -Rm j i k l)
    (hlast : ∀ i j k l, Rm i j k l = -Rm i j l k)
    (hpair : ∀ i j k l, Rm i j k l = Rm k l i j) (i j : Fin 3) :
    2 * (∑ k, ∑ l, Rm k i j l * frameRicci Rm k l) =
      (2 * (∑ k, ∑ l, frameRicci Rm k l ^ 2) - frameScalarCurvature Rm ^ 2) *
        (if i = j then 1 else 0) +
      3 * frameScalarCurvature Rm * frameRicci Rm i j -
      4 * ∑ k, frameRicci Rm i k * frameRicci Rm k j := by
  have h10 := frameRicci_symm Rm hfirst hlast hpair 1 0
  have h20 := frameRicci_symm Rm hfirst hlast hpair 2 0
  have h21 := frameRicci_symm Rm hfirst hlast hpair 2 1
  calc
    _ = ∑ k, ∑ l, (2 * Rm k i j l) * frameRicci Rm k l := by
      simp only [mul_sum]
      exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
    _ = ∑ k, ∑ l,
        (2 * (frameRicci Rm k l * (if i = j then 1 else 0) +
          frameRicci Rm i j * (if k = l then 1 else 0) -
          frameRicci Rm k j * (if i = l then 1 else 0) -
          frameRicci Rm i l * (if k = j then 1 else 0)) -
        frameScalarCurvature Rm *
          ((if k = l then 1 else 0) * (if i = j then 1 else 0) -
            (if k = j then 1 else 0) * (if i = l then 1 else 0))) * frameRicci Rm k l := by
      exact sum_congr rfl fun k _ => sum_congr rfl fun l _ =>
        congrArg (· * frameRicci Rm k l) (riemann_eq_ricci_three Rm hfirst hlast hpair k i j l)
    _ = _ := by
      fin_cases i <;> fin_cases j <;>
        simp [frameScalarCurvature, Fin.sum_univ_succ, h10, h20, h21] <;> ring

/-- The tracefree part of a symmetric three-by-three Ricci array. -/
noncomputable def tracefreeArray (Q : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  Q i j - (∑ k, Q k k) / 3 * (if i = j then 1 else 0)

/-- Algebraic form of the tracefree Ricci reaction in dimension three. -/
theorem tracefree_reaction_algebra (Q : Fin 3 → Fin 3 → ℝ)
    (hQ : ∀ i j, Q i j = Q j i) (i j : Fin 3) :
    ((4 / 3 : ℝ) * (∑ k, ∑ l, Q k l ^ 2) - (∑ k, Q k k) ^ 2) *
        (if i = j then 1 else 0) +
      (11 / 3 : ℝ) * (∑ k, Q k k) * Q i j - 6 * (∑ k, Q i k * Q k j) =
    -6 * (∑ k, tracefreeArray Q i k * tracefreeArray Q k j) -
      ((∑ k, Q k k) / 3) * tracefreeArray Q i j +
      (4 / 3 : ℝ) * (∑ k, ∑ l, tracefreeArray Q k l ^ 2) * (if i = j then 1 else 0) := by
  have h10 := hQ 1 0
  have h20 := hQ 2 0
  have h21 := hQ 2 1
  fin_cases i <;> fin_cases j <;>
    simp [tracefreeArray, Fin.sum_univ_succ, h10, h20, h21] <;> ring

/-- The tracefree part of the Ricci flow reaction. -/
noncomputable def tracefreeRicciReaction (Rm : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  2 * (∑ k, ∑ l, Rm k i j l * frameRicci Rm k l) -
    2 * (∑ k, frameRicci Rm i k * frameRicci Rm k j) -
    (2 / 3 : ℝ) * (∑ k, ∑ l, frameRicci Rm k l ^ 2) * (if i = j then 1 else 0) +
    (2 / 3 : ℝ) * frameScalarCurvature Rm * frameRicci Rm i j

theorem tracefreeRicciReaction_eq (Rm : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hfirst : ∀ i j k l, Rm i j k l = -Rm j i k l)
    (hlast : ∀ i j k l, Rm i j k l = -Rm i j l k)
    (hpair : ∀ i j k l, Rm i j k l = Rm k l i j) (i j : Fin 3) :
    tracefreeRicciReaction Rm i j =
      -6 * (∑ k, tracefreeArray (frameRicci Rm) i k * tracefreeArray (frameRicci Rm) k j) -
      frameScalarCurvature Rm / 3 * tracefreeArray (frameRicci Rm) i j +
      (4 / 3 : ℝ) * (∑ k, ∑ l, tracefreeArray (frameRicci Rm) k l ^ 2) *
        (if i = j then 1 else 0) := by
  have h1 := riemann_ricci_contraction_three Rm hfirst hlast hpair i j
  have h2 := tracefree_reaction_algebra (frameRicci Rm)
    (frameRicci_symm Rm hfirst hlast hpair) i j
  change _ = -6 * _ - frameScalarCurvature Rm / 3 * _ + _ at h2
  unfold tracefreeRicciReaction
  simp only [frameScalarCurvature] at h1 h2 ⊢
  linear_combination h1 + h2

/-- A componentwise Ricci bound controls all curvature components in dimension
three. The constant is deliberately inessential. -/
theorem abs_riemann_le_of_ricci_bound {n : ℕ} (hn : n = 3)
    (Rm : Fin n → Fin n → Fin n → Fin n → ℝ)
    (hfirst : ∀ i j k l, Rm i j k l = -Rm j i k l)
    (hlast : ∀ i j k l, Rm i j k l = -Rm i j l k)
    (hpair : ∀ i j k l, Rm i j k l = Rm k l i j)
    {C : ℝ} (hC : 0 ≤ C) (hRc : ∀ j k, |∑ i, Rm i j k i| ≤ C)
    (i j k l : Fin n) : |Rm i j k l| ≤ 6 * C := by
  subst n
  have hs : |frameScalarCurvature Rm| ≤ 3 * C := by
    calc
      _ ≤ ∑ j, |frameRicci Rm j j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin 3, C := sum_le_sum fun j _ => hRc j j
      _ = _ := by simp
  have h₁ := (abs_le.mp (hRc i l))
  have h₂ := (abs_le.mp (hRc j k))
  have h₃ := (abs_le.mp (hRc i k))
  have h₄ := (abs_le.mp (hRc j l))
  change -C ≤ frameRicci Rm i l ∧ frameRicci Rm i l ≤ C at h₁
  change -C ≤ frameRicci Rm j k ∧ frameRicci Rm j k ≤ C at h₂
  change -C ≤ frameRicci Rm i k ∧ frameRicci Rm i k ≤ C at h₃
  change -C ≤ frameRicci Rm j l ∧ frameRicci Rm j l ≤ C at h₄
  have hS := abs_le.mp hs
  have hR := riemann_eq_ricci_three Rm hfirst hlast hpair i j k l
  rw [abs_le]
  split_ifs at hR <;> norm_num at hR <;> constructor <;> linarith

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
