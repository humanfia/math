import Mathlib
import Submission.Lib.HS304SphereWittInputs
import Submission.Lib.HS304Averaging

set_option autoImplicit false

namespace Submission.Obl.hs304_sphere_semialgebraic_approximation

open Submission.Lib.HS304SphereWittInputs Submission.Lib.HS304LocalInterfaces
open Submission.Lib.HS304Averaging

noncomputable section

/-- Polynomial equalities are finite Boolean combinations of strict inequalities. -/
theorem polynomialSet_eq {ι : Type} (p q : MvPolynomial ι ℝ) :
    PolynomialSet ι {x | MvPolynomial.eval x p = MvPolynomial.eval x q} := by
  have h := (PolynomialSet.union (PolynomialSet.positive (p - q))
    (PolynomialSet.positive (q - p))).compl
  convert h using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_union, map_sub]
  constructor
  · intro hx
    simp [hx]
  · intro hx
    push Not at hx
    linarith

theorem polynomialSet_nonneg {ι : Type} (p : MvPolynomial ι ℝ) :
    PolynomialSet ι {x | 0 ≤ MvPolynomial.eval x p} := by
  convert (PolynomialSet.positive (-p)).compl using 1
  ext x
  simp

theorem polynomialSet_univ (ι : Type) : PolynomialSet ι Set.univ := by
  simpa using polynomialSet_eq (0 : MvPolynomial ι ℝ) 0

/-- A finite family of polynomial conditions remains a polynomial condition. -/
theorem polynomialSet_forall {ι κ : Type} [Fintype κ] (P : κ → (ι → ℝ) → Prop)
    (hP : ∀ i, PolynomialSet ι {x | P i x}) :
    PolynomialSet ι {x | ∀ i, P i x} := by
  classical
  have hs (s : Finset κ) : PolynomialSet ι {x | ∀ i ∈ s, P i x} := by
    induction s using Finset.induction_on with
    | empty => simpa using polynomialSet_univ ι
    | @insert i s hi ih =>
      convert PolynomialSet.inter (hP i) ih using 1
      ext x
      simp
  simpa using hs Finset.univ

/-- Squared coordinates and their signs determine radial normalization. -/
theorem coordinate_normalization {a b r : ℝ} (hr : 0 < r)
    (hsq : a ^ 2 * r ^ 2 = b ^ 2) (hsgn : 0 ≤ a * b) : a * r = b := by
  have hs : (a * r) ^ 2 = b ^ 2 := by nlinarith [hsq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
  · exact h
  · have hprod : 0 ≤ (a * b) * r := mul_nonneg hsgn hr.le
    nlinarith [sq_nonneg (a * r)]

/-- An explicit description of the graph of a radially normalized polynomial map. -/
def normalizedGraphCondition {d : ℕ}
    (p : Fin (d + 1) → MvPolynomial (Fin (d + 1)) ℝ)
    (x : (Fin (d + 1) ⊕ Fin (d + 1)) → ℝ) : Prop :=
  (∑ i, (x (Sum.inl i)) ^ 2) = 1 ∧
    ∀ i, (x (Sum.inr i)) ^ 2 *
        (∑ j, (MvPolynomial.eval (fun k => x (Sum.inl k)) (p j)) ^ 2) =
        (MvPolynomial.eval (fun k => x (Sum.inl k)) (p i)) ^ 2 ∧
      0 ≤ x (Sum.inr i) * MvPolynomial.eval (fun k => x (Sum.inl k)) (p i)

theorem polynomialSet_normalizedGraphCondition {d : ℕ}
    (p : Fin (d + 1) → MvPolynomial (Fin (d + 1)) ℝ) :
    PolynomialSet (Fin (d + 1) ⊕ Fin (d + 1)) {x | normalizedGraphCondition p x} := by
  let q (i : Fin (d + 1)) : MvPolynomial (Fin (d + 1) ⊕ Fin (d + 1)) ℝ :=
    MvPolynomial.rename Sum.inl (p i)
  have hq (x : (Fin (d + 1) ⊕ Fin (d + 1)) → ℝ) (i : Fin (d + 1)) :
      MvPolynomial.eval x (q i) = MvPolynomial.eval (fun k => x (Sum.inl k)) (p i) := by
    simp [q, MvPolynomial.eval_rename, Function.comp_def]
  have hs := polynomialSet_eq
    (∑ i : Fin (d + 1), (MvPolynomial.X (Sum.inl i) :
      MvPolynomial (Fin (d + 1) ⊕ Fin (d + 1)) ℝ) ^ 2) 1
  have ht (i : Fin (d + 1)) := PolynomialSet.inter
    (polynomialSet_eq ((MvPolynomial.X (Sum.inr i)) ^ 2 * ∑ j, q j ^ 2) (q i ^ 2))
    (polynomialSet_nonneg (MvPolynomial.X (Sum.inr i) * q i))
  have hu := polynomialSet_forall _ ht
  convert PolynomialSet.inter hs hu using 1
  ext x
  simp [normalizedGraphCondition, hq, Set.inter_def]
  intro _
  rfl

/-- The actual ambient-coordinate graph of a normalized polynomial map is a PolynomialSet. -/
theorem normalizeMap_polynomialSet_graph {d : ℕ}
    (p : Fin (d + 1) → MvPolynomial (Fin (d + 1)) ℝ)
    (v : C(Sphere d, EuclideanSpace ℝ (Fin (d + 1))))
    (hpoly : ∀ (y : Sphere d) i, (v y) i = MvPolynomial.eval (fun j => y.val j) (p i))
    (hv : ∀ y, v y ≠ 0) :
    PolynomialSet (Fin (d + 1) ⊕ Fin (d + 1))
      {x | ∃ y : Sphere d, (∀ i, x (Sum.inl i) = y.val i) ∧
        ∀ i, x (Sum.inr i) = (normalizeMap v hv y).val i} := by
  convert polynomialSet_normalizedGraphCondition p using 1
  ext x
  constructor
  · rintro ⟨y, hin, hout⟩
    have hn : ‖y.val‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
    have heval (i : Fin (d + 1)) :
        MvPolynomial.eval (fun k => x (Sum.inl k)) (p i) = (v y) i := by
      rw [hpoly y i]
      exact congrArg (fun z : Fin (d + 1) → ℝ => MvPolynomial.eval z (p i)) (funext hin)
    have hsum : (∑ j, (MvPolynomial.eval (fun k => x (Sum.inl k)) (p j)) ^ 2) =
        ‖v y‖ ^ 2 := by
      simp_rw [heval]
      exact (EuclideanSpace.real_norm_sq_eq _).symm
    refine ⟨?_, ?_⟩
    · simp_rw [hin]
      rw [← EuclideanSpace.real_norm_sq_eq, hn]
      norm_num
    · intro i
      rw [hout i, heval, hsum]
      change (‖v y‖⁻¹ * (v y) i) ^ 2 * ‖v y‖ ^ 2 = (v y) i ^ 2 ∧
        0 ≤ (‖v y‖⁻¹ * (v y) i) * (v y) i
      constructor
      · field_simp [norm_ne_zero_iff.mpr (hv y)]
      · have : 0 ≤ ‖v y‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
        nlinarith [mul_nonneg this (sq_nonneg ((v y) i))]
  · intro hx
    let yval : EuclideanSpace ℝ (Fin (d + 1)) := WithLp.toLp 2 (fun i => x (Sum.inl i))
    have hn : ‖yval‖ = 1 := by
      have hh : ‖yval‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        exact hx.1
      nlinarith [norm_nonneg yval]
    let y : Sphere d := ⟨yval, mem_sphere_zero_iff_norm.mpr hn⟩
    refine ⟨y, fun i => rfl, ?_⟩
    have heval (i : Fin (d + 1)) :
        MvPolynomial.eval (fun k => x (Sum.inl k)) (p i) = (v y) i :=
      (hpoly y i).symm
    have hsum : (∑ j, (MvPolynomial.eval (fun k => x (Sum.inl k)) (p j)) ^ 2) =
        ‖v y‖ ^ 2 := by
      simp_rw [heval]
      exact (EuclideanSpace.real_norm_sq_eq _).symm
    intro i
    have hi := hx.2 i
    rw [heval, hsum] at hi
    have hc := coordinate_normalization (norm_pos_iff.mpr (hv y)) hi.1 hi.2
    change x (Sum.inr i) = ‖v y‖⁻¹ * (v y) i
    rw [← hc]
    field_simp [norm_ne_zero_iff.mpr (hv y)]

end

end Submission.Obl.hs304_sphere_semialgebraic_approximation
