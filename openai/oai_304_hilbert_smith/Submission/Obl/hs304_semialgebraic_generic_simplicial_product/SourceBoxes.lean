import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.RelativePolynomialFamilies

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

open Set
open Submission.Lib.HS304SphereWittInputs
open Submission.Obl.hs304_semialgebraic_sphere_duality

/-- A fixed compact source box, also in dimension zero. -/
def sourceBox (n : ℕ) (M : ℝ) : Set (Fin n → ℝ) :=
  Icc (fun _ => -M) (fun _ => M)

theorem isCompact_sourceBox (n : ℕ) (M : ℝ) : IsCompact (sourceBox n M) := isCompact_Icc

theorem polynomialSet_sourceBox (n : ℕ) (M : ℝ) : PolynomialSet (Fin n) (sourceBox n M) := by
  have hlo : PolynomialSet (Fin n) {x : Fin n → ℝ | ∀ i, -M ≤ x i} := by
    apply PolynomialSets.all (fun i : Fin n => {x : Fin n → ℝ | -M ≤ x i})
    intro i
    convert PolynomialSets.nonnegative (MvPolynomial.X i + MvPolynomial.C M) using 1
    ext x
    simp only [mem_ofPred_eq, map_add, MvPolynomial.eval_X, MvPolynomial.eval_C]
    constructor <;> intro h <;> linarith
  have hhi : PolynomialSet (Fin n) {x : Fin n → ℝ | ∀ i, x i ≤ M} := by
    apply PolynomialSets.all (fun i : Fin n => {x : Fin n → ℝ | x i ≤ M})
    intro i
    convert PolynomialSets.nonnegative (MvPolynomial.C M - MvPolynomial.X i) using 1
    ext x
    simp only [mem_ofPred_eq, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
    exact sub_nonneg.symm
  exact hlo.inter hhi

/-- Compact sources lie in a positive box with strict coordinate margins. -/
theorem exists_positive_sourceBox_of_isCompact {n : ℕ}
    (C : Set (Fin n → ℝ)) (hC : IsCompact C) :
    ∃ M : ℝ, 0 < M ∧ C ⊆ sourceBox n M ∧
      ∀ x ∈ C, ∀ i, -M < x i ∧ x i < M := by
  obtain ⟨M, hM, hCM⟩ := hC.isBounded.subset_ball_lt 0 (0 : Fin n → ℝ)
  have hcoords (x : Fin n → ℝ) (hx : x ∈ C) (i : Fin n) : -M < x i ∧ x i < M := by
    have hnorm : ‖x‖ < M := by simpa only [Metric.mem_ball, dist_zero_right] using hCM hx
    have hi : ‖x i‖ < M := (norm_le_pi_norm x i).trans_lt hnorm
    exact abs_lt.mp (by simpa only [Real.norm_eq_abs] using hi)
  refine ⟨M, hM, ?_, hcoords⟩
  intro x hx
  exact ⟨fun i => (hcoords x hx i).1.le, fun i => (hcoords x hx i).2.le⟩

theorem sourceBox_tail {n : ℕ} {M : ℝ} {x : Fin (n + 1) → ℝ}
    (hx : x ∈ sourceBox (n + 1) M) : Fin.tail x ∈ sourceBox n M :=
  ⟨fun i => hx.1 i.succ, fun i => hx.2 i.succ⟩

theorem sourceBox_split {n : ℕ} (M : ℝ) (x : Fin (n + 1) → ℝ) :
    x ∈ sourceBox (n + 1) M ↔ Fin.tail x ∈ sourceBox n M ∧ x 0 ∈ Icc (-M) M := by
  constructor
  · intro hx
    exact ⟨sourceBox_tail hx, hx.1 0, hx.2 0⟩
  · rintro ⟨htail, hzero⟩
    exact ⟨fun i => Fin.cases hzero.1 (fun j => htail.1 j) i,
      fun i => Fin.cases hzero.2 (fun j => htail.2 j) i⟩

end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
