import Mathlib

open scoped BigOperators

namespace Submission.Obl.SphereFlow__PIC2__shifted_cone_step

abbrev Tensor (n : ℕ) := Fin n → Fin n → Fin n → Fin n → ℝ

variable {n : ℕ}

def Alg (R : Tensor n) : Prop :=
  (∀ i j k l, R i j k l = -R j i k l) ∧
  (∀ i j k l, R i j k l = R k l i j) ∧
  ∀ i j k l, R i j k l + R j k i l + R k i j l = 0

noncomputable def round (n : ℕ) : Tensor n := fun i j k l =>
  (if i = k then 1 else 0) * (if j = l then 1 else 0) -
  (if i = l then 1 else 0) * (if j = k then 1 else 0)

noncomputable def scal (R : Tensor n) : ℝ := ∑ i, ∑ j, R i j i j

noncomputable def Q (R : Tensor n) : Tensor n := fun i j k l =>
  ∑ p, ∑ q, (R i j p q * R k l p q +
    2 * R i p k q * R j p l q - 2 * R i p l q * R j p k q)

lemma Alg.zero : Alg (0 : Tensor n) := by
  simp [Alg]

lemma Alg.add {R S : Tensor n} (hR : Alg R) (hS : Alg S) : Alg (R + S) := by
  rcases hR with ⟨hR₁, hR₂, hR₃⟩
  rcases hS with ⟨hS₁, hS₂, hS₃⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i j k l
    change R i j k l + S i j k l = -(R j i k l + S j i k l)
    rw [hR₁ i j k l, hS₁ i j k l]
    ring
  · intro i j k l
    change R i j k l + S i j k l = R k l i j + S k l i j
    rw [hR₂ i j k l, hS₂ i j k l]
  · intro i j k l
    change (R i j k l + S i j k l) + (R j k i l + S j k i l) +
      (R k i j l + S k i j l) = 0
    linarith [hR₃ i j k l, hS₃ i j k l]

lemma Alg.smul {R : Tensor n} (hR : Alg R) (a : ℝ) : Alg (a • R) := by
  rcases hR with ⟨hR₁, hR₂, hR₃⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i j k l
    change a * R i j k l = -(a * R j i k l)
    rw [hR₁ i j k l]
    ring
  · intro i j k l
    change a * R i j k l = a * R k l i j
    rw [hR₂ i j k l]
  · intro i j k l
    change a * R i j k l + a * R j k i l + a * R k i j l = 0
    rw [← mul_add, ← mul_add, hR₃ i j k l, mul_zero]

lemma Alg.neg {R : Tensor n} (hR : Alg R) : Alg (-R) := by
  simpa using hR.smul (-1)

lemma Alg.sub {R S : Tensor n} (hR : Alg R) (hS : Alg S) : Alg (R - S) := by
  simpa [sub_eq_add_neg] using hR.add hS.neg

def algSpace (n : ℕ) : Submodule ℝ (Tensor n) where
  carrier := {R | Alg R}
  zero_mem' := Alg.zero
  add_mem' := Alg.add
  smul_mem' := fun a _ h => h.smul a

lemma alg_round : Alg (round n) := by
  have hd (i j : Fin n) : (if i = j then (1 : ℝ) else 0) =
      (if j = i then 1 else 0) := by simp [eq_comm]
  refine ⟨?_, ?_, ?_⟩
  · intro i j k l
    simp only [round]
    ring
  · intro i j k l
    simp only [round]
    rw [hd k i, hd l j, hd k j, hd l i]
    ring
  · intro i j k l
    simp only [round]
    rw [hd j i, hd k i, hd k j]
    ring

lemma Q_zero : Q (0 : Tensor n) = 0 := by
  ext i j k l
  simp [Q]

lemma Q_smul (r : ℝ) (R : Tensor n) : Q (r • R) = r ^ 2 • Q R := by
  ext i j k l
  simp only [Q, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring

noncomputable def contraction (R : Tensor n) (i j k l : Fin n) : ℝ :=
  ∑ p, ∑ q, R i p k q * R j p l q

lemma contraction_flip (R : Tensor n) (i j k l : Fin n) :
    contraction R i j k l = contraction R j i l k := by
  simp only [contraction, mul_comm]

lemma contraction_pair {R : Tensor n} (hR : Alg R) (i j k l : Fin n) :
    contraction R i j k l = contraction R k l i j := by
  unfold contraction
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  rw [hR.2.1 i q k p, hR.2.1 j q l p]

lemma Alg.rewrite_first {R : Tensor n} (hR : Alg R) (i j p q : Fin n) :
    R i j p q = R i p j q - R j p i q := by
  have := hR.2.2 i j p q
  rw [hR.1 p i j q] at this
  linarith

lemma Q_eq_contraction {R : Tensor n} (hR : Alg R) (i j k l : Fin n) :
    Q R i j k l = 2 * (contraction R i k j l - contraction R i l j k +
      contraction R i j k l - contraction R i j l k) := by
  have hsq : (∑ p, ∑ q, R i j p q * R k l p q) =
      2 * (contraction R i k j l - contraction R i l j k) := by
    have h : (∑ p, ∑ q, R i j p q * R k l p q) =
        contraction R i k j l - contraction R i l j k -
          contraction R j k i l + contraction R j l i k := by
      simp only [contraction, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro q _
      rw [hR.rewrite_first i j p q, hR.rewrite_first k l p q]
      ring
    rw [h, contraction_pair hR j k i l, contraction_pair hR j l i k]
    ring
  simp only [Q, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    mul_assoc, ← Finset.mul_sum]
  change (∑ p, ∑ q, R i j p q * R k l p q) +
    2 * contraction R i j k l - 2 * contraction R i j l k = _
  rw [hsq]
  ring

lemma Alg.Q {R : Tensor n} (hR : Alg R) : Alg (Q R) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j k l
    simp only [Q_eq_contraction hR]
    rw [contraction_pair hR j k i l, contraction_pair hR j l i k,
      contraction_flip R j i k l, contraction_flip R j i l k]
    ring
  · intro i j k l
    simp only [Q_eq_contraction hR]
    rw [contraction_flip R k i l j, contraction_flip R k j l i,
      contraction_pair hR k l i j, contraction_pair hR k l j i,
      contraction_flip R j i k l, contraction_pair hR j k i l]
  · intro i j k l
    simp only [Q_eq_contraction hR]
    rw [contraction_flip R j i k l, contraction_pair hR j l k i,
      contraction_pair hR j k i l, contraction_flip R j k l i,
      contraction_pair hR k l i j, contraction_flip R k i l j]
    ring

lemma contDiff_Q : ContDiff ℝ 1 (Q : Tensor n → Tensor n) := by
  unfold Q
  fun_prop

lemma scal_smul (r : ℝ) (R : Tensor n) : scal (r • R) = r * scal R := by
  simp [scal, Finset.mul_sum]

noncomputable def scalLinear (n : ℕ) : Tensor n →ₗ[ℝ] ℝ where
  toFun := scal
  map_add' := by intro R S; simp [scal, Finset.sum_add_distrib]
  map_smul' := by intro r R; exact scal_smul r R

noncomputable def scalCLM (n : ℕ) : Tensor n →L[ℝ] ℝ :=
  (scalLinear n).toContinuousLinearMap

lemma scalCLM_apply (R : Tensor n) : scalCLM n R = scal R := rfl

end Submission.Obl.SphereFlow__PIC2__shifted_cone_step
