import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__PIC__adapted_frame_model
import Submission.Obl.SphereFlow__PIC__null_inplane_sum
import Submission.Obl.SphereFlow__PIC__null_mixed_sum
import Submission.Obl.SphereFlow__PIC__null_second_variation
import Submission.Obl.SphereFlow__PIC__complement_trace_inequality
import Submission.Obl.SphereFlow__PIC__quadratic_null_condition.Algebra

set_option linter.unusedVariables false

namespace Submission.Obl.SphereFlow__PIC__quadratic_null_condition.Assembly

abbrev Tensor (n : ℕ) := Fin n → Fin n → Fin n → Fin n → ℝ

def algebraic {n : ℕ} (R : Tensor n) : Prop :=
  ((∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = R k l i j) ∧ ∀ i j k l, R i j k l + R j k i l + R k i j l = 0)

def isotropic {n : ℕ} (R : Tensor n) (e : Fin 4 → Fin n → ℝ) : ℝ :=
  ((∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 2 j * e 0 k * e 2 l) + (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 3 j * e 0 k * e 3 l) + (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 1 i * e 2 j * e 1 k * e 2 l) + (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 1 i * e 3 j * e 1 k * e 3 l) - 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 1 j * e 2 k * e 3 l))

def coordinateIso {n : ℕ} (hn : 4 ≤ n) (R : Tensor n) : ℝ :=
  let r : Fin 4 → Fin n := Fin.castLE hn
  (R (r 0) (r 2) (r 0) (r 2) + R (r 0) (r 3) (r 0) (r 3) + R (r 1) (r 2) (r 1) (r 2) + R (r 1) (r 3) (r 1) (r 3) - 2 * R (r 0) (r 1) (r 2) (r 3))

def quadratic {n : ℕ} (R : Tensor n) : Tensor n :=
  (fun i j k l => ∑ p, ∑ q, (R i j p q * R k l p q + 2 * R i p k q * R j p l q - 2 * R i p l q * R j p k q))

def residual {n : ℕ} (hn : 4 ≤ n) (R : Tensor n) (p q : Fin n) : ℝ :=
  let r : Fin 4 → Fin n := Fin.castLE hn
  (R (r 0) p (r 0) q + R (r 1) p (r 1) q) * (R (r 2) p (r 2) q + R (r 3) p (r 3) q) - R (r 0) (r 1) p q * R (r 2) (r 3) p q - (R (r 0) p (r 2) q + R (r 1) p (r 3) q) * (R (r 2) p (r 0) q + R (r 3) p (r 1) q) - (R (r 0) p (r 3) q - R (r 1) p (r 2) q) * (R (r 3) p (r 0) q - R (r 2) p (r 1) q)

def innerIndices (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun p : Fin n => p.val < 4)

def outerIndices (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun p : Fin n => 4 ≤ p.val)

def inplaneSum {n : ℕ} (hn : 4 ≤ n) (R : Tensor n) : ℝ :=
  ∑ p ∈ innerIndices n, ∑ q ∈ innerIndices n, residual hn R p q

def mixedSum {n : ℕ} (hn : 4 ≤ n) (R : Tensor n) : ℝ :=
  ∑ p ∈ innerIndices n, ∑ q ∈ outerIndices n, (residual hn R p q + residual hn R q p)

def complementSum {n : ℕ} (hn : 4 ≤ n) (R : Tensor n) : ℝ :=
  ∑ p ∈ outerIndices n, ∑ q ∈ outerIndices n, residual hn R p q

def secondForm {n : ℕ} (hn : 4 ≤ n) (R : Tensor n) (w : Fin 4 → Fin n → ℝ) : ℝ :=
  let r : Fin 4 → Fin n := Fin.castLE hn
  ∑ p ∈ outerIndices n, ∑ q ∈ outerIndices n, ((R (r 2) p (r 2) q + R (r 3) p (r 3) q) * (w 0 p * w 0 q + w 1 p * w 1 q) + (R (r 0) p (r 0) q + R (r 1) p (r 1) q) * (w 2 p * w 2 q + w 3 p * w 3 q) - 2 * (R (r 2) p (r 0) q + R (r 3) p (r 1) q) * (w 0 p * w 2 q + w 1 p * w 3 q) - 2 * (R (r 3) p (r 0) q - R (r 2) p (r 1) q) * (w 0 p * w 3 q - w 1 p * w 2 q) - 2 * R (r 2) (r 3) p q * w 0 p * w 1 q - 2 * R (r 0) (r 1) p q * w 2 p * w 3 q)

lemma sum_partition {n : ℕ} (f : Fin n → ℝ) :
    (∑ p, f p) = (∑ p ∈ innerIndices n, f p) + (∑ p ∈ outerIndices n, f p) := by
  simpa only [innerIndices, outerIndices, not_lt] using
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin n => p.val < 4) f).symm

lemma double_sum_partition {n : ℕ} (f : Fin n → Fin n → ℝ) :
    (∑ p, ∑ q, f p q) =
      (∑ p ∈ innerIndices n, ∑ q ∈ innerIndices n, f p q) +
      (∑ p ∈ innerIndices n, ∑ q ∈ outerIndices n, (f p q + f q p)) +
      (∑ p ∈ outerIndices n, ∑ q ∈ outerIndices n, f p q) := by
  have hsplit : (∑ p, ∑ q, f p q) =
      (∑ p ∈ innerIndices n,
        ((∑ q ∈ innerIndices n, f p q) + (∑ q ∈ outerIndices n, f p q))) +
      (∑ p ∈ outerIndices n,
        ((∑ q ∈ innerIndices n, f p q) + (∑ q ∈ outerIndices n, f p q))) := by
    rw [sum_partition]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro p hp <;> exact sum_partition (f p)
  have hswap : (∑ p ∈ outerIndices n, ∑ q ∈ innerIndices n, f p q) =
      ∑ p ∈ innerIndices n, ∑ q ∈ outerIndices n, f q p := Finset.sum_comm
  rw [hsplit]
  simp only [Finset.sum_add_distrib]
  rw [hswap]
  ring

end Submission.Obl.SphereFlow__PIC__quadratic_null_condition.Assembly

open Submission.Obl.SphereFlow__PIC__quadratic_null_condition.Assembly

theorem Submission.SphereFlow.PIC.quadratic_null_condition : ∀ n : ℕ, 4 ≤ n → ∀ R : Fin n → Fin n → Fin n → Fin n → ℝ, ((∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = R k l i j) ∧ ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) → (∀ e : Fin 4 → Fin n → ℝ, (∀ c d, ∑ i, e c i * e d i = if c = d then 1 else 0) → 0 ≤ ((∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 2 j * e 0 k * e 2 l) + (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 3 j * e 0 k * e 3 l) + (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 1 i * e 2 j * e 1 k * e 2 l) + (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 1 i * e 3 j * e 1 k * e 3 l) - 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 1 j * e 2 k * e 3 l))) → ∀ e : Fin 4 → Fin n → ℝ, (∀ c d, ∑ i, e c i * e d i = if c = d then 1 else 0) → ((∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 2 j * e 0 k * e 2 l) + (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 3 j * e 0 k * e 3 l) + (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 1 i * e 2 j * e 1 k * e 2 l) + (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 1 i * e 3 j * e 1 k * e 3 l) - 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 1 j * e 2 k * e 3 l)) = 0 → 0 ≤ ((∑ i, ∑ j, ∑ k, ∑ l, (fun i j k l => ∑ p, ∑ q, (R i j p q * R k l p q + 2 * R i p k q * R j p l q - 2 * R i p l q * R j p k q)) i j k l * e 0 i * e 2 j * e 0 k * e 2 l) + (∑ i, ∑ j, ∑ k, ∑ l, (fun i j k l => ∑ p, ∑ q, (R i j p q * R k l p q + 2 * R i p k q * R j p l q - 2 * R i p l q * R j p k q)) i j k l * e 0 i * e 3 j * e 0 k * e 3 l) + (∑ i, ∑ j, ∑ k, ∑ l, (fun i j k l => ∑ p, ∑ q, (R i j p q * R k l p q + 2 * R i p k q * R j p l q - 2 * R i p l q * R j p k q)) i j k l * e 1 i * e 2 j * e 1 k * e 2 l) + (∑ i, ∑ j, ∑ k, ∑ l, (fun i j k l => ∑ p, ∑ q, (R i j p q * R k l p q + 2 * R i p k q * R j p l q - 2 * R i p l q * R j p k q)) i j k l * e 1 i * e 3 j * e 1 k * e 3 l) - 2 * (∑ i, ∑ j, ∑ k, ∑ l, (fun i j k l => ∑ p, ∑ q, (R i j p q * R k l p q + 2 * R i p k q * R j p l q - 2 * R i p l q * R j p k q)) i j k l * e 0 i * e 1 j * e 2 k * e 3 l)) := by
  intro n hn R hR hPIC e he hnull
  obtain ⟨S, hS, hSPIC, hI, hQ⟩ :=
    Submission.SphereFlow.PIC.adapted_frame_model n hn R hR hPIC e he
  have hSnull : coordinateIso hn S = 0 := hI.trans hnull
  have hhead : inplaneSum hn S = 0 :=
    Submission.SphereFlow.PIC.null_inplane_sum n hn S hS hSPIC hSnull
  have hmixed : mixedSum hn S = 0 :=
    Submission.SphereFlow.PIC.null_mixed_sum n hn S hS hSPIC hSnull
  have hsecond : ∀ w : Fin 4 → Fin n → ℝ, 0 ≤ secondForm hn S w :=
    Submission.SphereFlow.PIC.null_second_variation n hn S hS hSPIC hSnull
  have htail : 0 ≤ complementSum hn S :=
    Submission.SphereFlow.PIC.complement_trace_inequality n hn S hS hsecond
  have htotal : 0 ≤ ∑ p, ∑ q, residual hn S p q := by
    rw [double_sum_partition]
    change 0 ≤ inplaneSum hn S + mixedSum hn S + complementSum hn S
    rw [hhead, hmixed]
    simpa only [zero_add] using htail
  have hnonneg : 0 ≤ coordinateIso hn (quadratic S) :=
    Submission.Obl.SphereFlow__PIC__quadratic_null_condition.quadratic_isotropic_nonneg_of_remainder
      hS (Fin.castLE hn 0) (Fin.castLE hn 1) (Fin.castLE hn 2) (Fin.castLE hn 3) htotal
  change coordinateIso hn (quadratic S) = isotropic (quadratic R) e at hQ
  change 0 ≤ isotropic (quadratic R) e
  rw [← hQ]
  exact hnonneg
