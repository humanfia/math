import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.TensorNorms
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.Prolongation

/-! Coordinate coefficient criteria and finite contraction formulas for tensor norms. -/

open Finset
open scoped ContDiff

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

namespace TensorNorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Smoothness of the finitely many basis coefficients suffices for a smooth contraction. -/
theorem pair_contDiffOn_basis {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s : Set X} {n : ℕ} (b : Module.Basis (Fin n) ℝ E)
    (G : X → E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x (b i) (b j)) s)
    (hdet : ∀ x ∈ s, (Matrix.of fun i j => G x (b i) (b j)).det ≠ 0)
    (k : ℕ) (A B : X → Covariant (E := E) k)
    (hA : ∀ v : Fin k → Fin n, ContDiffOn ℝ ∞ (fun x => A x (fun i => b (v i))) s)
    (hB : ∀ v : Fin k → Fin n, ContDiffOn ℝ ∞ (fun x => B x (fun i => b (v i))) s) :
    ContDiffOn ℝ ∞ (fun x => pair b (G x) k (A x) (B x)) s := by
  induction k with
  | zero =>
    have he : (fun i : Fin 0 => b (Fin.elim0 i)) = Fin.elim0 := Subsingleton.elim _ _
    simpa only [pair_zero, he] using (hA Fin.elim0).mul (hB Fin.elim0)
  | succ k ih =>
    simp only [pair_succ, traceForm]
    apply ContDiffOn.sum
    intro i _
    apply ContDiffOn.sum
    intro j _
    apply (invMat_contDiffOn hG hdet i j).mul
    apply ih
    · intro v
      have he : (fun r : Fin (k + 1) => b ((Fin.cons i v : Fin (k + 1) → Fin n) r)) = Fin.cons (b i) (fun r => b (v r)) := by
        ext r; cases r using Fin.cases <;> rfl
      simpa only [MultilinearMap.curryLeft_apply, he] using hA (Fin.cons i v)
    · intro v
      have he : (fun r : Fin (k + 1) => b ((Fin.cons j v : Fin (k + 1) → Fin n) r)) = Fin.cons (b j) (fun r => b (v r)) := by
        ext r; cases r using Fin.cases <;> rfl
      simpa only [MultilinearMap.curryLeft_apply, he] using hB (Fin.cons j v)

/-- A two-tensor contraction is the matrix-connection bundle pairing. -/
lemma pair_two_eq_bundlePair {n : ℕ} (b : Module.Basis (Fin n) ℝ E)
    (G : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (A B : Covariant (E := E) 2) :
    pair b G 2 A B = bundlePair
      (prolongedMetric (fun i j => (Matrix.of fun a c => G (b a) (b c))⁻¹ i j)
        (fun i j => (Matrix.of fun a c => G (b a) (b c))⁻¹ i j))
      (fun p : Fin n × Fin n => A ![b p.1, b p.2])
      (fun p : Fin n × Fin n => B ![b p.1, b p.2]) := by
  simp only [pair_succ, pair_zero, traceForm, LinearMap.compl₁₂_apply,
    MultilinearMap.curryLeft_apply, bundlePair, prolongedMetric, Fintype.sum_prod_type,
    Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro c _
  have he : Fin.cons (b i) (Fin.cons (b a) Fin.elim0) = ![b i, b a] := by ext r; fin_cases r <;> rfl
  have hf : Fin.cons (b j) (Fin.cons (b c) Fin.elim0) = ![b j, b c] := by ext r; fin_cases r <;> rfl
  rw [he, hf]
  ring

/-- The analogous identity for three covariant slots. -/
lemma pair_three_eq_bundlePair {n : ℕ} (b : Module.Basis (Fin n) ℝ E)
    (G : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (A B : Covariant (E := E) 3) :
    pair b G 3 A B = bundlePair
      (prolongedMetric (fun i j => (Matrix.of fun a c => G (b a) (b c))⁻¹ i j)
        (prolongedMetric (fun i j => (Matrix.of fun a c => G (b a) (b c))⁻¹ i j)
          (fun i j => (Matrix.of fun a c => G (b a) (b c))⁻¹ i j)))
      (fun p : Fin n × (Fin n × Fin n) => A ![b p.1, b p.2.1, b p.2.2])
      (fun p : Fin n × (Fin n × Fin n) => B ![b p.1, b p.2.1, b p.2.2]) := by
  rw [pair_succ]
  simp only [traceForm, LinearMap.compl₁₂_apply, pair_two_eq_bundlePair,
    bundlePair, prolongedMetric, Fintype.sum_prod_type, Finset.mul_sum,
    MultilinearMap.curryLeft_apply]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro e _
  have he : Fin.cons (b i) ![b a, b c] = ![b i, b a, b c] := by ext r; fin_cases r <;> rfl
  have hf : Fin.cons (b j) ![b d, b e] = ![b j, b d, b e] := by ext r; fin_cases r <;> rfl
  rw [he, hf]
  ring

end TensorNorm
end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
