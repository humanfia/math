import Submission.Obl.SphereFlow__PIC__complement_trace_inequality.Blocks
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# Nonnegativity of the complement contraction

Restrict the tensor to the finite complement of the distinguished four-plane.
Pair symmetry and skew symmetry give the block symmetries needed by the trace
inequality, and extending vectors by zero transfers the quadratic-form hypothesis.
-/

theorem Submission.SphereFlow.PIC.complement_trace_inequality : ∀ (n : ℕ) (hn : 4 ≤ n) (R : Fin n → Fin n → Fin n → Fin n → ℝ), ((∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = R k l i j) ∧ ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) → (∀ w : Fin 4 → Fin n → ℝ, 0 ≤ (∑ p ∈ (Finset.univ.filter (fun p : Fin n => 4 ≤ p.val)), ∑ q ∈ (Finset.univ.filter (fun p : Fin n => 4 ≤ p.val)), ((R (Fin.castLE hn 2) p (Fin.castLE hn 2) q + R (Fin.castLE hn 3) p (Fin.castLE hn 3) q) * (w 0 p * w 0 q + w 1 p * w 1 q) + (R (Fin.castLE hn 0) p (Fin.castLE hn 0) q + R (Fin.castLE hn 1) p (Fin.castLE hn 1) q) * (w 2 p * w 2 q + w 3 p * w 3 q) - 2 * (R (Fin.castLE hn 2) p (Fin.castLE hn 0) q + R (Fin.castLE hn 3) p (Fin.castLE hn 1) q) * (w 0 p * w 2 q + w 1 p * w 3 q) - 2 * (R (Fin.castLE hn 3) p (Fin.castLE hn 0) q - R (Fin.castLE hn 2) p (Fin.castLE hn 1) q) * (w 0 p * w 3 q - w 1 p * w 2 q) - 2 * R (Fin.castLE hn 2) (Fin.castLE hn 3) p q * w 0 p * w 1 q - 2 * R (Fin.castLE hn 0) (Fin.castLE hn 1) p q * w 2 p * w 3 q))) → 0 ≤ (∑ p ∈ (Finset.univ.filter (fun p : Fin n => 4 ≤ p.val)), ∑ q ∈ (Finset.univ.filter (fun p : Fin n => 4 ≤ p.val)), ((R (Fin.castLE hn 0) p (Fin.castLE hn 0) q + R (Fin.castLE hn 1) p (Fin.castLE hn 1) q) * (R (Fin.castLE hn 2) p (Fin.castLE hn 2) q + R (Fin.castLE hn 3) p (Fin.castLE hn 3) q) - R (Fin.castLE hn 0) (Fin.castLE hn 1) p q * R (Fin.castLE hn 2) (Fin.castLE hn 3) p q - (R (Fin.castLE hn 0) p (Fin.castLE hn 2) q + R (Fin.castLE hn 1) p (Fin.castLE hn 3) q) * (R (Fin.castLE hn 2) p (Fin.castLE hn 0) q + R (Fin.castLE hn 3) p (Fin.castLE hn 1) q) - (R (Fin.castLE hn 0) p (Fin.castLE hn 3) q - R (Fin.castLE hn 1) p (Fin.castLE hn 2) q) * (R (Fin.castLE hn 3) p (Fin.castLE hn 0) q - R (Fin.castLE hn 2) p (Fin.castLE hn 1) q))) := by
  classical
  intro n hn R hR hQ
  let K : Finset (Fin n) := Finset.univ.filter (fun p => 4 ≤ p.val)
  let r : Fin 4 → Fin n := Fin.castLE hn
  let A : Matrix K K ℝ := fun p q => R (r 0) p (r 0) q + R (r 1) p (r 1) q
  let B : Matrix K K ℝ := fun p q => R (r 2) p (r 2) q + R (r 3) p (r 3) q
  let C : Matrix K K ℝ := fun p q => R (r 2) p (r 0) q + R (r 3) p (r 1) q
  let D : Matrix K K ℝ := fun p q => R (r 3) p (r 0) q - R (r 2) p (r 1) q
  let E : Matrix K K ℝ := fun p q => R (r 0) (r 1) p q
  let F : Matrix K K ℝ := fun p q => R (r 2) (r 3) p q
  have pair := hR.2.1
  have last (i j k l : Fin n) : R i j k l = -R i j l k := by
    rw [pair i j k l, hR.1 k l i j, pair l k i j]
  have hA (p q : K) : A q p = A p q := by
    dsimp [A]
    rw [pair (r 0) q (r 0) p, pair (r 1) q (r 1) p]
  have hB (p q : K) : B q p = B p q := by
    dsimp [B]
    rw [pair (r 2) q (r 2) p, pair (r 3) q (r 3) p]
  have hE (p q : K) : E q p = -E p q := last _ _ _ _
  have hF (p q : K) : F q p = -F p q := last _ _ _ _
  have hpositive (x : K × Fin 4 → ℝ) :
      0 ≤ ∑ p, ∑ q,
        Submission.Obl.SphereFlow__PIC__complement_trace_inequality.quadraticSummand
          A B C D E F x p q := by
    let w : Fin 4 → Fin n → ℝ := fun a p =>
      if hp : p ∈ K then x (⟨p, hp⟩, a) else 0
    have h := hQ w
    change 0 ≤ ∑ p ∈ K, ∑ q ∈ K, _ at h
    simp only [← Finset.sum_coe_sort K] at h
    simpa [Submission.Obl.SphereFlow__PIC__complement_trace_inequality.quadraticSummand,
      A, B, C, D, E, F, r, w] using h
  have ht := Submission.Obl.SphereFlow__PIC__complement_trace_inequality.block_trace_nonneg
    A B C D E F hA hB hE hF hpositive
  change 0 ≤ ∑ p ∈ K, ∑ q ∈ K, _
  simp only [← Finset.sum_coe_sort K]
  convert ht using 1
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  dsimp [Submission.Obl.SphereFlow__PIC__complement_trace_inequality.residualSummand,
    A, B, C, D, E, F, r]
  rw [pair (Fin.castLE hn 2) q (Fin.castLE hn 0) p,
    pair (Fin.castLE hn 3) q (Fin.castLE hn 1) p,
    pair (Fin.castLE hn 3) q (Fin.castLE hn 0) p,
    pair (Fin.castLE hn 2) q (Fin.castLE hn 1) p]
