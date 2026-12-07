import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__PIC2__bw_cone_orthogonal_invariant.Deformation
set_option linter.unusedVariables false

/-!
# Orthogonal invariance of the Böhm–Wilking cones

The transpose action transports orthonormal frames and Ricci test vectors.
Ricci and scalar contraction commute with the orthogonal action, as do the
metric tensor and the Kulkarni–Nomizu term. Thus the transformed preimage is
a witness for membership in the same deformed cone.
-/

open Submission.Obl.SphereFlow__PIC2__bw_cone_orthogonal_invariant in
theorem Submission.SphereFlow.PIC2.bw_cone_orthogonal_invariant : ∀ n : ℕ, 4 ≤ n → (fun (alg : (Fin n → Fin n → Fin n → Fin n → ℝ) → Prop) => (fun (round : (Fin n → Fin n → Fin n → Fin n → ℝ)) => (fun (ric : (Fin n → Fin n → Fin n → Fin n → ℝ) → (Fin n → Fin n → ℝ)) => (fun (scal : (Fin n → Fin n → Fin n → Fin n → ℝ) → ℝ) => (fun (action : (Fin n → Fin n → ℝ) → (Fin n → Fin n → Fin n → Fin n → ℝ) → (Fin n → Fin n → Fin n → Fin n → ℝ)) => (fun (orthogonal : (Fin n → Fin n → ℝ) → Prop) => (fun (pic : (Fin n → Fin n → Fin n → Fin n → ℝ) → Prop) => (fun (oinv : Set (Fin n → Fin n → Fin n → Fin n → ℝ) → Prop) => (fun (deform : ℝ → ℝ → (Fin n → Fin n → Fin n → Fin n → ℝ) → (Fin n → Fin n → Fin n → Fin n → ℝ)) => (fun (cone : ℝ → ℝ → ℝ → Set (Fin n → Fin n → Fin n → Fin n → ℝ)) => ∀ α β p : ℝ, oinv (cone α β p)) (fun α β p => {R | ∃ S, pic S ∧ (∀ v : Fin n → ℝ, p * scal S / (n : ℝ) * (∑ i, v i * v i) ≤ ∑ i, ∑ j, ric S i j * v i * v j) ∧ R = deform α β S})) (fun α β R i j k l => R i j k l + β * (ric R i k * (if j = l then 1 else 0) - ric R i l * (if j = k then 1 else 0) - ric R j k * (if i = l then 1 else 0) + ric R j l * (if i = k then 1 else 0)) + (2 * (α - β) * scal R / (n : ℝ)) * round i j k l)) (fun F => ∀ A : (Fin n → Fin n → ℝ), orthogonal A → ∀ R ∈ F, action A R ∈ F)) (fun R => alg R ∧ ∀ e : Fin 4 → Fin n → ℝ, (∀ a b, ∑ i, e a i * e b i = if a = b then 1 else 0) → ∀ a b : ℝ, a ∈ Set.Icc (-1 : ℝ) 1 → b ∈ Set.Icc (-1 : ℝ) 1 → 0 ≤ (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 2 j * e 0 k * e 2 l) + a ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 3 j * e 0 k * e 3 l) + b ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 1 i * e 2 j * e 1 k * e 2 l) + a ^ 2 * b ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 1 i * e 3 j * e 1 k * e 3 l) - 2 * a * b * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 1 j * e 2 k * e 3 l))) (fun A => ∀ i j, ∑ k, A i k * A j k = if i = j then 1 else 0)) (fun A R i j k l => ∑ a, ∑ b, ∑ c, ∑ d, A i a * A j b * A k c * A l d * R a b c d)) (fun R => ∑ i, ∑ j, R i j i j)) (fun R i j => ∑ k, R i k j k)) (fun i j k l => (if i = k then 1 else 0) * (if j = l then 1 else 0) - (if i = l then 1 else 0) * (if j = k then 1 else 0))) (fun R => (∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = R k l i j) ∧ ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) := by
  intro n hn
  change ∀ α β p : ℝ, ∀ A : Fin n → Fin n → ℝ, Orthogonal A →
    ∀ R ∈ Cone α β p, act A R ∈ Cone α β p
  intro α β p A hA R hR
  obtain ⟨S, hS, hbound, rfl⟩ := hR
  exact ⟨act A S, ⟨algebraic_act A hS.1, pic2_act hA hS.2⟩,
    ricci_bound_act hA S p hbound, act_deformation hA α β S⟩
