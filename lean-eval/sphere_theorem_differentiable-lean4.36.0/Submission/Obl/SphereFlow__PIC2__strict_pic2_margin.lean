import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__PIC2__strict_pic2_margin.Compactness
import Submission.Obl.SphereFlow__PIC2__strict_pic2_margin.Ricci
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.PIC2.strict_pic2_margin`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.SphereFlow__PIC2__strict_pic2_margin`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/SphereFlow__PIC2__strict_pic2_margin/`
belong to this obligation.
-/

open Submission.Obl.SphereFlow__PIC2__strict_pic2_margin
open Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder

theorem Submission.SphereFlow.PIC2.strict_pic2_margin : ∀ n : ℕ, 4 ≤ n → (fun (alg : (Fin n → Fin n → Fin n → Fin n → ℝ) → Prop) => (fun (round : (Fin n → Fin n → Fin n → Fin n → ℝ)) => (fun (ric : (Fin n → Fin n → Fin n → Fin n → ℝ) → (Fin n → Fin n → ℝ)) => (fun (pic : (Fin n → Fin n → Fin n → Fin n → ℝ) → Prop) => (fun (strict : (Fin n → Fin n → Fin n → Fin n → ℝ) → Prop) => ∀ K : Set (Fin n → Fin n → Fin n → Fin n → ℝ), IsCompact K → (∀ R ∈ K, strict R) → ∃ μ : ℝ, 0 < μ ∧ ∀ R ∈ K, pic (R - μ • round) ∧ (∀ v : Fin n → ℝ, μ * (∑ i, v i * v i) ≤ ∑ i, ∑ j, ric R i j * v i * v j)) (fun R => alg R ∧ ∀ e : Fin 4 → Fin n → ℝ, (∀ a b, ∑ i, e a i * e b i = if a = b then 1 else 0) → ∀ a b : ℝ, a ∈ Set.Icc (-1 : ℝ) 1 → b ∈ Set.Icc (-1 : ℝ) 1 → 0 < (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 2 j * e 0 k * e 2 l) + a ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 3 j * e 0 k * e 3 l) + b ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 1 i * e 2 j * e 1 k * e 2 l) + a ^ 2 * b ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 1 i * e 3 j * e 1 k * e 3 l) - 2 * a * b * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 1 j * e 2 k * e 3 l))) (fun R => alg R ∧ ∀ e : Fin 4 → Fin n → ℝ, (∀ a b, ∑ i, e a i * e b i = if a = b then 1 else 0) → ∀ a b : ℝ, a ∈ Set.Icc (-1 : ℝ) 1 → b ∈ Set.Icc (-1 : ℝ) 1 → 0 ≤ (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 2 j * e 0 k * e 2 l) + a ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 3 j * e 0 k * e 3 l) + b ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 1 i * e 2 j * e 1 k * e 2 l) + a ^ 2 * b ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 1 i * e 3 j * e 1 k * e 3 l) - 2 * a * b * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 1 j * e 2 k * e 3 l))) (fun R i j => ∑ k, R i k j k)) (fun i j k l => (if i = k then 1 else 0) * (if j = l then 1 else 0) - (if i = l then 1 else 0) * (if j = k then 1 else 0))) (fun R => (∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = R k l i j) ∧ ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) := by
  intro n hn K hK hstrict
  have hs : ∀ R ∈ K, StrictPIC R := by
    intro R hR
    simpa only [StrictPIC, IsFrame, test, form_apply, Algebraic, dot_apply] using hstrict R hR
  obtain ⟨μ, hμ, hpic⟩ := compact_pic_margin hK hs
  refine ⟨μ, hμ, ?_⟩
  intro R hR
  constructor
  · simpa only [PIC, IsFrame, test, form_apply, Algebraic, dot_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder.round] using hpic R hR
  · intro v
    exact ricci_margin hn hμ (hpic R hR) v
