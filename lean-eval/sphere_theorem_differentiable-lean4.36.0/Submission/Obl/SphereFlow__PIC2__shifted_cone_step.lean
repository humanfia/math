import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__PIC2__shifted_cone_step.Algebra
import Submission.Obl.SphereFlow__PIC2__shifted_cone_step.Cutoff

open Submission.Obl.SphereFlow__PIC2__shifted_cone_step
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.PIC2.shifted_cone_step`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.SphereFlow__PIC2__shifted_cone_step`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/SphereFlow__PIC2__shifted_cone_step/`
belong to this obligation.
-/

theorem Submission.SphereFlow.PIC2.shifted_cone_step : ∀ n : ℕ, 4 ≤ n → (fun (alg : (Fin n → Fin n → Fin n → Fin n → ℝ) → Prop) => (fun (round : (Fin n → Fin n → Fin n → Fin n → ℝ)) => (fun (scal : (Fin n → Fin n → Fin n → Fin n → ℝ) → ℝ) => (fun (Q : (Fin n → Fin n → Fin n → Fin n → ℝ) → (Fin n → Fin n → Fin n → Fin n → ℝ)) => (fun (action : (Fin n → Fin n → ℝ) → (Fin n → Fin n → Fin n → Fin n → ℝ) → (Fin n → Fin n → Fin n → Fin n → ℝ)) => (fun (orthogonal : (Fin n → Fin n → ℝ) → Prop) => (fun (inv : Set (Fin n → Fin n → Fin n → Fin n → ℝ) → Prop) => (fun (oinv : Set (Fin n → Fin n → Fin n → Fin n → ℝ) → Prop) => (fun (geometry : (ℝ → Set (Fin n → Fin n → Fin n → Fin n → ℝ)) → Prop) => (fun (stability : (ℝ → Set (Fin n → Fin n → Fin n → Fin n → ℝ)) → Prop) => (fun (euler : (ℝ → Set (Fin n → Fin n → Fin n → Fin n → ℝ)) → Prop) => (fun (steps : (ℝ → Set (Fin n → Fin n → Fin n → Fin n → ℝ)) → Prop) => ∀ C : ℝ → Set (Fin n → Fin n → Fin n → Fin n → ℝ), geometry C → stability C → euler C → steps C) (fun C => (∀ s : ℝ, 0 < s → inv (C s)) ∧ ∀ α β : ℝ, 0 < α → α ≤ β → ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ s ∈ Set.Icc α β, ∀ h : ℝ, 0 < h → ∀ F0 : Set (Fin n → Fin n → Fin n → Fin n → ℝ), IsClosed F0 → inv F0 → (∀ R ∈ F0, R + h • round ∈ C s) → inv (F0 ∩ {R | R + (2 * h) • round ∈ C (s + η)}) ∧ (∀ R ∈ F0, scal R ≤ h → R + (2 * h) • round ∈ C (s + η)))) (fun C => ∀ α β : ℝ, 0 < α → α ≤ β → ∃ c τ : ℝ, 0 < c ∧ 0 < τ ∧ ∀ s ∈ Set.Icc α β, ∀ R ∈ C s, ‖R‖ = 1 → ∀ t ∈ Set.Ioc 0 τ, ∀ S, alg S → ‖S - (R + t • Q R)‖ ≤ c * t → S ∈ C s)) (fun C => ∀ α β : ℝ, 0 < α → α ≤ β → ∀ N : ℝ, 0 < N → ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ s ∈ Set.Icc α β, ∀ R, R + round ∈ C s → scal R ≤ N → R + (2 : ℝ) • round ∈ C (s + η))) (fun C => ∀ s : ℝ, 0 < s → IsClosed (C s) ∧ Convex ℝ (C s) ∧ oinv (C s) ∧ (∀ R ∈ C s, alg R) ∧ (∀ r : ℝ, 0 < r → ∀ R, r • R ∈ C s ↔ R ∈ C s) ∧ (∀ h : ℝ, 0 ≤ h → ∀ R ∈ C s, R + h • round ∈ C s))) (fun F => ∀ A : (Fin n → Fin n → ℝ), orthogonal A → ∀ R ∈ F, action A R ∈ F)) (fun F => ∀ (R : ℝ → (Fin n → Fin n → Fin n → Fin n → ℝ)) (T : ℝ), R 0 ∈ F → (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt R (Q (R t)) (Set.Icc 0 T) t) → ∀ t ∈ Set.Icc 0 T, R t ∈ F)) (fun A => ∀ i j, ∑ k, A i k * A j k = if i = j then 1 else 0)) (fun A R i j k l => ∑ a, ∑ b, ∑ c, ∑ d, A i a * A j b * A k c * A l d * R a b c d)) (fun R i j k l => ∑ p, ∑ q, (R i j p q * R k l p q + 2 * R i p k q * R j p l q - 2 * R i p l q * R j p k q))) (fun R => ∑ i, ∑ j, R i j i j)) (fun i j k l => (if i = k then 1 else 0) * (if j = l then 1 else 0) - (if i = l then 1 else 0) * (if j = k then 1 else 0))) (fun R => (∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = R k l i j) ∧ ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) := by
  intro n hn C hgeom hstab heuler
  have hclosed (s : ℝ) (hs : 0 < s) : IsClosed (C s) := (hgeom s hs).1
  have hCV (s : ℝ) (hs : 0 < s) : C s ⊆ algSpace n := (hgeom s hs).2.2.2.1
  have hcone (s : ℝ) (hs : 0 < s) :
      ∀ r : ℝ, 0 < r → ∀ R, r • R ∈ C s ↔ R ∈ C s := (hgeom s hs).2.2.2.2.1
  have hQ : LocallyLipschitz (Q : Tensor n → Tensor n) := contDiff_Q.locallyLipschitz
  constructor
  · intro s hs
    obtain ⟨c, τ, hc, hτ, he⟩ := heuler s s hs le_rfl
    exact cone_invariant (algSpace n) Q (C s) hQ Q_smul
      (fun R hR => Alg.Q hR) (hCV s hs) (hclosed s hs) (hcone s hs)
      hc hτ (he s ⟨le_rfl, le_rfl⟩)
  · intro α β hα hαβ
    obtain ⟨c, τ, hc, hτ, he⟩ := heuler α (β + 1) hα (by linarith)
    obtain ⟨N, hN, hcut⟩ := cutoff_invariant (algSpace n) Q (round n) alg_round
      (scalCLM n) hQ Q_smul hc
    obtain ⟨η, hη, hη1, hstable⟩ := hstab α β hα hαβ N (by linarith)
    refine ⟨η, hη, hη1, ?_⟩
    intro s hs h hh F0 hFclosed hF hshift
    have hspos : 0 < s := hα.trans_le hs.1
    have hsηpos : 0 < s + η := add_pos hspos hη
    have hsη : s + η ∈ Set.Icc α (β + 1) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hFV : F0 ⊆ algSpace n := by
      intro R hR
      change Alg R
      have hsum : Alg (R + h • round n) := hCV s hspos (hshift R hR)
      simpa only [add_sub_cancel_right] using hsum.sub (alg_round.smul h)
    have hlow (R : Tensor n) (hR : R ∈ F0) (hsc : scalCLM n R ≤ N * h) :
        R + (2 * h) • round n ∈ C (s + η) := by
      have hi : 0 < h⁻¹ := inv_pos.mpr hh
      have hnorm : h⁻¹ • R + round n ∈ C s := by
        have hhyp := (hcone s hspos h⁻¹ hi (R + h • round n)).mpr (hshift R hR)
        simpa only [smul_add, smul_smul, inv_mul_cancel₀ (ne_of_gt hh), one_smul]
          using hhyp
      have hsc' : scal (h⁻¹ • R) ≤ N := by
        rw [scal_smul]
        change scal R ≤ N * h at hsc
        have hdiv : scal R / h ≤ N := (div_le_iff₀ hh).mpr hsc
        simpa only [div_eq_mul_inv, mul_comm] using hdiv
      have hsmall := hstable s hs (h⁻¹ • R) hnorm hsc'
      have hscaled := (hcone (s + η) hsηpos h hh
        (h⁻¹ • R + (2 : ℝ) • round n)).mpr hsmall
      simpa only [smul_add, smul_smul, mul_inv_cancel₀ (ne_of_gt hh), one_smul,
        mul_comm h 2] using hscaled
    constructor
    · exact hcut (C (s + η)) (hclosed _ hsηpos) (hcone _ hsηpos) τ hτ
        (he (s + η) hsη) h hh F0 hFV hF hlow
    · intro R hR hsc
      apply hlow R hR
      change scal R ≤ N * h
      exact le_trans hsc (by nlinarith)
