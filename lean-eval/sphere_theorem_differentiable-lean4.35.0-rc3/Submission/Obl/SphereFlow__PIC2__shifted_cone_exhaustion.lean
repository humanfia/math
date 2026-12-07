import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__PIC2__shifted_cone_exhaustion.Exhaustion
import Submission.Obl.SphereFlow__PIC2__shifted_cone_exhaustion.Tensors
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.PIC2.shifted_cone_exhaustion`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.SphereFlow__PIC2__shifted_cone_exhaustion`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/SphereFlow__PIC2__shifted_cone_exhaustion/`
belong to this obligation.
-/

open Submission.Obl.SphereFlow__PIC2__shifted_cone_exhaustion

theorem Submission.SphereFlow.PIC2.shifted_cone_exhaustion : ∀ n : ℕ, 4 ≤ n → (fun (alg : (Fin n → Fin n → Fin n → Fin n → ℝ) → Prop) => (fun (round : (Fin n → Fin n → Fin n → Fin n → ℝ)) => (fun (scal : (Fin n → Fin n → Fin n → Fin n → ℝ) → ℝ) => (fun (Q : (Fin n → Fin n → Fin n → Fin n → ℝ) → (Fin n → Fin n → Fin n → Fin n → ℝ)) => (fun (action : (Fin n → Fin n → ℝ) → (Fin n → Fin n → Fin n → Fin n → ℝ) → (Fin n → Fin n → Fin n → Fin n → ℝ)) => (fun (orthogonal : (Fin n → Fin n → ℝ) → Prop) => (fun (inv : Set (Fin n → Fin n → Fin n → Fin n → ℝ) → Prop) => (fun (oinv : Set (Fin n → Fin n → Fin n → Fin n → ℝ) → Prop) => (fun (geometry : (ℝ → Set (Fin n → Fin n → Fin n → Fin n → ℝ)) → Prop) => (fun (steps : (ℝ → Set (Fin n → Fin n → Fin n → Fin n → ℝ)) → Prop) => ∀ C : ℝ → Set (Fin n → Fin n → Fin n → Fin n → ℝ), geometry C → steps C → ∀ K : Set (Fin n → Fin n → Fin n → Fin n → ℝ), IsCompact K → (∃ s : ℝ, 0 < s ∧ K ⊆ C s) → ∃ F : Set (Fin n → Fin n → Fin n → Fin n → ℝ), K ⊆ F ∧ IsClosed F ∧ Convex ℝ F ∧ oinv F ∧ inv F ∧ (∀ R ∈ F, alg R) ∧ (∀ B : ℝ, ∃ s h : ℝ, B ≤ s ∧ 0 < s ∧ 0 < h ∧ ∀ R ∈ F, R + h • round ∈ C s)) (fun C => (∀ s : ℝ, 0 < s → inv (C s)) ∧ ∀ α β : ℝ, 0 < α → α ≤ β → ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ s ∈ Set.Icc α β, ∀ h : ℝ, 0 < h → ∀ F0 : Set (Fin n → Fin n → Fin n → Fin n → ℝ), IsClosed F0 → inv F0 → (∀ R ∈ F0, R + h • round ∈ C s) → inv (F0 ∩ {R | R + (2 * h) • round ∈ C (s + η)}) ∧ (∀ R ∈ F0, scal R ≤ h → R + (2 * h) • round ∈ C (s + η)))) (fun C => ∀ s : ℝ, 0 < s → IsClosed (C s) ∧ Convex ℝ (C s) ∧ oinv (C s) ∧ (∀ R ∈ C s, alg R) ∧ (∀ r : ℝ, 0 < r → ∀ R, r • R ∈ C s ↔ R ∈ C s) ∧ (∀ h : ℝ, 0 ≤ h → ∀ R ∈ C s, R + h • round ∈ C s))) (fun F => ∀ A : (Fin n → Fin n → ℝ), orthogonal A → ∀ R ∈ F, action A R ∈ F)) (fun F => ∀ (R : ℝ → (Fin n → Fin n → Fin n → Fin n → ℝ)) (T : ℝ), R 0 ∈ F → (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt R (Q (R t)) (Set.Icc 0 T) t) → ∀ t ∈ Set.Icc 0 T, R t ∈ F)) (fun A => ∀ i j, ∑ k, A i k * A j k = if i = j then 1 else 0)) (fun A R i j k l => ∑ a, ∑ b, ∑ c, ∑ d, A i a * A j b * A k c * A l d * R a b c d)) (fun R i j k l => ∑ p, ∑ q, (R i j p q * R k l p q + 2 * R i p k q * R j p l q - 2 * R i p l q * R j p k q))) (fun R => ∑ i, ∑ j, R i j i j)) (fun i j k l => (if i = k then 1 else 0) * (if j = l then 1 else 0) - (if i = l then 1 else 0) * (if j = k then 1 else 0))) (fun R => (∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = R k l i j) ∧ ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) := by
  intro n hn C hgeom hsteps K hKcompact hinit
  obtain ⟨s0, hs0, hK⟩ := hinit
  obtain ⟨b, hb⟩ := hKcompact.bddAbove_image (continuous_scalar n).continuousOn
  have hbK : ∀ R ∈ K, scalar R ≤ b :=
    fun R hR => hb (Set.mem_image_of_mem scalar hR)
  obtain ⟨F, hKF, hclosed, hconvex, horth, hInv, hFC, hfar⟩ :=
    exhaustion (action (n := n))
      (fun A => ∀ i j, ∑ k, A i k * A j k = if i = j then 1 else 0)
      (round n) scalar Invariant invariant_sInter action_shift C
      (fun s hs => ⟨(hgeom s hs).1, (hgeom s hs).2.1,
        (hgeom s hs).2.2.1, (hgeom s hs).2.2.2.2.2⟩)
      hsteps.1 hsteps.2 K b hbK s0 hs0 hK
  exact ⟨F, hKF, hclosed, hconvex, horth, hInv,
    fun R hR => (hgeom s0 hs0).2.2.2.1 R (hFC hR), hfar⟩
