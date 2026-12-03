/-
Adapted from: here:o033
Finite packet assembly developed by session x0111.
-/

import Submission.Lib.BR3PacketCredit.FaithfulTransport

/-!
The frozen positive transport premise is stated with `Fin` indices.  Candidate
and faithful laws use finite products and subtypes instead.  This adapter keeps
the small-scale threshold uniform in both finite carriers and transports the
literal geometric support counts and repeated-time score through equivalences.
-/

namespace Submission.Lib.BR3PacketAssembly

open scoped BigOperators
open scoped Classical
open Submission.Lib.BR3Transport Submission.Lib.BR3PacketCredit

/-- The faithful classical bound applies to arbitrary finite particle and
aperture labels.  The threshold is chosen before either finite type. -/
theorem faithful_classical_bound_fintype (htransport : PositiveTransport)
    (gamma kappa K tau D : ℝ)
    (hgamma : 0 < gamma) (hgamma1 : gamma < 1) (hkappa : 0 < kappa)
    (htau : 0 < tau) (htauK : tau ≤ K) (hD : 1 ≤ D) :
    ∃ e0 : ℝ, 0 < e0 ∧ ∀ e : ℝ, 0 < e → e < min e0 1 →
      ∀ t L : ℝ, tau ≤ t → t ≤ L → L ≤ K →
      ∀ (I J : Type*) [Fintype I] [Fintype J],
      ∀ (p : I → J → ℝ) (mu : I → ℝ) (nu : J → ℝ)
        (V A : I → ℂ) (b a c : J → ℝ) (r z w : J → ℂ) (g : ℝ),
      (∀ i j, 0 ≤ p i j) → (∑ i, ∑ j, p i j) = 1 →
      (∀ i, mu i = ∑ j, p i j) → (∀ j, nu j = ∑ i, p i j) →
      (∀ i, ‖V i‖ ≤ D ∧ ‖A i‖ ≤ D) →
      (∀ j, 0 ≤ b j ∧ b j ≤ a j ∧ a j + t ≤ L ∧
        c j ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r j‖ = 1) →
      (∀ j k, c j ≠ c k → e ^ t ≤ |c j - c k|) →
      (∀ i j, 0 < p i j →
        InRectangle (V i) (z j) (r j) (e ^ b j) (e ^ a j) ∧
        InRectangle (A i + c j • V i) (w j) (r j)
          (e ^ (b j + t)) (e ^ (a j + t))) →
      (∀ b0 a0 : ℝ, 0 ≤ b0 → b0 ≤ a0 → a0 ≤ L →
        ∀ r0 z0 w0 : ℂ, ‖r0‖ = 1 →
          ((Finset.univ.filter fun i =>
            InRectangle (V i) z0 r0 (e ^ b0) (e ^ a0) ∧
            InRectangle (A i) w0 r0 (e ^ b0) (e ^ a0)).card : ℝ) ≤
            (1 / e) ^ (g - apertureWeight gamma b0 a0)) →
      transportScore e (fun j => apertureWeight gamma (b j) (a j)) p mu c +
        massEntropy mu / Real.log (1 / e) ≤ g + gamma * t + kappa := by
  classical
  obtain ⟨e0, he0, htr⟩ := faithful_classical_bound htransport gamma kappa K tau D
    hgamma hgamma1 hkappa htau htauK hD
  refine ⟨e0, he0, ?_⟩
  intro e he heSmall t L ht htL hLK I J _ _ p mu nu V A b a c r z w g
    hp hprob hrow hcol hbounds hshape hsep hcompat hcounts
  let EI := (Fintype.equivFin I).symm
  let EJ := (Fintype.equivFin J).symm
  have hcountsFin : ∀ b0 a0 : ℝ, 0 ≤ b0 → b0 ≤ a0 → a0 ≤ L →
      ∀ r0 z0 w0 : ℂ, ‖r0‖ = 1 →
        ((rootCap e (V ∘ EI) (A ∘ EI) b0 a0 r0 z0 w0).card : ℝ) ≤
          (1 / e) ^ (g - apertureWeight gamma b0 a0) := by
    intro b0 a0 hb hba ha r0 z0 w0 hr
    have hmap :
        (rootCap e (V ∘ EI) (A ∘ EI) b0 a0 r0 z0 w0).map EI.toEmbedding =
        Finset.univ.filter (fun i =>
          InRectangle (V i) z0 r0 (e ^ b0) (e ^ a0) ∧
          InRectangle (A i) w0 r0 (e ^ b0) (e ^ a0)) := by
      ext i
      simp [rootCap]
    have hcard := congrArg Finset.card hmap
    rw [Finset.card_map] at hcard
    rw [hcard]
    exact hcounts b0 a0 hb hba ha r0 z0 w0 hr
  have hscore := htr e he heSmall t L ht htL hLK
    (Fintype.card I) (Fintype.card J) (fun i j => p (EI i) (EJ j))
    (mu ∘ EI) (nu ∘ EJ) (V ∘ EI) (A ∘ EI)
    (b ∘ EJ) (a ∘ EJ) (c ∘ EJ) (r ∘ EJ) (z ∘ EJ) (w ∘ EJ) g
    (fun i j => hp (EI i) (EJ j))
    (by simpa only [← EI.symm.sum_comp, ← EJ.symm.sum_comp,
      Equiv.apply_symm_apply] using hprob)
    (fun i => by simpa only [← EJ.symm.sum_comp, Equiv.apply_symm_apply,
      Function.comp_apply] using hrow (EI i))
    (fun j => by simpa only [← EI.symm.sum_comp, Equiv.apply_symm_apply,
      Function.comp_apply] using hcol (EJ j))
    (fun i => hbounds (EI i)) (fun j => hshape (EJ j))
    (fun j k => hsep (EJ j) (EJ k))
    (fun i j => hcompat (EI i) (EJ j)) hcountsFin
  simpa only [transportScore, tableInformation, massEntropy, fiberMass,
    Function.comp_apply, Function.uncurry_apply_pair, Fintype.sum_prod_type,
    ← EI.symm.sum_comp, ← EJ.symm.sum_comp, Equiv.apply_symm_apply] using hscore

end Submission.Lib.BR3PacketAssembly
