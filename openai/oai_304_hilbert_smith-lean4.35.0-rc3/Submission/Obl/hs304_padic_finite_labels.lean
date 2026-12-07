import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_padic_finite_labels.Continuity
import Submission.Obl.hs304_padic_finite_labels.FiniteLabels
import Submission.Obl.hs304_padic_finite_labels.Stabilizer
set_option linter.unusedVariables false

/-!
# `Submission.hs304_padic_finite_labels`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_padic_finite_labels`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_padic_finite_labels/`
belong to this obligation.

Proof: some point `x` has its stabilizer inside the kernel of `PadicInt.toZModPow k`
(`exists_vadd_stabilizer_toZModPow`); the residue map is locally constant
(`locallyConstant_toZModPow`), hence continuous into the discrete `ZMod (p ^ k)`; and a
continuous finite label that the stabilizer of `x` preserves extends to an invariant open
neighbourhood of the orbit of `x` (`finite_labels_of_stabilizer`).
-/

theorem Submission.hs304_padic_finite_labels : ∀ (p : ℕ) [Fact p.Prime] (W : Type) [TopologicalSpace W] [T2Space W] [AddAction (PadicInt p) W] [ContinuousVAdd (PadicInt p) W] [FaithfulVAdd (PadicInt p) W] (k : ℕ), ∃ (U : Set W) (β : W → ZMod (p ^ k)), IsOpen U ∧ U.Nonempty ∧ (∀ (a : PadicInt p), ∀ x ∈ U, a +ᵥ x ∈ U) ∧ IsLocallyConstant (U.restrict β) ∧ ∀ (a : PadicInt p), ∀ x ∈ U, β (a +ᵥ x) = β x + PadicInt.toZModPow k a := by
  intro p _ W _ _ _ _ _ k
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨x, hx⟩ :=
    Submission.Obl.hs304_padic_finite_labels.exists_vadd_stabilizer_toZModPow p W k
  exact Submission.Obl.hs304_padic_finite_labels.finite_labels_of_stabilizer
    (PadicInt.toZModPow k : PadicInt p →+* ZMod (p ^ k)).toAddMonoidHom
    (Submission.Obl.hs304_padic_finite_labels.locallyConstant_toZModPow k).continuous x hx
