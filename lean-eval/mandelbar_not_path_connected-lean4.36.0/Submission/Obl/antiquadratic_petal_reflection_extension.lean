import Submission.Port.RealIrreducible
import Mathlib
import Submission.Obl.antiquadratic_petal_reflection_extension.Initial
import Submission.Obl.antiquadratic_petal_reflection_extension.Exhaustion
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# Extending the reflection of an absorbing antiquadratic petal

Lift the petal reflection through successive full double-cover pullbacks. Disc charts
on the pullbacks come from the univalent square-root transform; normalization at the
critical value makes the lifted reflections compatible. Absorption supplies an open
exhaustion on which their analytic conjugates glue to the required function.
-/

theorem Submission.antiquadratic_petal_reflection_extension : ∀ (U : Set ℂ) (T : ℂ → ℂ) (v : ℂ), IsOpen U → Bornology.IsBounded U → ∀ a b : OpenPartialHomeomorph ℂ ℂ, (v ∈ U ∧ a.source = U ∧ a.target = Metric.ball (0 : ℂ) 1 ∧ AnalyticOnNhd ℂ (fun w : ℂ => a w) a.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => a.symm w) a.target ∧ b.source = U ∧ b.target = Metric.ball (0 : ℂ) 1 ∧ AnalyticOnNhd ℂ (fun w : ℂ => b w) b.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => b.symm w) b.target ∧ b v = 0 ∧ Set.MapsTo (T) U U ∧ (∀ w : ℂ, w ∈ U → b ((T) w) = (starRingEnd ℂ (a w)) ^ 2)) → ∀ (q : OpenPartialHomeomorph ℂ ℂ) (S : ℝ), (q.source ⊆ U ∧ v ∈ q.source ∧ q.target = {t : ℂ | S < Complex.re t} ∧ AnalyticOnNhd ℂ (fun w : ℂ => q w) q.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => q.symm w) q.target ∧ Set.MapsTo T q.source q.source ∧ (∀ w : ℂ, w ∈ q.source → q (T w) = starRingEnd ℂ (q w) + (1 / 2 : ℂ)) ∧ Complex.im (q v) = 0 ∧ (∀ w : ℂ, w ∈ U → ∃ n : ℕ, Nat.iterate T n w ∈ q.source)) → ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H U ∧ Set.MapsTo (fun w : ℂ => starRingEnd ℂ (H w)) U U ∧ (∀ w : ℂ, w ∈ q.source → H w = starRingEnd ℂ (q.symm (starRingEnd ℂ (q w)))) := by
  intro U T v hU hbounded a b hcover q S hq
  rcases hcover with ⟨hvU, haS, haT, ha, hai, hbS, hbT, hb, hbi, hbv, hTU, heq⟩
  rcases hq with ⟨hqU, hvq, hqT, hqa, hqia, hqmap, hqtrans, hvreal, habs⟩
  let C : Submission.Obl.antiquadratic_petal_reflection_extension.Cover U T v := {
    a := (Submission.Obl.antiquadratic_petal_reflection_extension.Bihol.ofOPH a ha hai).cast haS haT
    b := (Submission.Obl.antiquadratic_petal_reflection_extension.Bihol.ofOPH b hb hbi).cast hbS hbT
    mem_v := hvU
    zero := hbv
    maps := hTU
    eq_sq := heq }
  obtain ⟨hTv, p, hp⟩ :=
    Submission.Obl.antiquadratic_petal_reflection_extension.initial_petal
      q S hqU hvq hqT hqa hqia hqmap hqtrans hvreal
  obtain ⟨H, hHa, hHm, hHq⟩ :=
    Submission.Obl.antiquadratic_petal_reflection_extension.extension_of_absorption C hTv p habs
  exact ⟨H, hHa, hHm, fun w hw => (hHq w hw).trans (congrArg (starRingEnd ℂ) (hp w hw))⟩
