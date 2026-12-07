import Mathlib
import ChallengeDeps
import Submission.Lib.ContactMonopole
import Submission.Lib.CoulombGalerkin
import Submission.Lib.FramedMonopole
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.MarkedWindowSelection
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.MarkedRealization

set_option linter.unusedVariables false

/-!
# `Submission.Weinstein.markedCoulombGalerkinWindows`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/Weinstein__markedCoulombGalerkinWindows/`
belong to this obligation.
-/

open Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric

theorem Submission.Weinstein.markedCoulombGalerkinWindows : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (H : Type*) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ENat) : WithTop ENat) M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] (a : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _) (da : @LeanEval.Geometry.WeinsteinConjecture3DProblem.TwoForm E H M _ _ _ _ _ I _) (c : Submission.Lib.ContactMonopole.BoxCover I M) (g : Submission.Lib.FramedMonopole.Background a c), LeanEval.Geometry.WeinsteinConjecture3DProblem.IsContactForm3 I a da → ∃ ε : ℝ, 0 < ε ∧ ∀ h : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _, Submission.Lib.FramedMonopole.Frame.Small g.frame h ε → ∀ F : Finset ℚ, (∀ q ∈ F, 1 < (q : ℝ)) → ∃ S H₀ : ℝ, 0 ≤ S ∧ 0 ≤ H₀ ∧ ∀ C D L V δ τ : ℝ, 1 ≤ C → 0 ≤ D → 0 < L → 0 < V → 0 < δ → δ ≤ 1 → 0 < τ → ∃ η A U : ℝ, 0 < η ∧ η ≤ τ ∧ 5 ≤ A ∧ 0 < U ∧ ∀ κ : ℝ, 0 < κ → ∃ (K : Submission.Lib.CoulombGalerkin.Wall A U κ) (B₀ : ℝ), 0 ≤ B₀ ∧ ∀ B : ℝ, B₀ ≤ B → ∃ (R : ℝ) (n₀ : ℕ), 0 ≤ R ∧ ∀ n : ℕ, n₀ ≤ n → ∀ b : ℝ, 0 < b → ∃ P : Submission.Lib.CoulombGalerkin.Model g h F L η K D B n, Submission.Lib.CoulombGalerkin.Model.Small g P b ∧ Submission.Lib.CoulombGalerkin.Marked g h P.family L V H₀ C S R δ n := by
  intro E _ _ _ H _ I M _ _ _ _ _ _ _ _ _ _ a da c g _
  refine ⟨1,zero_lt_one,?_⟩
  intro h _ F hF
  let hr (q : ↥F) : 1 ≤ (q.val : ℝ) := (hF q.val q.property).le
  obtain ⟨S,Href,hS,hHref,select⟩ := select_marked_windows g h hr
  refine ⟨S,Href,hS,hHref,?_⟩
  intro C D L V δ τ hC hD hL hV hδ δle hτ
  obtain ⟨η,A,U,hη,ηle,hA,hU,walls⟩ := select C D L V δ τ hC hD hL hV hδ δle hτ
  refine ⟨η,A,U,hη,ηle,hA,hU,?_⟩
  intro κ hκ
  obtain ⟨σ,p,B₀,hσκ,hB₀,balls⟩ := walls κ hκ
  refine ⟨presentedWallBound p hσκ,B₀,hB₀,?_⟩
  intro B hB
  obtain ⟨R,n₀,hR,windows⟩ := balls B hB
  refine ⟨R,n₀,hR,?_⟩
  intro n hn b hb
  obtain ⟨m,small,marked⟩ := windows n hn b hb
  exact ⟨presentedModel g h hr L η n p m D B hσκ,
    presentedModel_small g h hr L η n p m D B hσκ small,marked⟩
