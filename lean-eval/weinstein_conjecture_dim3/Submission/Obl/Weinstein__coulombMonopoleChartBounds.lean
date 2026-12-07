import Mathlib
import ChallengeDeps
import Submission.Lib.ContactMonopole
import Submission.Lib.FramedMonopole
import Submission.Lib.MonopoleVortices
import Submission.Obl.Weinstein__coulombMonopoleChartBounds.Embeddings
import Submission.Obl.Weinstein__coulombMonopoleChartBounds.CoulombOrderTwo

theorem Submission.Weinstein.coulombMonopoleChartBounds : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (H : Type*) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ENat) : WithTop ENat) M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] (a : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _) (c : Submission.Lib.ContactMonopole.BoxCover I M) (g : Submission.Lib.FramedMonopole.Background a c) (h : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _) (R A S : ℝ) (m : ℕ), ∃ C : ℝ, ∀ (s : ℝ) (u : Submission.Lib.FramedMonopole.Configuration I M), |s| ≤ R → Submission.Lib.FramedMonopole.Solves g h s u → (∀ x, g.frame.divergence (g.frame.components u.potential) x = 0) → MeasureTheory.integral g.vol (fun x => ∑ j : Fin 3, (g.frame.components u.potential x j) ^ 2) ≤ A → (∀ x, ‖u.spinor x‖ ≤ S) → ∀ (i : Fin c.size) (x : Submission.Lib.MonopoleVortices.BoxSpace), x ∈ Metric.closedBall (0 : Submission.Lib.MonopoleVortices.BoxSpace) 1 → ‖iteratedFDeriv ℝ m ((fun y => (g.frame.components u.potential y, u.spinor y)) ∘ c.chart i) x‖ ≤ C := by
  intro E _ _ _ H _ I M _ _ _ _ _ _ _ _ _ _ a c g h R A S m
  exact Submission.Obl.Weinstein__coulombMonopoleChartBounds.coulomb_chart_bounds_of_embeddings g h
    (Submission.Obl.Weinstein__coulombMonopoleChartBounds.productEmbeddings g) R A S m
