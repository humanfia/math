import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__PIC2__ode_invariant
import Submission.Obl.SphereFlow__PIC2__pinching_set
import Submission.Obl.SphereFlow__PIC2__curvature_compact
import Submission.Obl.SphereFlow__pic2_rounding.B.SphereFlow__pinching_set_convergence
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.pic2_rounding`

Brendle–Schoen (JAMS 2009), Theorem 3, assembled from its four ingredients:

* `SphereFlow.PIC2.curvature_compact`: the frame curvature tensors
  `g₀(curv cov X_i X_j X_l x, X_k x)` of the given metric form a compact set `K` of algebraic,
  strictly PIC2 tensors;
* `SphereFlow.PIC2.ode_invariant`: the PIC2 cone is invariant under Hamilton's ODE
  `R' = Q(R)`;
* `SphereFlow.PIC2.pinching_set`: given that invariance, `K` lies in a pinching set `F`
  (closed, convex, `O(n)`-invariant, ODE-invariant, asymptotically pinched);
* `SphereFlow.pinching_set_convergence`: Ricci flow from a metric whose curvature lies in a
  pinching set converges, on each component, to constant positive curvature.

The proof below only chains them: `K` from the first, `F ⊇ K` from the third applied to the
second at `n = finrank ℝ E`, and the fourth applied to `F`.
-/

theorem Submission.SphereFlow.pic2_rounding : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [ModelWithCorners.Boundaryless I] [T2Space M] [CompactSpace M] (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _)), 4 ≤ Module.finrank ℝ E → ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)) → ∀ (cov : CovariantDerivative I E (TangentSpace I : M → Type _)), CovariantDerivative.ContMDiffCovariantDerivative cov ((⊤ : ℕ∞) : WithTop ℕ∞) → cov.torsion = 0 → @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk g₀) cov → (∀ (X : Fin 4 → (x : M) → TangentSpace I x), (∀ i : Fin 4, ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X i x))) → ∀ (x : M), (∀ i j : Fin 4, g₀.inner x (X i x) (X j x) = if i = j then (1 : ℝ) else (0 : ℝ)) → ∀ (a b : ℝ), a ∈ Set.Icc (-1 : ℝ) 1 → b ∈ Set.Icc (-1 : ℝ) 1 → 0 < g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov (X 0) (X 2) (X 2) x) (X 0 x) + a ^ 2 * g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov (X 0) (X 3) (X 3) x) (X 0 x) + b ^ 2 * g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov (X 1) (X 2) (X 2) x) (X 1 x) + a ^ 2 * b ^ 2 * g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov (X 1) (X 3) (X 3) x) (X 1 x) - 2 * a * b * g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov (X 0) (X 1) (X 3) x) (X 2 x)) → ∃ (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (cov' : CovariantDerivative I E (TangentSpace I : M → Type _)) (κ : M → ℝ), (∀ (X Y : (x : M) → TangentSpace I x), ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiff I (modelWithCornersSelf ℝ ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => g.inner x (X x) (Y x))) ∧ cov'.torsion = 0 ∧ @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk g) cov' ∧ IsLocallyConstant κ ∧ (∀ x : M, 0 < κ x) ∧ (∀ (X Y : (x : M) → TangentSpace I x), ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ∀ (x : M), g.inner x (LeanEval.Geometry.SphereTheorem.curv cov' X Y Y x) (X x) = κ x * (g.inner x (X x) (X x) * g.inner x (Y x) (Y x) - (g.inner x (X x) (Y x)) ^ 2)) := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ g₀ hn hg₀ cov hcov htor hmet hpic
  obtain ⟨K, hK, hKpic, hKcurv⟩ :=
    Submission.SphereFlow.PIC2.curvature_compact g₀ hn hg₀ cov hcov htor hmet hpic
  obtain ⟨F, hKF, hFclosed, hFconvex, hFO, hFode, hFpinch⟩ :=
    Submission.SphereFlow.PIC2.pinching_set Submission.SphereFlow.PIC2.ode_invariant
      (Module.finrank ℝ E) hn K hK hKpic
  exact Submission.Obl.SphereFlow__pic2_rounding.B.SphereFlow.pinching_set_convergence g₀ hn hg₀ cov hcov htor hmet hpic F hFclosed
    hFconvex hFO hFode hFpinch (fun X hX x hXx => hKF (hKcurv X hX x hXx))
