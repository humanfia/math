import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation.Assembly
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.SurfaceParabolic.bounded_continuation`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/SphereFlow__SurfaceParabolic__bounded_continuation/`
belong to this obligation.
-/

theorem Submission.SphereFlow.SurfaceParabolic.bounded_continuation : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [ModelWithCorners.Boundaryless I] [T2Space M] [CompactSpace M] [ConnectedSpace M] (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _)), Module.finrank ℝ E = 2 → ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)) → ∀ (cov : CovariantDerivative I E (TangentSpace I : M → Type _)), CovariantDerivative.ContMDiffCovariantDerivative cov ((⊤ : ℕ∞) : WithTop ℕ∞) → cov.torsion = 0 → @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk g₀) cov → ∀ (k : ℝ) (phi : M → ℝ), ContMDiff I (modelWithCornersSelf ℝ ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) phi → (fun (P : WithTop ℝ → (ℝ → M → ℝ) → Prop) => ∀ (T : WithTop ℝ) (w : ℝ → M → ℝ), 0 < T → T ≠ ⊤ → P T w → (∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < T → ∀ x : M, |w t x| ≤ C) → ∃ (S : WithTop ℝ) (v : ℝ → M → ℝ), T < S ∧ P S v ∧ (∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < T → ∀ x : M, v t x = w t x)) (fun (T : WithTop ℝ) (w : ℝ → M → ℝ) => ContinuousOn (fun p : ℝ × M => w p.1 p.2) {p : ℝ × M | 0 ≤ p.1 ∧ (p.1 : WithTop ℝ) < T} ∧ ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I) (modelWithCornersSelf ℝ ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × M => w p.1 p.2) {p : ℝ × M | 0 < p.1 ∧ (p.1 : WithTop ℝ) < T} ∧ (∀ x : M, w 0 x = phi x) ∧ (∀ t : ℝ, 0 < t → (t : WithTop ℝ) < T → ∀ (X Y : (x : M) → TangentSpace I x), ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ∀ (x : M), g₀.inner x (X x) (X x) = (1 : ℝ) → g₀.inner x (Y x) (Y x) = (1 : ℝ) → g₀.inner x (X x) (Y x) = (0 : ℝ) → HasDerivAt (fun s : ℝ => w s x) (k + Real.exp (-2 * w t x) * (((mvfderiv I (fun y : M => mvfderiv I (w t) y (X y)) x (X x) - mvfderiv I (w t) x (cov X x (X x))) + (mvfderiv I (fun y : M => mvfderiv I (w t) y (Y y)) x (Y x) - mvfderiv I (w t) x (cov Y x (Y x)))) - g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x))) t)) := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ _ g₀ hdim hg cov hcov htor hmet k phi
    hphi T w hT hTfinite hw hb
  obtain ⟨T, rfl⟩ := WithTop.ne_top_iff_exists.mp hTfinite
  obtain ⟨C, hC⟩ := hb
  obtain ⟨S, v, hTS, hv, hagree⟩ :=
    Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation.continuation_real
      g₀ hdim hg cov hcov htor hmet k phi hphi (WithTop.coe_pos.mp hT) hw
      (fun t ht htT x => hC t ht (WithTop.coe_lt_coe.mpr htT) x)
  exact ⟨S, v, hTS, hv, fun t ht htT x => hagree t ht (WithTop.coe_lt_coe.mp htT) x⟩
