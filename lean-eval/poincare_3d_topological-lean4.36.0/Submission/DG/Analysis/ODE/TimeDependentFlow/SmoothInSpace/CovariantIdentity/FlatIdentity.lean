-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/ODE/TimeDependentFlow/SmoothInSpace/CovariantIdentity/FlatToCovariant.lean, DifferentialGeometry/Analysis/ODE/TimeDependentFlow/SmoothInSpace/CovariantIdentity/LocalFlow.lean, DifferentialGeometry/Analysis/ODE/TimeDependentFlow/SmoothInSpace/CovariantIdentity/ManifoldFlow.lean, DifferentialGeometry/Analysis/ODE/TimeDependentFlow/SmoothInSpace/CovariantIdentity/ConcreteFlow.lean, DifferentialGeometry/Analysis/ODE/TimeDependentFlow/SmoothInSpace/ChartOperator/ManifoldFlowOrbitReduction.lean, DifferentialGeometry/Analysis/ODE/TimeDependentFlow/SmoothInSpace/ChartOperator/ManifoldFlowOrbitODE.lean, DifferentialGeometry/Analysis/ODE/TimeDependentFlow/SmoothInSpace/CovariantIdentity/FlatIdentity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.ODE.TimeDependentFlow.SmoothInSpace.ChartOperator.ConventionBridge
import Submission.DG.Geometry.Connection.LeviCivita.Christoffel.CorrectionAtBasepoint

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/ODE/TimeDependentFlow/SmoothInSpace/CovariantIdentity/FlatToCovariant.lean ======
section

open DifferentialGeometry.Geometry.Connection

noncomputable section

namespace DifferentialGeometry.Analysis.ODE

open Set Function Bundle
open scoped Manifold Topology ContDiff

open DifferentialGeometry.Integral.Measure

section Decomposition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

def movingTrivCorrection (α : M) (X : Π y : M, TangentSpace I y) (w : E) : E :=
  (fderiv ℝ (fun z => chartMovingTriv (I := I) α z) (extChartAt I α α) w)
    (chartRawRepr (I := I) α X (extChartAt I α α))

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
    [T2Space M] [BoundarylessManifold I M] in
private lemma trivToE_basepoint_apply (α : M) (v : TangentSpace I α) :
    trivToE (I := I) α α v = v := by
  have hcore : trivToE (I := I) α α =
      (tangentBundleCore I M).coordChange (achart H α) (achart H α) α :=
    TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (I := I) (M := M)
      (b₀ := α) (b := α) (mem_chart_source H α)
  rw [hcore]
  exact (tangentBundleCore I M).coordChange_self (achart H α) α
    (by rw [tangentBundleCore_baseSet]; exact mem_chart_source H α) v

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
theorem chartLeviCivitaInnerCLM_basepoint_eq_rawFderiv_add_corrections
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Π y : M, TangentSpace I y) (w : TangentSpace I α)
    (hRdiff : DifferentiableAt ℝ (chartRawRepr (I := I) α X) (extChartAt I α α))
    (hCdiff : DifferentiableAt ℝ
      (fun z => chartMovingTriv (I := I) α z) (extChartAt I α α)) :
    chartLeviCivitaInnerCLM (I := I) g α X α w
      = fderiv ℝ (chartRawRepr (I := I) α X) (extChartAt I α α)
          (trivToE (I := I) α α w)
        + movingTrivCorrection (I := I) α X (trivToE (I := I) α α w)
        + christoffelCorrection (I := I) g α α
            (chartESectionRepr (I := I) α X α) w := by
  classical
  rw [chartLeviCivitaInnerCLM_apply]
  rw [chartLeviCivita_flat_summand_eq_rawRepr (I := I) α X
    (trivToE (I := I) α α w) hRdiff hCdiff]
  rw [movingTrivCorrection]

end Decomposition

section Reconstruction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem hQinner_of_flat_value_and_corrections
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    (t : ℝ) (x : M) (v : TangentSpace I x)
    (Q : E →L[ℝ] E) (Dchart' : E →L[ℝ] E) (d : E)
    (hRdiff : DifferentiableAt ℝ
      (chartRawRepr (I := I) (Φ_fam t x) (X : ∀ y : M, TangentSpace I y))
      (extChartAt I (Φ_fam t x) (Φ_fam t x)))
    (hCdiff : DifferentiableAt ℝ
      (fun z => chartMovingTriv (I := I) (Φ_fam t x) z)
      (extChartAt I (Φ_fam t x) (Φ_fam t x)))
    (hcov : Q (Dchart' d)
      = -trivFromE (I := I) (Φ_fam t x) (Φ_fam t x)
          (fderiv ℝ (chartRawRepr (I := I) (Φ_fam t x)
              (X : ∀ y : M, TangentSpace I y))
            (extChartAt I (Φ_fam t x) (Φ_fam t x))
            (mfderiv I I (Φ_fam t : M → M) x v))
        - trivFromE (I := I) (Φ_fam t x) (Φ_fam t x)
            (movingTrivCorrection (I := I) (Φ_fam t x)
              (X : ∀ y : M, TangentSpace I y)
              (mfderiv I I (Φ_fam t : M → M) x v))
        - trivFromE (I := I) (Φ_fam t x) (Φ_fam t x)
            (christoffelCorrection (I := I) g (Φ_fam t x) (Φ_fam t x)
              (chartESectionRepr (I := I) (Φ_fam t x)
                (X : ∀ y : M, TangentSpace I y) (Φ_fam t x))
              (mfderiv I I (Φ_fam t : M → M) x v))) :
    Q (Dchart' d)
      = -trivFromE (I := I) (Φ_fam t x) (Φ_fam t x)
          (chartLeviCivitaInnerCLM (I := I) g (Φ_fam t x)
            (X : ∀ y : M, TangentSpace I y) (Φ_fam t x)
            (mfderiv I I (Φ_fam t : M → M) x v)) := by
  classical
  set α := Φ_fam t x with hα
  set w : TangentSpace I α := mfderiv I I (Φ_fam t : M → M) x v with hw
  have hdecomp :
      chartLeviCivitaInnerCLM (I := I) g α (X : ∀ y : M, TangentSpace I y) α w
        = fderiv ℝ (chartRawRepr (I := I) α (X : ∀ y : M, TangentSpace I y))
            (extChartAt I α α) (trivToE (I := I) α α w)
          + movingTrivCorrection (I := I) α (X : ∀ y : M, TangentSpace I y)
              (trivToE (I := I) α α w)
          + christoffelCorrection (I := I) g α α
              (chartESectionRepr (I := I) α (X : ∀ y : M, TangentSpace I y) α) w :=
    chartLeviCivitaInnerCLM_basepoint_eq_rawFderiv_add_corrections (I := I) g α
      (X : ∀ y : M, TangentSpace I y) w hRdiff hCdiff
  rw [trivToE_basepoint_apply (I := I) α w] at hdecomp
  rw [hcov, hdecomp, map_add, map_add, neg_add, neg_add]
  abel

end Reconstruction

section Producer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem rawVariationalIdentity_of_flatChartFderiv_eventuallyEq
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    (t : ℝ) (x : M) (v : TangentSpace I x)
    (Q : E →L[ℝ] E) (d : E)
    {Dchart : ℝ → (E →L[ℝ] E)} {Dchart' : E →L[ℝ] E}
    (hDchart : HasDerivAt Dchart Dchart' t)
    (hcontAt : ContinuousAt (fun s : ℝ => (Φ_fam s : M → M) x) t)
    (hwitness : (fun s : ℝ =>
        trivFromE (I := I) (Φ_fam t x) ((Φ_fam s : M → M) x)
          (mfderiv I 𝓘(ℝ, E)
            (fun y => extChartAt I (Φ_fam t x) ((Φ_fam s : M → M) y)) x v))
      =ᶠ[𝓝 t] (fun s : ℝ => Q (Dchart s d)))
    (hRdiff : DifferentiableAt ℝ
      (chartRawRepr (I := I) (Φ_fam t x) (X : ∀ y : M, TangentSpace I y))
      (extChartAt I (Φ_fam t x) (Φ_fam t x)))
    (hCdiff : DifferentiableAt ℝ
      (fun z => chartMovingTriv (I := I) (Φ_fam t x) z)
      (extChartAt I (Φ_fam t x) (Φ_fam t x)))
    (hcov : Q (Dchart' d)
      = -trivFromE (I := I) (Φ_fam t x) (Φ_fam t x)
          (fderiv ℝ (chartRawRepr (I := I) (Φ_fam t x)
              (X : ∀ y : M, TangentSpace I y))
            (extChartAt I (Φ_fam t x) (Φ_fam t x))
            (mfderiv I I (Φ_fam t : M → M) x v))
        - trivFromE (I := I) (Φ_fam t x) (Φ_fam t x)
            (movingTrivCorrection (I := I) (Φ_fam t x)
              (X : ∀ y : M, TangentSpace I y)
              (mfderiv I I (Φ_fam t : M → M) x v))
        - trivFromE (I := I) (Φ_fam t x) (Φ_fam t x)
            (christoffelCorrection (I := I) g (Φ_fam t x) (Φ_fam t x)
              (chartESectionRepr (I := I) (Φ_fam t x)
                (X : ∀ y : M, TangentSpace I y) (Φ_fam t x))
              (mfderiv I I (Φ_fam t : M → M) x v))) :
    RawVariationalIdentity (I := I) g X Φ_fam t x v := by
  have hQinner :
      Q (Dchart' d)
        = -trivFromE (I := I) (Φ_fam t x) (Φ_fam t x)
            (chartLeviCivitaInnerCLM (I := I) g (Φ_fam t x)
              (X : ∀ y : M, TangentSpace I y) (Φ_fam t x)
              (mfderiv I I (Φ_fam t : M → M) x v)) :=
    hQinner_of_flat_value_and_corrections (I := I) g X Φ_fam t x v Q Dchart' d
      hRdiff hCdiff hcov
  exact rawVariationalIdentity_of_chartFderiv_eventuallyEq (I := I) g X Φ_fam t x v Q d
    hDchart hcontAt hwitness hQinner

end Producer

end DifferentialGeometry.Analysis.ODE
end
end
-- ====== end DifferentialGeometry/Analysis/ODE/TimeDependentFlow/SmoothInSpace/CovariantIdentity/FlatToCovariant.lean ======

-- ====== begin DifferentialGeometry/Analysis/ODE/TimeDependentFlow/SmoothInSpace/CovariantIdentity/LocalFlow.lean ======
section

open DifferentialGeometry.Geometry.Connection

noncomputable section

namespace DifferentialGeometry.Analysis.ODE

open Set Function Bundle
open scoped Manifold Topology ContDiff

open DifferentialGeometry.Integral.Measure

section Reconciliation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem chartTrivRepr_fderiv_eq_rawFderiv_add_movingTriv
    (α : M) (X : Π y : M, TangentSpace I y) (w : E)
    (hR : DifferentiableAt ℝ (chartRawRepr (I := I) α X) (extChartAt I α α))
    (hC : DifferentiableAt ℝ (fun z => chartMovingTriv (I := I) α z) (extChartAt I α α)) :
    fderiv ℝ (chartTrivRepr (I := I) α X) (extChartAt I α α) w
      = fderiv ℝ (chartRawRepr (I := I) α X) (extChartAt I α α) w
        + movingTrivCorrection (I := I) α X w := by
  rw [chartTrivRepr_fderiv_eq (I := I) α X w hR hC, movingTrivCorrection]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem flatLinearization_eq_rawFderiv_add_movingTriv
    (α : M) (X : Π y : M, TangentSpace I y) (w : E)
    (hR : DifferentiableAt ℝ (chartRawRepr (I := I) α X) (extChartAt I α α))
    (hC : DifferentiableAt ℝ (fun z => chartMovingTriv (I := I) α z) (extChartAt I α α)) :
    fderiv ℝ (fun z => -(chartTrivRepr (I := I) α X z)) (extChartAt I α α) w
      = -(fderiv ℝ (chartRawRepr (I := I) α X) (extChartAt I α α) w
          + movingTrivCorrection (I := I) α X w) := by
  rw [fderiv_fun_neg, neg_apply]
  rw [chartTrivRepr_fderiv_eq_rawFderiv_add_movingTriv (I := I) α X w hR hC]

end Reconciliation

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem hcov_of_flatTrivPart_and_movingTrivResidual
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    (t : ℝ) (x : M) (v : TangentSpace I x)
    (Q : E →L[ℝ] E) (Dchart' : E →L[ℝ] E) (d : E)
    (hRdiff : DifferentiableAt ℝ
      (chartRawRepr (I := I) (Φ_fam t x) (X : ∀ y : M, TangentSpace I y))
      (extChartAt I (Φ_fam t x) (Φ_fam t x)))
    (hCdiff : DifferentiableAt ℝ
      (fun z => chartMovingTriv (I := I) (Φ_fam t x) z)
      (extChartAt I (Φ_fam t x) (Φ_fam t x)))
    (hsplit : Q (Dchart' d)
      = -trivFromE (I := I) (Φ_fam t x) (Φ_fam t x)
            (fderiv ℝ (chartTrivRepr (I := I) (Φ_fam t x)
                (X : ∀ y : M, TangentSpace I y))
              (extChartAt I (Φ_fam t x) (Φ_fam t x))
              (mfderiv I I (Φ_fam t : M → M) x v))
        + (-trivFromE (I := I) (Φ_fam t x) (Φ_fam t x)
            (christoffelCorrection (I := I) g (Φ_fam t x) (Φ_fam t x)
              (chartESectionRepr (I := I) (Φ_fam t x)
                (X : ∀ y : M, TangentSpace I y) (Φ_fam t x))
              (mfderiv I I (Φ_fam t : M → M) x v)))) :
    Q (Dchart' d)
      = -trivFromE (I := I) (Φ_fam t x) (Φ_fam t x)
          (fderiv ℝ (chartRawRepr (I := I) (Φ_fam t x)
              (X : ∀ y : M, TangentSpace I y))
            (extChartAt I (Φ_fam t x) (Φ_fam t x))
            (mfderiv I I (Φ_fam t : M → M) x v))
        - trivFromE (I := I) (Φ_fam t x) (Φ_fam t x)
            (movingTrivCorrection (I := I) (Φ_fam t x)
              (X : ∀ y : M, TangentSpace I y)
              (mfderiv I I (Φ_fam t : M → M) x v))
        - trivFromE (I := I) (Φ_fam t x) (Φ_fam t x)
            (christoffelCorrection (I := I) g (Φ_fam t x) (Φ_fam t x)
              (chartESectionRepr (I := I) (Φ_fam t x)
                (X : ∀ y : M, TangentSpace I y) (Φ_fam t x))
              (mfderiv I I (Φ_fam t : M → M) x v)) := by
  classical
  have hAdecomp :
      fderiv ℝ (chartTrivRepr (I := I) (Φ_fam t x) (X : ∀ y : M, TangentSpace I y))
          (extChartAt I (Φ_fam t x) (Φ_fam t x))
          (mfderiv I I (Φ_fam t : M → M) x v)
        = fderiv ℝ (chartRawRepr (I := I) (Φ_fam t x)
              (X : ∀ y : M, TangentSpace I y))
            (extChartAt I (Φ_fam t x) (Φ_fam t x))
            (mfderiv I I (Φ_fam t : M → M) x v)
          + movingTrivCorrection (I := I) (Φ_fam t x)
              (X : ∀ y : M, TangentSpace I y)
              (mfderiv I I (Φ_fam t : M → M) x v) :=
    chartTrivRepr_fderiv_eq_rawFderiv_add_movingTriv (I := I) (Φ_fam t x)
      (X : ∀ y : M, TangentSpace I y) (mfderiv I I (Φ_fam t : M → M) x v) hRdiff hCdiff
  rw [hsplit, hAdecomp, map_add]
  abel

end

section Producer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem rawVariationalIdentity_of_isLocalFlow
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    (t : ℝ) (x : M) (v : TangentSpace I x)
    (Q : E →L[ℝ] E) (d : E)
    {Dchart : ℝ → (E →L[ℝ] E)} {Dchart' : E →L[ℝ] E}
    (hDchart : HasDerivAt Dchart Dchart' t)
    (hcontAt : ContinuousAt (fun s : ℝ => (Φ_fam s : M → M) x) t)
    (hwitness : (fun s : ℝ =>
        trivFromE (I := I) (Φ_fam t x) ((Φ_fam s : M → M) x)
          (mfderiv I 𝓘(ℝ, E)
            (fun y => extChartAt I (Φ_fam t x) ((Φ_fam s : M → M) y)) x v))
      =ᶠ[𝓝 t] (fun s : ℝ => Q (Dchart s d)))
    (hRdiff : DifferentiableAt ℝ
      (chartRawRepr (I := I) (Φ_fam t x) (X : ∀ y : M, TangentSpace I y))
      (extChartAt I (Φ_fam t x) (Φ_fam t x)))
    (hCdiff : DifferentiableAt ℝ
      (fun z => chartMovingTriv (I := I) (Φ_fam t x) z)
      (extChartAt I (Φ_fam t x) (Φ_fam t x)))
    (hsplit : Q (Dchart' d)
      = -trivFromE (I := I) (Φ_fam t x) (Φ_fam t x)
            (fderiv ℝ (chartTrivRepr (I := I) (Φ_fam t x)
                (X : ∀ y : M, TangentSpace I y))
              (extChartAt I (Φ_fam t x) (Φ_fam t x))
              (mfderiv I I (Φ_fam t : M → M) x v))
        + (-trivFromE (I := I) (Φ_fam t x) (Φ_fam t x)
            (christoffelCorrection (I := I) g (Φ_fam t x) (Φ_fam t x)
              (chartESectionRepr (I := I) (Φ_fam t x)
                (X : ∀ y : M, TangentSpace I y) (Φ_fam t x))
              (mfderiv I I (Φ_fam t : M → M) x v)))) :
    RawVariationalIdentity (I := I) g X Φ_fam t x v := by
  have hcov := hcov_of_flatTrivPart_and_movingTrivResidual (I := I) g X Φ_fam t x v
    Q Dchart' d hRdiff hCdiff hsplit
  exact rawVariationalIdentity_of_flatChartFderiv_eventuallyEq (I := I) g X Φ_fam t x v Q d
    hDchart hcontAt hwitness hRdiff hCdiff hcov

end Producer

end DifferentialGeometry.Analysis.ODE
end
end
-- ====== end DifferentialGeometry/Analysis/ODE/TimeDependentFlow/SmoothInSpace/CovariantIdentity/LocalFlow.lean ======

-- ====== begin DifferentialGeometry/Analysis/ODE/TimeDependentFlow/SmoothInSpace/CovariantIdentity/ManifoldFlow.lean ======
section

open DifferentialGeometry.Geometry.Connection

noncomputable section

namespace DifferentialGeometry.Analysis.ODE

open Set Function Bundle
open scoped Manifold Topology ContDiff

open DifferentialGeometry.Integral.Measure

section Connector

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem rawVariationalIdentity_of_manifoldFlowFamily
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    (t : ℝ) (x : M) (v : TangentSpace I x)
    (Q : E →L[ℝ] E) (d : E)
    {Dchart : ℝ → (E →L[ℝ] E)} {Dchart' : E →L[ℝ] E}
    (hcont : Continuous (fun s : ℝ => (Φ_fam s : M → M) x))
    (hDchart : HasDerivAt Dchart Dchart' t)
    (hwitness : (fun s : ℝ =>
        trivFromE (I := I) (Φ_fam t x) ((Φ_fam s : M → M) x)
          (mfderiv I 𝓘(ℝ, E)
            (fun y => extChartAt I (Φ_fam t x) ((Φ_fam s : M → M) y)) x v))
      =ᶠ[𝓝 t] (fun s : ℝ => Q (Dchart s d)))
    (hRdiff : DifferentiableAt ℝ
      (chartRawRepr (I := I) (Φ_fam t x) (X : ∀ y : M, TangentSpace I y))
      (extChartAt I (Φ_fam t x) (Φ_fam t x)))
    (hCdiff : DifferentiableAt ℝ
      (fun z => chartMovingTriv (I := I) (Φ_fam t x) z)
      (extChartAt I (Φ_fam t x) (Φ_fam t x)))
    (hsplit : Q (Dchart' d)
      = -trivFromE (I := I) (Φ_fam t x) (Φ_fam t x)
            (fderiv ℝ (chartTrivRepr (I := I) (Φ_fam t x)
                (X : ∀ y : M, TangentSpace I y))
              (extChartAt I (Φ_fam t x) (Φ_fam t x))
              (mfderiv I I (Φ_fam t : M → M) x v))
        + (-trivFromE (I := I) (Φ_fam t x) (Φ_fam t x)
            (christoffelCorrection (I := I) g (Φ_fam t x) (Φ_fam t x)
              (chartESectionRepr (I := I) (Φ_fam t x)
                (X : ∀ y : M, TangentSpace I y) (Φ_fam t x))
              (mfderiv I I (Φ_fam t : M → M) x v)))) :
    RawVariationalIdentity (I := I) g X Φ_fam t x v := by
  have hcontAt : ContinuousAt (fun s : ℝ => (Φ_fam s : M → M) x) t :=
    orbit_continuousAt_of_jointContinuous (I := I) Φ_fam t x hcont
  exact rawVariationalIdentity_of_isLocalFlow (I := I) g X Φ_fam t x v Q d
    hDchart hcontAt hwitness hRdiff hCdiff hsplit

end Connector

end DifferentialGeometry.Analysis.ODE
end
end
-- ====== end DifferentialGeometry/Analysis/ODE/TimeDependentFlow/SmoothInSpace/CovariantIdentity/ManifoldFlow.lean ======

-- ====== begin DifferentialGeometry/Analysis/ODE/TimeDependentFlow/SmoothInSpace/CovariantIdentity/ConcreteFlow.lean ======
section

open DifferentialGeometry.Geometry.Connection


noncomputable section

namespace DifferentialGeometry.Analysis.ODE

open Set Function Bundle
open scoped Manifold Topology ContDiff

open DifferentialGeometry.Integral.Measure

section Close

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

def flowOrbitChartTrivDerivOp (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M) (α x : M) (s : ℝ) : E →L[ℝ] E :=
  (trivFromE (I := I) α ((Φ_fam s : M → M) x)).comp
    (mfderiv I 𝓘(ℝ, E)
      (fun y => extChartAt I α ((Φ_fam s : M → M) y)) x)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
lemma chartCloseDop_apply
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M) (α x : M) (s : ℝ) (v : TangentSpace I x) :
    flowOrbitChartTrivDerivOp (I := I) Φ_fam α x s v
      = trivFromE (I := I) α ((Φ_fam s : M → M) x)
          (mfderiv I 𝓘(ℝ, E)
            (fun y => extChartAt I α ((Φ_fam s : M → M) y)) x v) := by
  rfl

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
theorem mfderiv_flowOrbit_eventuallyEq_flowOrbitChartTrivDerivOp
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M) (t : ℝ) (x : M) (v : TangentSpace I x) :
    (fun s : ℝ =>
        trivFromE (I := I) (Φ_fam t x) ((Φ_fam s : M → M) x)
          (mfderiv I 𝓘(ℝ, E)
            (fun y => extChartAt I (Φ_fam t x) ((Φ_fam s : M → M) y)) x v))
      =ᶠ[𝓝 t] (fun s : ℝ =>
        (ContinuousLinearMap.id ℝ E)
          (flowOrbitChartTrivDerivOp (I := I) Φ_fam (Φ_fam t x) x s v)) := by
  refine Filter.Eventually.of_forall (fun s => ?_)
  simp only [ContinuousLinearMap.id_apply]
  exact (chartCloseDop_apply (I := I) Φ_fam (Φ_fam t x) x s v).symm

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem rawVariationalIdentity_of_manifoldFlowFamily_chartClose
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    (t : ℝ) (x : M) (v : TangentSpace I x)
    {Dchart' : E →L[ℝ] E}
    (hcont : Continuous (fun s : ℝ => (Φ_fam s : M → M) x))
    (hDchart : HasDerivAt (flowOrbitChartTrivDerivOp (I := I) Φ_fam (Φ_fam t x) x) Dchart' t)
    (hRdiff : DifferentiableAt ℝ
      (chartRawRepr (I := I) (Φ_fam t x) (X : ∀ y : M, TangentSpace I y))
      (extChartAt I (Φ_fam t x) (Φ_fam t x)))
    (hCdiff : DifferentiableAt ℝ
      (fun z => chartMovingTriv (I := I) (Φ_fam t x) z)
      (extChartAt I (Φ_fam t x) (Φ_fam t x)))
    (hsplit : (ContinuousLinearMap.id ℝ E) (Dchart' v)
      = -trivFromE (I := I) (Φ_fam t x) (Φ_fam t x)
            (fderiv ℝ (chartTrivRepr (I := I) (Φ_fam t x)
                (X : ∀ y : M, TangentSpace I y))
              (extChartAt I (Φ_fam t x) (Φ_fam t x))
              (mfderiv I I (Φ_fam t : M → M) x v))
        + (-trivFromE (I := I) (Φ_fam t x) (Φ_fam t x)
            (christoffelCorrection (I := I) g (Φ_fam t x) (Φ_fam t x)
              (chartESectionRepr (I := I) (Φ_fam t x)
                (X : ∀ y : M, TangentSpace I y) (Φ_fam t x))
              (mfderiv I I (Φ_fam t : M → M) x v)))) :
    RawVariationalIdentity (I := I) g X Φ_fam t x v :=
  rawVariationalIdentity_of_manifoldFlowFamily (I := I) g X Φ_fam t x v
    (ContinuousLinearMap.id ℝ E) v hcont hDchart
    (mfderiv_flowOrbit_eventuallyEq_flowOrbitChartTrivDerivOp (I := I) Φ_fam t x v) hRdiff hCdiff
      hsplit

end Close

end DifferentialGeometry.Analysis.ODE
end
end
-- ====== end DifferentialGeometry/Analysis/ODE/TimeDependentFlow/SmoothInSpace/CovariantIdentity/ConcreteFlow.lean ======

-- ====== begin DifferentialGeometry/Analysis/ODE/TimeDependentFlow/SmoothInSpace/ChartOperator/ManifoldFlowOrbitReduction.lean ======
section

open DifferentialGeometry.Geometry.Connection

noncomputable section

namespace DifferentialGeometry.Analysis.ODE

open Set Function Bundle Filter
open scoped Manifold Topology ContDiff

open DifferentialGeometry.Integral.Measure

section OrbitReduction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
theorem chartCloseDop_apply_eq_mfderiv
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M) (α x : M) (s : ℝ) (v : TangentSpace I x)
    (hsrc : (Φ_fam s : M → M) x ∈ (chartAt H α).source) :
    flowOrbitChartTrivDerivOp (I := I) Φ_fam α x s v = mfderiv I I (Φ_fam s : M → M) x v := by
  have hF : MDifferentiableAt I I (Φ_fam s : M → M) x :=
    flowFamily_mdifferentiableAt_fixed_time (I := I) Φ_fam s x
  rw [chartCloseDop_apply]
  exact (mfderiv_flow_eq_chartFderiv_apply (I := I) (Φ_fam s : M → M) α v hF hsrc).symm

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
theorem chartCloseDop_basepoint_apply_eq_mfderiv
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M) (t : ℝ) (x : M) (v : TangentSpace I x) :
    flowOrbitChartTrivDerivOp (I := I) Φ_fam (Φ_fam t x) x t v
      = mfderiv I I (Φ_fam t : M → M) x v :=
  chartCloseDop_apply_eq_mfderiv (I := I) Φ_fam (Φ_fam t x) x t v (mem_chart_source H _)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
theorem chartCloseDop_eventuallyEq_mfderiv_orbit
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M) (t : ℝ) (x : M) (v : TangentSpace I x)
    (hcontAt : ContinuousAt (fun s : ℝ => (Φ_fam s : M → M) x) t) :
    (fun s : ℝ => flowOrbitChartTrivDerivOp (I := I) Φ_fam (Φ_fam t x) x s v)
      =ᶠ[𝓝 t] (fun s : ℝ => mfderiv I I (Φ_fam s : M → M) x v) := by
  have hmem : ∀ᶠ s : ℝ in 𝓝 t,
      (Φ_fam s : M → M) x ∈ (chartAt H (Φ_fam t x)).source :=
    flow_orbit_eventually_mem_chartAt_source (I := I) Φ_fam t x hcontAt
  filter_upwards [hmem] with s hs
  exact chartCloseDop_apply_eq_mfderiv (I := I) Φ_fam (Φ_fam t x) x s v hs

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] [T2Space M] in
theorem rawVariationalIdentity_iff_hasDerivAt_chartCloseDop
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    (t : ℝ) (x : M) (v : TangentSpace I x)
    (hcontAt : ContinuousAt (fun s : ℝ => (Φ_fam s : M → M) x) t) :
    RawVariationalIdentity (I := I) g X Φ_fam t x v
      ↔ HasDerivAt (fun s : ℝ => flowOrbitChartTrivDerivOp (I := I) Φ_fam (Φ_fam t x) x s v)
          (-(LeviCivita (I := I) g) (X : ∀ x : M, TangentSpace I x) (Φ_fam t x)
            (mfderiv I I (Φ_fam t : M → M) x v)) t := by
  unfold RawVariationalIdentity
  exact (Filter.EventuallyEq.hasDerivAt_iff
    (chartCloseDop_eventuallyEq_mfderiv_orbit (I := I) Φ_fam t x v hcontAt)).symm

end OrbitReduction

end DifferentialGeometry.Analysis.ODE
end
end
-- ====== end DifferentialGeometry/Analysis/ODE/TimeDependentFlow/SmoothInSpace/ChartOperator/ManifoldFlowOrbitReduction.lean ======

-- ====== begin DifferentialGeometry/Analysis/ODE/TimeDependentFlow/SmoothInSpace/ChartOperator/ManifoldFlowOrbitODE.lean ======
section

open DifferentialGeometry.Geometry.Connection


noncomputable section

namespace DifferentialGeometry.Analysis.ODE

open Set Function Bundle Filter
open scoped Manifold Topology ContDiff

open DifferentialGeometry.Integral.Measure

section OrbitODE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

def chartCloseTriv (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M) (α x : M) (s : ℝ) : E →L[ℝ] E :=
  trivFromE (I := I) α ((Φ_fam s : M → M) x)

def chartCloseFderiv (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M) (α x : M) (s : ℝ) : E →L[ℝ] E :=
  mfderiv I 𝓘(ℝ, E) (fun y => extChartAt I α ((Φ_fam s : M → M) y)) x

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
lemma chartCloseDop_eq_comp
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M) (α x : M) (s : ℝ) :
    flowOrbitChartTrivDerivOp (I := I) Φ_fam α x s
      = (chartCloseTriv (I := I) Φ_fam α x s).comp
          (chartCloseFderiv (I := I) Φ_fam α x s) :=
  rfl

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
lemma chartCloseTriv_basepoint
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M) (t : ℝ) (x : M) (w : E) :
    chartCloseTriv (I := I) Φ_fam (Φ_fam t x) x t w = w := by
  classical
  unfold chartCloseTriv
  set α : M := Φ_fam t x with hα
  have hcore : trivFromE (I := I) α α
      = (tangentBundleCore I M).coordChange (achart H α) (achart H α) α :=
    TangentBundle.symmL_trivializationAt_eq_core (I := I) (M := M)
      (b₀ := α) (b := α) (mem_chart_source H α)
  rw [hcore]
  exact (tangentBundleCore I M).coordChange_self (achart H α) α
    (by rw [tangentBundleCore_baseSet]; exact mem_chart_source H α) w

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
theorem chartCloseDop_hasDerivAt_clm_comp
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M) (α x : M) (t : ℝ)
    {T' P' : E →L[ℝ] E}
    (hT : HasDerivAt (chartCloseTriv (I := I) Φ_fam α x) T' t)
    (hP : HasDerivAt (chartCloseFderiv (I := I) Φ_fam α x) P' t) :
    HasDerivAt (flowOrbitChartTrivDerivOp (I := I) Φ_fam α x)
      (T'.comp (chartCloseFderiv (I := I) Φ_fam α x t)
        + (chartCloseTriv (I := I) Φ_fam α x t).comp P') t := by
  have hcomp : (fun s : ℝ =>
        (chartCloseTriv (I := I) Φ_fam α x s).comp
          (chartCloseFderiv (I := I) Φ_fam α x s))
      = flowOrbitChartTrivDerivOp (I := I) Φ_fam α x := by
    funext s
    exact (chartCloseDop_eq_comp (I := I) Φ_fam α x s).symm
  have := hT.clm_comp hP
  rwa [hcomp] at this

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
theorem chartCloseDop_deriv_basepoint_apply
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M) (t : ℝ) (x : M) (v : TangentSpace I x)
    (T' P' : E →L[ℝ] E) :
    (T'.comp (chartCloseFderiv (I := I) Φ_fam (Φ_fam t x) x t)
        + (chartCloseTriv (I := I) Φ_fam (Φ_fam t x) x t).comp P') v
      = T' (mfderiv I I (Φ_fam t : M → M) x v) + P' v := by
  classical
  let w : E := v
  let z : E := mfderiv I I (Φ_fam t : M → M) x v
  change (T'.comp (chartCloseFderiv (I := I) Φ_fam (Φ_fam t x) x t)
      + (chartCloseTriv (I := I) Φ_fam (Φ_fam t x) x t).comp P') w =
    T' z + P' w
  rw [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply]
  rw [chartCloseTriv_basepoint (I := I) Φ_fam t x (P' w)]
  have hPv : chartCloseFderiv (I := I) Φ_fam (Φ_fam t x) x t w = z := by
    have hdop : flowOrbitChartTrivDerivOp (I := I) Φ_fam (Φ_fam t x) x t w
        = chartCloseFderiv (I := I) Φ_fam (Φ_fam t x) x t w := by
      rw [chartCloseDop_apply]
      exact chartCloseTriv_basepoint (I := I) Φ_fam t x
        (chartCloseFderiv (I := I) Φ_fam (Φ_fam t x) x t w)
    rw [← hdop]
    have hbase := chartCloseDop_basepoint_apply_eq_mfderiv (I := I) Φ_fam t x v
    change flowOrbitChartTrivDerivOp (I := I) Φ_fam (Φ_fam t x) x t w = z at hbase
    exact hbase
  rw [hPv]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem rawVariationalIdentity_of_orbitODE_factors
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    (t : ℝ) (x : M) (v : TangentSpace I x)
    {T' P' : E →L[ℝ] E}
    (hT : HasDerivAt (chartCloseTriv (I := I) Φ_fam (Φ_fam t x) x) T' t)
    (hP : HasDerivAt (chartCloseFderiv (I := I) Φ_fam (Φ_fam t x) x) P' t)
    (hcont : Continuous (fun s : ℝ => (Φ_fam s : M → M) x))
    (hRdiff : DifferentiableAt ℝ
      (chartRawRepr (I := I) (Φ_fam t x) (X : ∀ y : M, TangentSpace I y))
      (extChartAt I (Φ_fam t x) (Φ_fam t x)))
    (hCdiff : DifferentiableAt ℝ
      (fun z => chartMovingTriv (I := I) (Φ_fam t x) z)
      (extChartAt I (Φ_fam t x) (Φ_fam t x)))
    (hsplit : (T'.comp (chartCloseFderiv (I := I) Φ_fam (Φ_fam t x) x t)
        + (chartCloseTriv (I := I) Φ_fam (Φ_fam t x) x t).comp P') v
      = -trivFromE (I := I) (Φ_fam t x) (Φ_fam t x)
            (fderiv ℝ (chartTrivRepr (I := I) (Φ_fam t x)
                (X : ∀ y : M, TangentSpace I y))
              (extChartAt I (Φ_fam t x) (Φ_fam t x))
              (mfderiv I I (Φ_fam t : M → M) x v))
        + (-trivFromE (I := I) (Φ_fam t x) (Φ_fam t x)
            (christoffelCorrection (I := I) g (Φ_fam t x) (Φ_fam t x)
              (chartESectionRepr (I := I) (Φ_fam t x)
                (X : ∀ y : M, TangentSpace I y) (Φ_fam t x))
              (mfderiv I I (Φ_fam t : M → M) x v)))) :
    RawVariationalIdentity (I := I) g X Φ_fam t x v := by
  have hDchart := chartCloseDop_hasDerivAt_clm_comp (I := I) Φ_fam (Φ_fam t x) x t hT hP
  exact rawVariationalIdentity_of_manifoldFlowFamily_chartClose (I := I) g X Φ_fam t x v
    hcont hDchart hRdiff hCdiff hsplit

end OrbitODE

end DifferentialGeometry.Analysis.ODE
end
end
-- ====== end DifferentialGeometry/Analysis/ODE/TimeDependentFlow/SmoothInSpace/ChartOperator/ManifoldFlowOrbitODE.lean ======

-- ====== begin DifferentialGeometry/Analysis/ODE/TimeDependentFlow/SmoothInSpace/CovariantIdentity/FlatIdentity.lean ======
section



noncomputable section

namespace DifferentialGeometry.Analysis.ODE

open Set Function Bundle Filter
open scoped Manifold Topology ContDiff

open DifferentialGeometry.Integral.Measure

section FlatIdentity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

def RawVariationalIdentityFlat
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    (t : ℝ) (x : M) (v : TangentSpace I x) (T' P' : E →L[ℝ] E) : Prop :=
  HasDerivAt (fun s : ℝ => (mfderiv I I (Φ_fam s : M → M) x v : E))
    (T' (mfderiv I I (Φ_fam t : M → M) x v) + P' v) t

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
theorem rawVariationalIdentityFlat_iff_flat_value
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    (t : ℝ) (x : M) (v : TangentSpace I x) (T' P' : E →L[ℝ] E)
    (hcontAt : ContinuousAt (fun s : ℝ => (Φ_fam s : M → M) x) t) :
    RawVariationalIdentityFlat (I := I) Φ_fam t x v T' P'
      ↔ HasDerivAt (fun s : ℝ => flowOrbitChartTrivDerivOp (I := I) Φ_fam (Φ_fam t x) x s v)
          (T' (mfderiv I I (Φ_fam t : M → M) x v) + P' v) t := by
  unfold RawVariationalIdentityFlat
  exact (Filter.EventuallyEq.hasDerivAt_iff
    (chartCloseDop_eventuallyEq_mfderiv_orbit (I := I) Φ_fam t x v hcontAt)).symm

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
theorem rawVariationalIdentityFlat_of_orbitODE_factors
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    (t : ℝ) (x : M) (v : TangentSpace I x)
    {T' P' : E →L[ℝ] E}
    (hcontAt : ContinuousAt (fun s : ℝ => (Φ_fam s : M → M) x) t)
    (hT : HasDerivAt (chartCloseTriv (I := I) Φ_fam (Φ_fam t x) x) T' t)
    (hP : HasDerivAt (chartCloseFderiv (I := I) Φ_fam (Φ_fam t x) x) P' t) :
    RawVariationalIdentityFlat (I := I) Φ_fam t x v T' P' := by
  have hDchart := chartCloseDop_hasDerivAt_clm_comp (I := I) Φ_fam (Φ_fam t x) x t hT hP
  have hEvalv :
      HasDerivAt (fun s : ℝ => flowOrbitChartTrivDerivOp (I := I) Φ_fam (Φ_fam t x) x s v)
        ((T'.comp (chartCloseFderiv (I := I) Φ_fam (Φ_fam t x) x t)
            + (chartCloseTriv (I := I) Φ_fam (Φ_fam t x) x t).comp P') v) t := by
    have := (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp_hasDerivAt t hDchart
    exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  rw [chartCloseDop_deriv_basepoint_apply (I := I) Φ_fam t x v T' P'] at hEvalv
  exact (rawVariationalIdentityFlat_iff_flat_value (I := I) Φ_fam t x v T' P' hcontAt).2 hEvalv

end FlatIdentity

end DifferentialGeometry.Analysis.ODE
end
end
-- ====== end DifferentialGeometry/Analysis/ODE/TimeDependentFlow/SmoothInSpace/CovariantIdentity/FlatIdentity.lean ======
