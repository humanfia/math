import Submission.Obl.SphereFlow__connected_rounding_assembly.Glue
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.connected_rounding_assembly`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.SphereFlow__connected_rounding_assembly`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/SphereFlow__connected_rounding_assembly/`
belong to this obligation.
-/

open Bundle Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__connected_rounding_assembly

theorem _root_.Submission.SphereFlow.connected_rounding_assembly : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [ModelWithCorners.Boundaryless I] [T2Space M] [CompactSpace M], (∀ (s : Set M) [ChartedSpace H s] [IsManifold I (⊤ : ℕ∞) s] [CompactSpace s] [ConnectedSpace s] (g₀ : Bundle.RiemannianMetric (TangentSpace I : s → Type _)), ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)) → ∀ (cov : CovariantDerivative I E (TangentSpace I : s → Type _)), CovariantDerivative.ContMDiffCovariantDerivative cov (⊤ : ℕ∞) → cov.torsion = 0 → @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I s _ _ _ (Bundle.RiemannianBundle.mk g₀) cov → (∀ (X Y : (x : s) → TangentSpace I x), ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Y x)) → ∀ x, g₀.inner x (X x) (X x) = 1 → g₀.inner x (Y x) (Y x) = 1 → g₀.inner x (X x) (Y x) = 0 → 0 < g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x)) → ∃ (g : Bundle.RiemannianMetric (TangentSpace I : s → Type _)) (cov' : CovariantDerivative I E (TangentSpace I : s → Type _)) (k : ℝ), ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)) ∧ CovariantDerivative.ContMDiffCovariantDerivative cov' (⊤ : ℕ∞) ∧ cov'.torsion = 0 ∧ @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I s _ _ _ (Bundle.RiemannianBundle.mk g) cov' ∧ 0 < k ∧ (∀ (X Y : (x : s) → TangentSpace I x), ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Y x)) → ∀ x, g.inner x (X x) (X x) = 1 → g.inner x (Y x) (Y x) = 1 → g.inner x (X x) (Y x) = 0 → g.inner x (LeanEval.Geometry.SphereTheorem.curv cov' X Y Y x) (X x) = k)) → ∀ (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _)), ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)) → ∀ (cov : CovariantDerivative I E (TangentSpace I : M → Type _)), CovariantDerivative.ContMDiffCovariantDerivative cov (⊤ : ℕ∞) → cov.torsion = 0 → @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk g₀) cov → (∀ (X Y : (x : M) → TangentSpace I x), ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Y x)) → ∀ x, g₀.inner x (X x) (X x) = 1 → g₀.inner x (Y x) (Y x) = 1 → g₀.inner x (X x) (Y x) = 0 → 0 < g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x)) → ∃ (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (cov' : CovariantDerivative I E (TangentSpace I : M → Type _)) (κ : M → ℝ), ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)) ∧ CovariantDerivative.ContMDiffCovariantDerivative cov' (⊤ : ℕ∞) ∧ cov'.torsion = 0 ∧ @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk g) cov' ∧ IsLocallyConstant κ ∧ (∀ x : M, 0 < κ x) ∧ (∀ (X Y : (x : M) → TangentSpace I x), ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Y x)) → ∀ x, g.inner x (X x) (X x) = 1 → g.inner x (Y x) (Y x) = 1 → g.inner x (X x) (Y x) = 0 → g.inner x (LeanEval.Geometry.SphereTheorem.curv cov' X Y Y x) (X x) = κ x) := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ hround g₀ hg₀ cov hc ht hm hp
  classical
  letI : LocallyConnectedSpace H := I.toHomeomorph.locallyConnectedSpace
  letI : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  letI (c : ConnectedComponents M) : CompactSpace (componentOpen c) := componentOpen_compact c
  letI (c : ConnectedComponents M) : ConnectedSpace (componentOpen c) := componentOpen_connected c
  have hcomp (c : ConnectedComponents M) :
      ∃ (g : RiemannianMetric (TangentSpace I : componentOpen c → Type _))
        (d : CovariantDerivative I E (TangentSpace I : componentOpen c → Type _)) (k : ℝ),
        ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
          (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)) ∧
        d.ContMDiffCovariantDerivative ∞ ∧ d.torsion = 0 ∧
        @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I
          (componentOpen c) _ _ _ ⟨g⟩ d ∧ 0 < k ∧
        ∀ (X Y : (x : componentOpen c) → TangentSpace I x),
          ContMDiff I I.tangent ∞ (T% X) → ContMDiff I I.tangent ∞ (T% Y) →
          ∀ x, g.inner x (X x) (X x) = 1 → g.inner x (Y x) (Y x) = 1 →
            g.inner x (X x) (Y x) = 0 →
            g.inner x (LeanEval.Geometry.SphereTheorem.curv d X Y Y x) (X x) = k := by
    let U := componentOpen c
    let g := restrictMetric U g₀
    let d := restrictCov U cov
    have hg := restrictMetric_smooth U (componentOpen_closed c) g₀ hg₀
    have hdt := restrictCov_torsion U cov ht
    have hdm := restrictCov_compatible U (componentOpen_closed c) g₀ hg₀ cov hm
    have hdc := Submission.SphereFlow.connection_regularity g hg d hdt hdm
    apply @hround (U : Set M) (inferInstanceAs (ChartedSpace H U))
      (inferInstanceAs (IsManifold I ∞ U)) (inferInstanceAs (CompactSpace U))
      (inferInstanceAs (ConnectedSpace U)) g hg d hdc hdt hdm
    intro X Y hX hY x hXX hYY hXY
    have hX' := contMDiff_extendField U (componentOpen_closed c) X hX
    have hY' := contMDiff_extendField U (componentOpen_closed c) Y hY
    have hh := hp (extendField U X) (extendField U Y) hX' hY' x.val
    simp only [extendField_val] at hh
    have hpositive := hh hXX hYY hXY
    have he := restrictCov_curv U cov hc (extendField U X) (extendField U Y) (extendField U Y)
      hX' hY' hY' x
    simp only [extendField_val] at he
    have hpair := congrArg (fun v : E ↦ g₀.inner x.val v (X x)) he
    exact hpair.symm ▸ hpositive
  choose G D k hG hD hT hMet hk hcurv using hcomp
  have hgs := glueMetric_smooth G hG
  have hdt := glueCov_torsion D hT
  have hdm := glueCov_compatible G D hG hMet
  refine ⟨glueMetric G, glueCov D, fun x ↦ k (ConnectedComponents.mk x), hgs,
    Submission.SphereFlow.connection_regularity _ hgs _ hdt hdm, hdt, hdm,
    component_curvature_locallyConstant k, fun x ↦ hk (ConnectedComponents.mk x), ?_⟩
  intro X Y hX hY x hXX hYY hXY
  let c := ConnectedComponents.mk x
  have h := hcurv c (fun y ↦ X y.val) (fun y ↦ Y y.val)
    (fun y ↦ (contMDiffAt_restrict_iff (componentOpen c) X y).mpr (hX y.val))
    (fun y ↦ (contMDiffAt_restrict_iff (componentOpen c) Y y).mpr (hY y.val))
    (componentPoint x) hXX hYY hXY
  have he := glueCov_curv D c X Y Y (componentPoint x)
    ((hX x).mdifferentiableAt (by simp)) ((hY x).mdifferentiableAt (by simp))
  exact (congrArg (fun v : E ↦ (G c).inner (componentPoint x) v (X x)) he).trans h

end Submission.Obl.SphereFlow__connected_rounding_assembly
