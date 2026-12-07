import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__surface_rounding.Complex.Orientable
import Submission.Obl.SphereFlow__surface_rounding.Complex.Descent
import Submission.Obl.SphereFlow__conformal_surface_rounding
import Submission.Obl.SphereFlow__connected_rounding_assembly
import Submission.Obl.SphereFlow__sectional_gram_identity
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.surface_rounding`

On a compact connected surface with positive curvature, the Liouville equation
`Δ₀ u = K₀ - e^{2u}` has a smooth solution (`liouville_solution_connected`), by uniformization:

* `Complex/Isothermal.lean`: isothermal charts at every point (a local solution of `Δ₀ λ = K₀`
  makes `e^{2λ} g₀` flat; its parallel orthonormal frame integrates to a Euclidean chart);
* `Complex/Atlas.lean`, `Complex/DoubleCover.lean`: an oriented choice of isothermal charts is
  a complex atlas; if there is none, the orientation double cover is a compact connected Riemann
  surface with an antiholomorphic fixed-point-free involution;
* `Complex/Bochner.lean`: positive curvature leaves no holomorphic 1-forms (genus zero);
* `Complex/Potential.lean`: lean-pool's Riemann–Roch gives a degree-one map `F` to the Riemann
  sphere, and `u = λ + log (2|F'| / (1 + |F|²))` is well defined (`Complex/Normalize.lean`,
  `Complex/Descent.lean`: on the double cover `F` is normalized to commute with the antipodal map,
  so `u` descends);
* `Complex/ChartLaplacian.lean`: in an isothermal chart `Δ₀ = e^{2λ} Δ`, and
  `Δ log (2|F'| / (1 + |F|²)) = - 4|F'|² / (1 + |F|²)²`, so `Δ₀ u = K₀ - e^{2u}`.

The conformal metric `e^{2u} g₀` then has curvature `1` (o025, `conformal_surface_rounding`),
the connected case gives the general one (o018, `connected_rounding_assembly`) and the Gram
identity follows (o019, `sectional_gram_identity`).
-/

open Bundle
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__surface_rounding

/-- A metric whose tensor is a smooth section pairs smooth vector fields smoothly. -/
theorem contMDiff_inner_of_contMDiff_metric {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    {X Y : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (fun x : M => TotalSpace.mk' E x (X x)))
    (hY : ContMDiff I I.tangent ∞ (fun x : M => TotalSpace.mk' E x (Y x))) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x : M => g.inner x (X x) (Y x)) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨g.inner, hg, fun _ _ _ => rfl⟩
  have h : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x : M => inner ℝ (X x) (Y x)) :=
    ContMDiff.inner_bundle hX hY
  exact h

/-- The Liouville equation `Δ₀ u = K₀ - e^{2u}` on a compact connected surface with positive
curvature (frame form, as in o025's hypothesis). -/
theorem liouville_solution_connected {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [ModelWithCorners.Boundaryless I] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (hdim : Module.finrank ℝ E = 2)
    (hg : ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x : M => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) (htor : cov.torsion = 0)
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (Bundle.RiemannianBundle.mk g₀) cov)
    (hpos : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ∀ x, g₀.inner x (X x) (X x) = 1 → g₀.inner x (Y x) (Y x) = 1 →
        g₀.inner x (X x) (Y x) = 0 →
        0 < g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x)) :
    ∃ (u : M → ℝ) (k : ℝ), ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ u ∧ 0 < k ∧
      ∀ (X Y : (x : M) → TangentSpace I x),
        ContMDiff I (ModelWithCorners.tangent I) ∞ (fun x : M => Bundle.TotalSpace.mk' E x (X x)) →
        ContMDiff I (ModelWithCorners.tangent I) ∞ (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) →
        ∀ (x : M), g₀.inner x (X x) (X x) = (1 : ℝ) → g₀.inner x (Y x) (Y x) = (1 : ℝ) →
          g₀.inner x (X x) (Y x) = (0 : ℝ) →
          (mvfderiv I (fun y : M => mvfderiv I u y (X y)) x (X x) -
              mvfderiv I u x (cov X x (X x))) +
            (mvfderiv I (fun y : M => mvfderiv I u y (Y y)) x (Y x) -
              mvfderiv I u x (cov Y x (Y x)))
            = g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x) -
              k * Real.exp (2 * u x) := by
  classical
  by_cases ho : Complex.IsoOrientable g₀ cov
  · obtain ⟨u, hu, h⟩ := Complex.liouville_of_isoOrientable hdim hg cov hc htor hmet hpos ho
    exact ⟨u, 1, hu, one_pos, h⟩
  · obtain ⟨u, hu, h⟩ := Complex.liouville_of_not_isoOrientable hdim hg cov hc htor hmet hpos ho
    exact ⟨u, 1, hu, one_pos, h⟩

end Submission.Obl.SphereFlow__surface_rounding

open Submission.Obl.SphereFlow__surface_rounding

theorem Submission.SphereFlow.surface_rounding : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [ModelWithCorners.Boundaryless I] [T2Space M] [CompactSpace M] (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _)), Module.finrank ℝ E = 2 → ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)) → ∀ (cov : CovariantDerivative I E (TangentSpace I : M → Type _)), CovariantDerivative.ContMDiffCovariantDerivative cov ((⊤ : ℕ∞) : WithTop ℕ∞) → cov.torsion = 0 → @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk g₀) cov → (∀ (X Y : (x : M) → TangentSpace I x), ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ∀ (x : M), g₀.inner x (X x) (X x) = (1 : ℝ) → g₀.inner x (Y x) (Y x) = (1 : ℝ) → g₀.inner x (X x) (Y x) = (0 : ℝ) → 0 < g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x)) → ∃ (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (cov' : CovariantDerivative I E (TangentSpace I : M → Type _)) (κ : M → ℝ), (∀ (X Y : (x : M) → TangentSpace I x), ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiff I (modelWithCornersSelf ℝ ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => g.inner x (X x) (Y x))) ∧ cov'.torsion = 0 ∧ @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk g) cov' ∧ IsLocallyConstant κ ∧ (∀ x : M, 0 < κ x) ∧ (∀ (X Y : (x : M) → TangentSpace I x), ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ∀ (x : M), g.inner x (LeanEval.Geometry.SphereTheorem.curv cov' X Y Y x) (X x) = κ x * (g.inner x (X x) (X x) * g.inner x (Y x) (Y x) - (g.inner x (X x) (Y x)) ^ 2)) := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ g₀ hdim hg₀ cov hcov htor hmet hpos
  -- On every compact connected piece `↥s`: solve the Liouville equation, then change the
  -- metric conformally. This is the hypothesis of the dimension-free assembly (o018).
  obtain ⟨g, cov', κ, hg, hcov', htor', hmet', hκ, hκpos, hsec⟩ :=
    Submission.SphereFlow.connected_rounding_assembly
      (fun _ _ _ _ _ g₁ hg₁ cov₁ hcov₁ htor₁ hmet₁ hpos₁ => by
        obtain ⟨u, k, hu, hk, hliou⟩ :=
          liouville_solution_connected g₁ hdim hg₁ cov₁ hcov₁ htor₁ hmet₁ hpos₁
        obtain ⟨g₂, cov₂, hg₂, hcov₂, htor₂, hmet₂, hsec₂⟩ :=
          Submission.SphereFlow.conformal_surface_rounding g₁ hdim hg₁ cov₁ hcov₁ htor₁ hmet₁ u k
            hu hliou
        exact ⟨g₂, cov₂, k, hg₂, hcov₂, htor₂, hmet₂, hk, hsec₂⟩)
      g₀ hg₀ cov hcov htor hmet hpos
  -- The Gram identity upgrades sectional curvature `κ` to the numerator identity (o019).
  exact ⟨g, cov', κ, fun _ _ hX hY => contMDiff_inner_of_contMDiff_metric g hg hX hY, htor', hmet',
    hκ, hκpos, Submission.SphereFlow.sectional_gram_identity g hg cov' κ hcov' htor' hmet' hsec⟩
