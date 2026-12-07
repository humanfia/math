import Submission.Obl.SphereFlow__PoissonSurface__green_identity.ChartCalc

/-!
# The frame Laplacian in a chart

* `hessian_in_chart`: `X(Xw) - dw(∇_X X)` at a point of the chart is
  `D²w̃(X̃, X̃) - Dw̃(Γ(X̃, X̃))`;
* `LapPred`: the Laplacian predicate of the frozen statement;
* `laplacian_in_chart`: for `v₁, v₂` orthonormal for the chart metric at `y`,
  `L (φ⁻¹ y) = Σᵢ D²w̃(vᵢ, vᵢ) - Dw̃(Γ(vᵢ, vᵢ))`.
-/

open Bundle Set Filter ContinuousLinearMap Module
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__PoissonSurface__green_identity

open Submission.Obl.constant_curvature_sphere
open Submission.Obl.constant_curvature_sphere.ChartConnection
open Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [T2Space M]

theorem contDiffOn_coord_chart (x₀ : M) {X : Π x : M, TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (T% X)) :
    ContDiffOn ℝ ∞ (coord (I := I) x₀ X ∘ (extChartAt I x₀).symm) (extChartAt I x₀).target := by
  have hXc : ContMDiffOn I 𝓘(ℝ, E) ∞ (coord (I := I) x₀ X) (domain (I := I) x₀) :=
    fun z hz => ((contMDiffAt_coord_iff x₀ hz).mpr (hX z)).contMDiffWithinAt
  apply ContMDiffOn.contDiffOn
  apply hXc.comp (contMDiffOn_extChartAt_symm (I := I) x₀)
  intro z hz
  simpa only [mem_preimage, domain_eq, extChartAt_source] using (extChartAt I x₀).map_target hz

/-- The Hessian `X(Xw) - dw(∇_X X)` in the chart, at a point `p` of the chart source. -/
theorem hessian_in_chart (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x₀ : M) {p : M} (hp : p ∈ (extChartAt I x₀).source)
    {X : Π x : M, TangentSpace I x} (hX : ContMDiff I I.tangent ∞ (T% X))
    {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ) ∞ w) :
    mvfderiv I (fun z => mvfderiv I w z (X z)) p (X p) - mvfderiv I w p (cov X p (X p)) =
      fderiv ℝ (fderiv ℝ (w ∘ (extChartAt I x₀).symm)) (extChartAt I x₀ p)
          (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) p (X p))
          (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) p (X p)) -
        fderiv ℝ (w ∘ (extChartAt I x₀).symm) (extChartAt I x₀ p)
          (gammaInChart cov x₀ (extChartAt I x₀ p)
            (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) p (X p))
            (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) p (X p))) := by
  set Xt : E := mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) p (X p) with hXt
  have hT : IsOpen (extChartAt I x₀).target := isOpen_extChartAt_target x₀
  have hy : extChartAt I x₀ p ∈ (extChartAt I x₀).target := (extChartAt I x₀).map_source hp
  have hpd : p ∈ domain (I := I) x₀ := by
    rw [domain_eq]; rwa [extChartAt_source] at hp
  have hwt : ContDiffOn ℝ ∞ (w ∘ (extChartAt I x₀).symm) (extChartAt I x₀).target :=
    contDiffOn_comp_extChartAt_symm x₀ hw
  have hwd : ∀ z ∈ (extChartAt I x₀).target, DifferentiableAt ℝ (w ∘ (extChartAt I x₀).symm) z :=
    fun z hz => (hwt.contDiffAt (hT.mem_nhds hz)).differentiableAt (by simp)
  have hXct : ContDiffOn ℝ ∞ (coord (I := I) x₀ X ∘ (extChartAt I x₀).symm)
      (extChartAt I x₀).target := contDiffOn_coord_chart x₀ hX
  have hXc_eq : ∀ z ∈ (extChartAt I x₀).source,
      coord (I := I) x₀ X z = mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) z (X z) := by
    intro z hz
    simp only [coord]
    rw [clmAt_eq_mfderiv x₀ hz]
    rfl
  -- the first derivative `z ↦ dw_z(X z)` in the chart
  have h1 : (fun z => mvfderiv I w z (X z)) =ᶠ[𝓝 p]
      (fun z => fderiv ℝ (w ∘ (extChartAt I x₀).symm) (extChartAt I x₀ z)
        (coord (I := I) x₀ X z)) := by
    filter_upwards [(isOpen_extChartAt_source (I := I) x₀).mem_nhds hp] with z hz
    rw [mvfderiv_eq_fderiv_chart x₀ hz (hwd _ ((extChartAt I x₀).map_source hz)), hXc_eq z hz]
  have h2 : (fun z => fderiv ℝ (w ∘ (extChartAt I x₀).symm) (extChartAt I x₀ z)
        (coord (I := I) x₀ X z)) ∘ (extChartAt I x₀).symm =ᶠ[𝓝 (extChartAt I x₀ p)]
      fun y' => fderiv ℝ (w ∘ (extChartAt I x₀).symm) y'
        ((coord (I := I) x₀ X ∘ (extChartAt I x₀).symm) y') := by
    filter_upwards [hT.mem_nhds hy] with y' hy'
    simp only [Function.comp, (extChartAt I x₀).right_inv hy']
  have hD2 : DifferentiableAt ℝ (fderiv ℝ (w ∘ (extChartAt I x₀).symm)) (extChartAt I x₀ p) :=
    ((hwt.contDiffAt (hT.mem_nhds hy)).fderiv_right (m := ∞) (by simp)).differentiableAt
      (by simp)
  have hXd : DifferentiableAt ℝ (coord (I := I) x₀ X ∘ (extChartAt I x₀).symm)
      (extChartAt I x₀ p) :=
    (hXct.contDiffAt (hT.mem_nhds hy)).differentiableAt (by simp)
  have hXcp : (coord (I := I) x₀ X ∘ (extChartAt I x₀).symm) (extChartAt I x₀ p) = Xt := by
    simp only [Function.comp, (extChartAt I x₀).left_inv hp]
    exact hXc_eq p hp
  have hL1 : mvfderiv I (fun z => mvfderiv I w z (X z)) p (X p) =
      fderiv ℝ (fderiv ℝ (w ∘ (extChartAt I x₀).symm)) (extChartAt I x₀ p) Xt Xt +
        fderiv ℝ (w ∘ (extChartAt I x₀).symm) (extChartAt I x₀ p)
          (fderiv ℝ (coord (I := I) x₀ X ∘ (extChartAt I x₀).symm) (extChartAt I x₀ p) Xt) := by
    rw [mvfderiv_congr_germ h1]
    rw [mvfderiv_eq_fderiv_chart x₀ hp (h2.differentiableAt_iff.mpr (hD2.clm_apply hXd)), ← hXt,
      h2.fderiv_eq, fderiv_clm_apply hD2 hXd]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, hXcp]
    ring
  have hL2 : mvfderiv I w p (cov X p (X p)) =
      fderiv ℝ (w ∘ (extChartAt I x₀).symm) (extChartAt I x₀ p)
        (fderiv ℝ (coord (I := I) x₀ X ∘ (extChartAt I x₀).symm) (extChartAt I x₀ p) Xt +
          gammaInChart cov x₀ (extChartAt I x₀ p) Xt Xt) := by
    have hc' : mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) p (cov X p (X p)) =
        mvfderiv I (coord (I := I) x₀ X) p (X p) + gamma cov x₀ p Xt Xt := by
      have hc := coord_cov cov x₀ hpd ((hX p).mdifferentiableAt (by simp)) (X p)
      rw [clmAt_eq_mfderiv x₀ hp, hXc_eq p hp] at hc
      exact hc
    rw [mvfderiv_eq_fderiv_chart x₀ hp (hwd _ hy), hc', mvfderiv_eq_fderiv_chart x₀ hp hXd,
      ← hXt, ← gammaInChart_apply cov x₀ hpd]
  rw [hL1, hL2, map_add]
  ring

variable (I) in
/-- The Laplacian predicate of the frozen statement. -/
def LapPred (g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (w L : M → ℝ) : Prop :=
  ∀ (X Y : (x : M) → TangentSpace I x),
    ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) →
    ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) →
    ∀ (x : M), g₀.inner x (X x) (X x) = (1 : ℝ) → g₀.inner x (Y x) (Y x) = (1 : ℝ) →
      g₀.inner x (X x) (Y x) = (0 : ℝ) →
      ((mvfderiv I (fun y : M => mvfderiv I w y (X y)) x (X x) - mvfderiv I w x (cov X x (X x))) +
        (mvfderiv I (fun y : M => mvfderiv I w y (Y y)) x (Y x) -
          mvfderiv I w x (cov Y x (Y x)))) = L x

/-- The frame Laplacian in the chart. -/
theorem laplacian_in_chart (g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {w L : M → ℝ} (hw : ContMDiff I 𝓘(ℝ) ∞ w) (hL : LapPred I g₀ cov w L)
    (x₀ : M) {y : E} (hy : y ∈ (extChartAt I x₀).target) {v₁ v₂ : E}
    (hv : IsON (gChart g₀ x₀ y) v₁ v₂) :
    L ((extChartAt I x₀).symm y) =
      (fderiv ℝ (fderiv ℝ (w ∘ (extChartAt I x₀).symm)) y v₁ v₁ -
        fderiv ℝ (w ∘ (extChartAt I x₀).symm) y (gammaInChart cov x₀ y v₁ v₁)) +
      (fderiv ℝ (fderiv ℝ (w ∘ (extChartAt I x₀).symm)) y v₂ v₂ -
        fderiv ℝ (w ∘ (extChartAt I x₀).symm) y (gammaInChart cov x₀ y v₂ v₂)) := by
  obtain ⟨X₁, hX₁, hX₁p⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq (I := I)
    (x := (extChartAt I x₀).symm y) (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y v₁)
  obtain ⟨X₂, hX₂, hX₂p⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq (I := I)
    (x := (extChartAt I x₀).symm y) (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y v₂)
  have h := hL X₁ X₂ hX₁ hX₂ ((extChartAt I x₀).symm y)
    (by rw [hX₁p]; exact hv.1) (by rw [hX₂p]; exact hv.2.1) (by rw [hX₁p, hX₂p]; exact hv.2.2)
  have e1 : mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) ((extChartAt I x₀).symm y)
      (X₁ ((extChartAt I x₀).symm y)) = v₁ := by
    rw [hX₁p]; exact mfderiv_chart_symm_apply x₀ hy v₁
  have e2 : mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) ((extChartAt I x₀).symm y)
      (X₂ ((extChartAt I x₀).symm y)) = v₂ := by
    rw [hX₂p]; exact mfderiv_chart_symm_apply x₀ hy v₂
  have hp : (extChartAt I x₀).symm y ∈ (extChartAt I x₀).source := (extChartAt I x₀).map_target hy
  rw [← h, hessian_in_chart cov x₀ hp hX₁ hw, hessian_in_chart cov x₀ hp hX₂ hw, e1, e2,
    (extChartAt I x₀).right_inv hy]

end Submission.Obl.SphereFlow__PoissonSurface__green_identity
