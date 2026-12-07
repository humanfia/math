import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.Geometry.Ident
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.Geometry.AssemblyOrtho
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.Geometry.AssemblyCharts

/-!
# The smooth Laplacian and the gradient pairing on a surface

For a surface with a smooth metric `g₀` and its Levi-Civita connection `cov`, with the chart data
`GD : GeomData hdim g₀ cov` of the accepted `short_time` (o071):

* `hessTrace cov f X Y x`: the frame Hessian trace of the frozen statements;
* `hessTrace_eq_chartFormula`: for smooth `X, Y` orthonormal at `x`, it is the chart formula of
  `GD` in any chart containing `x` (the curvature terms of `GD.ident` for `f` and for `0` cancel);
* `lap GD f`: the chart formula in the chart at the point itself; `lap_spec`: every orthonormal
  frame computes it; `lap_contMDiff`: it is smooth for smooth `f`;
* `pair hdim g₀ a b`: the pairing `⟨∇a, ∇b⟩`, the contraction of `da ⊗ db` with the inverse Gram
  matrix; `pair_spec`: every orthonormal pair computes it.
-/

open Set Filter Topology
open scoped ContDiff Manifold

namespace Submission.Obl.SphereFlow__PoissonSurface__classical_solution

open Submission.Obl.SphereFlow__SurfaceParabolic__short_time

section Pair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (hdim : Module.finrank ℝ E = 2) (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _))

/-- The pairing `⟨∇a, ∇b⟩` of the gradients: the contraction of `da ⊗ db` with the inverse Gram
matrix of `g₀` in the basis `ebE`. -/
noncomputable def pair (a b : M → ℝ) (x : M) : ℝ :=
  ∑ j, ∑ l, Ident.invB hdim (g₀.inner x) j l *
    (mvfderiv I a x (Ident.ebE hdim j : E) * mvfderiv I b x (Ident.ebE hdim l : E))

/-- Every orthonormal pair computes the pairing. -/
theorem pair_spec (a b : M → ℝ) (x : M) {e₁ e₂ : TangentSpace I x}
    (h1 : g₀.inner x e₁ e₁ = 1) (h2 : g₀.inner x e₂ e₂ = 1) (h3 : g₀.inner x e₁ e₂ = 0) :
    pair hdim g₀ a b x =
      mvfderiv I a x e₁ * mvfderiv I b x e₁ + mvfderiv I a x e₂ * mvfderiv I b x e₂ := by
  set B : E →L[ℝ] E →L[ℝ] ℝ := (mvfderiv I a x).smulRight (mvfderiv I b x) with hB
  have key : ∀ u v : E, B u v = mvfderiv I a x u * mvfderiv I b x v := fun u v => rfl
  have h := Ident.trace_orthonormal hdim (g₀.inner x) B (g₀.symm x) h1 h2 h3
  simp only [key] at h
  exact h.symm

end Pair

section Lap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The frame Hessian trace `X (X f) - (∇_X X) f + Y (Y f) - (∇_Y Y) f` at `x`. -/
noncomputable def hessTrace (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (f : M → ℝ) (X Y : (x : M) → TangentSpace I x) (x : M) : ℝ :=
  (mvfderiv I (fun y : M => mvfderiv I f y (X y)) x (X x) - mvfderiv I f x (cov X x (X x))) +
    (mvfderiv I (fun y : M => mvfderiv I f y (Y y)) x (Y x) - mvfderiv I f x (cov Y x (Y x)))

theorem hessTrace_const_zero (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X Y : (x : M) → TangentSpace I x) (x : M) :
    hessTrace cov (fun _ => (0 : ℝ)) X Y x = 0 := by
  simp [hessTrace, mvfderiv_const]

theorem hessTrace_eq_frozenExpr_sub (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (f : M → ℝ)
    (X Y : (x : M) → TangentSpace I x) (x : M) :
    hessTrace cov f X Y x =
      frozenExpr g₀ cov f X Y x - frozenExpr g₀ cov (fun _ => (0 : ℝ)) X Y x := by
  have h0 := hessTrace_const_zero cov X Y x
  unfold hessTrace at h0 ⊢
  unfold frozenExpr
  linarith

/-- The chart formula of second-order operator with smooth coefficients is smooth. -/
theorem contDiffOn_chartFormula {a : R2 → Fin 2 → Fin 2 → ℝ} {b : R2 → Fin 2 → ℝ} {g : R2 → ℝ}
    {U : Set R2} (hU : IsOpen U) (ha : ∀ j l, ContDiffOn ℝ ∞ (fun y => a y j l) U)
    (hb : ∀ j, ContDiffOn ℝ ∞ (fun y => b y j) U) (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (chartFormula a b g) U := by
  have h1 : ContDiffOn ℝ ∞ (fun y => fderiv ℝ g y) U := hg.fderiv_of_isOpen hU (by simp)
  have h1' : ∀ l, ContDiffOn ℝ ∞ (fun y => fderiv ℝ g y (eb l)) U :=
    fun l => h1.clm_apply contDiffOn_const
  have h2 : ∀ j l, ContDiffOn ℝ ∞
      (fun y => fderiv ℝ (fun y' => fderiv ℝ g y' (eb l)) y (eb j)) U :=
    fun j l => ((h1' l).fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  unfold chartFormula
  refine ContDiffOn.add ?_ ?_
  · exact ContDiffOn.sum fun j _ => ContDiffOn.sum fun l _ => (ha j l).mul (h2 j l)
  · exact ContDiffOn.sum fun j _ => (hb j).mul (h1' j)

variable [I.Boundaryless] {hdim : Module.finrank ℝ E = 2}
  {g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _)}
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

/-- The frame Hessian trace along any frame orthonormal at `x` is the chart formula of `GD` in any
chart containing `x`. -/
theorem hessTrace_eq_chartFormula (GD : GeomData hdim g₀ cov) {x₀ x : M}
    (hx : x ∈ (chR2 I hdim x₀).source) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    {X Y : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (fun x : M => Bundle.TotalSpace.mk' E x (X x)))
    (hY : ContMDiff I I.tangent ∞ (fun x : M => Bundle.TotalSpace.mk' E x (Y x)))
    (h1 : g₀.inner x (X x) (X x) = 1) (h2 : g₀.inner x (Y x) (Y x) = 1)
    (h3 : g₀.inner x (X x) (Y x) = 0) :
    hessTrace cov f X Y x =
      chartFormula (GD.a x₀) (GD.b x₀) (f ∘ (chR2 I hdim x₀).symm) (chR2 I hdim x₀ x) := by
  have e1 := GD.ident x₀ x hx f hf X Y hX hY h1 h2 h3
  have e0 := GD.ident x₀ x hx (fun _ => 0) contMDiff_const X Y hX hY h1 h2 h3
  have hz : chartFormula (GD.a x₀) (GD.b x₀) ((fun _ : M => (0 : ℝ)) ∘ (chR2 I hdim x₀).symm)
      (chR2 I hdim x₀ x) = 0 := by
    simp [chartFormula, Function.comp_def]
  rw [hz] at e0
  rw [hessTrace_eq_frozenExpr_sub g₀, e1, e0]
  ring

/-- The Laplacian of `f`: the chart formula of `GD` in the chart at the point itself. -/
noncomputable def lap (GD : GeomData hdim g₀ cov) (f : M → ℝ) (x : M) : ℝ :=
  chartFormula (GD.a x) (GD.b x) (f ∘ (chR2 I hdim x).symm) (chR2 I hdim x x)

/-- Every frame orthonormal at `x` computes the Laplacian. -/
theorem lap_spec (GD : GeomData hdim g₀ cov) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    {X Y : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (fun x : M => Bundle.TotalSpace.mk' E x (X x)))
    (hY : ContMDiff I I.tangent ∞ (fun x : M => Bundle.TotalSpace.mk' E x (Y x))) {x : M}
    (h1 : g₀.inner x (X x) (X x) = 1) (h2 : g₀.inner x (Y x) (Y x) = 1)
    (h3 : g₀.inner x (X x) (Y x) = 0) :
    hessTrace cov f X Y x = lap GD f x :=
  hessTrace_eq_chartFormula GD (mem_chR2_source hdim x) hf hX hY h1 h2 h3

variable [T2Space M]

/-- The Laplacian is the chart formula of any chart containing the point. -/
theorem lap_eq_chartFormula (GD : GeomData hdim g₀ cov) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {x₀ x : M} (hx : x ∈ (chR2 I hdim x₀).source) :
    lap GD f x =
      chartFormula (GD.a x₀) (GD.b x₀) (f ∘ (chR2 I hdim x₀).symm) (chR2 I hdim x₀ x) := by
  obtain ⟨X, Y, hX, hY, h1, h2, h3⟩ := Assembly.exists_orthonormal_fields hdim g₀ x
  rw [← lap_spec GD hf hX hY h1 h2 h3, hessTrace_eq_chartFormula GD hx hf hX hY h1 h2 h3]

/-- The Laplacian of a smooth function is smooth. -/
theorem lap_contMDiff (GD : GeomData hdim g₀ cov) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (lap GD f) := by
  intro x₀
  have hS : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (lap GD f) (chR2 I hdim x₀).source := by
    apply Assembly.contMDiffOn_of_contDiffOn_comp_chR2_symm hdim x₀
    refine (contDiffOn_chartFormula (chR2 I hdim x₀).open_target (GD.a_smooth x₀)
      (GD.b_smooth x₀)
      (Assembly.contDiffOn_comp_chR2_symm hdim x₀ hf.contMDiffOn)).congr ?_
    intro z hz
    simp only [Function.comp_apply]
    rw [lap_eq_chartFormula GD hf ((chR2 I hdim x₀).map_target hz),
      (chR2 I hdim x₀).right_inv hz]
  exact hS.contMDiffAt ((chR2 I hdim x₀).open_source.mem_nhds (mem_chR2_source hdim x₀))

end Lap

end Submission.Obl.SphereFlow__PoissonSurface__classical_solution
