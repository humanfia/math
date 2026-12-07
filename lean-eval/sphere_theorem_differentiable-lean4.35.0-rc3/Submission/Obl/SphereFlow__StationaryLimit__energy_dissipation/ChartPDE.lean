import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__StationaryLimit__energy_dissipation.Chart

/-!
# The evolution equation read in a chart

* `exists_field_eq_cfield`: a global smooth vector field equal to a coordinate field near a point
  (coordinate field times a bump function).
* `lap_chart`: smooth fields `X, Y`, orthonormal at `y`, for which the frame Laplacian
  `Hess a(X,X)(y) + Hess a(Y,Y)(y)` of every smooth `a` is the coordinate Laplacian `lapC`.
* `pde_chart`: applying the evolution equation at times `t` and `1` with the same frame, the
  curvature term cancels: `lapC (w t - w 1) = e^{2w(t)}(∂ₜw(t) - k) - e^{2w(1)}(∂ₜw(1) - k)`.
-/

open Set Filter Topology Bundle
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__StationaryLimit__energy_dissipation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [T2Space M]

/-- A global smooth vector field which is a given coordinate field near `y`. -/
theorem exists_field_eq_cfield {x₀ y : M} (hy : y ∈ (extChartAt I x₀).source) (p : E) :
    ∃ X : Π y : M, TangentSpace I y,
      ContMDiff I I.tangent ∞ (T% X) ∧ X =ᶠ[𝓝 y] cfield I x₀ p := by
  obtain ⟨ψ, -, hψ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) y).mem_iff.mp
    ((isOpen_extChartAt_source x₀).mem_nhds hy)
  refine ⟨_, ContMDiffOn.smul_section_of_tsupport ψ.contMDiff.contMDiffOn
    (isOpen_extChartAt_source x₀) hψ
    (fun y' hy' => (cfield_contMDiffAt hy' p).contMDiffWithinAt), ?_⟩
  filter_upwards [ψ.eventuallyEq_one] with y' hy'
  have h1 : (ψ : M → ℝ) y' = 1 := hy'
  show (ψ : M → ℝ) y' • cfield I x₀ p y' = cfield I x₀ p y'
  rw [h1, one_smul]

omit [CompleteSpace E] [T2Space M] in
/-- Linearity of the frame Hessian `f ↦ X(X f)(y) - df_y(u)` with respect to differences. -/
private lemma hess_sub_cpde {X : Π y : M, TangentSpace I y}
    (hX : ContMDiff I I.tangent ∞ (T% X)) (y : M) (u : TangentSpace I y) {f g : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g) :
    mvfderiv I (fun y' => mvfderiv I (fun z => f z - g z) y' (X y')) y (X y)
        - mvfderiv I (fun z => f z - g z) y u =
      (mvfderiv I (fun y' => mvfderiv I f y' (X y')) y (X y) - mvfderiv I f y u)
        - (mvfderiv I (fun y' => mvfderiv I g y' (X y')) y (X y) - mvfderiv I g y u) := by
  have h := Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap.hess_const_mul_sub
    y hX u hf hg 1
  simpa only [one_mul] using h

/-- The algebra solving the evolution equation at two times for the frame Laplacians. -/
private lemma solve_alg_cpde {e2t em2t e21 em21 k dt d1 xt yt x1 y1 xd yd K L : ℝ}
    (he1 : e2t * em2t = 1) (he2 : e21 * em21 = 1)
    (hdt : dt = k + em2t * ((xt + yt) - K)) (hd1 : d1 = k + em21 * ((x1 + y1) - K))
    (hxd : xd = xt - x1) (hyd : yd = yt - y1) (hL : xd + yd = L) :
    L = e2t * (dt - k) - e21 * (d1 - k) := by
  subst hdt hd1 hxd hyd hL
  linear_combination (-(xt + yt - K)) * he1 + (x1 + y1 - K) * he2

private lemma exp_mul_exp_neg_cpde (u : ℝ) : Real.exp (2 * u) * Real.exp (-2 * u) = 1 := by
  rw [← Real.exp_add]
  have h : 2 * u + -2 * u = 0 := by ring
  rw [h, Real.exp_zero]

variable [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

/-- A frame, orthonormal at `y`, computing the coordinate Laplacian. -/
theorem lap_chart (hLC : cov.IsLeviCivitaConnection) (b : Module.Basis (Fin 2) ℝ E)
    {x₀ y : M} (hy : y ∈ (extChartAt I x₀).source) :
    ∃ X Y : Π y : M, TangentSpace I y,
      ContMDiff I I.tangent ∞ (T% X) ∧ ContMDiff I I.tangent ∞ (T% Y) ∧
      inner ℝ (X y) (X y) = (1 : ℝ) ∧ inner ℝ (Y y) (Y y) = (1 : ℝ) ∧
      inner ℝ (X y) (Y y) = (0 : ℝ) ∧
      ∀ a : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ a →
        (mvfderiv I (fun y' => mvfderiv I a y' (X y')) y (X y) - mvfderiv I a y (cov X y (X y))) +
          (mvfderiv I (fun y' => mvfderiv I a y' (Y y')) y (Y y) - mvfderiv I a y (cov Y y (Y y))) =
          lapC b (Gc I x₀) (a ∘ (extChartAt I x₀).symm) (extChartAt I x₀ y) := by
  have hz : extChartAt I x₀ y ∈ (extChartAt I x₀).target := (extChartAt I x₀).map_source hy
  have hB := Gc_posSymm (I := I) hz
  obtain ⟨X, hX, hXe⟩ := exists_field_eq_cfield hy (fr0 b (Gc I x₀ (extChartAt I x₀ y)))
  obtain ⟨Y, hY, hYe⟩ := exists_field_eq_cfield hy (fr1 b (Gc I x₀ (extChartAt I x₀ y)))
  have hXy : X y = cfield I x₀ (fr0 b (Gc I x₀ (extChartAt I x₀ y))) y := hXe.eq_of_nhds
  have hYy : Y y = cfield I x₀ (fr1 b (Gc I x₀ (extChartAt I x₀ y))) y := hYe.eq_of_nhds
  refine ⟨X, Y, hX, hY, ?_, ?_, ?_, ?_⟩
  · rw [hXy]
    exact (Gc_chart_apply hy _ _).symm.trans (fr0_fr0 b _ hB)
  · rw [hYy]
    exact (Gc_chart_apply hy _ _).symm.trans (fr1_fr1 b _ hB)
  · rw [hXy, hYy]
    exact (Gc_chart_apply hy _ _).symm.trans (fr0_fr1 b _ hB)
  · intro a ha
    rw [hess_chart hLC b hy ((hX y).mdifferentiableAt (by simp)) hXe ha,
      hess_chart hLC b hy ((hY y).mdifferentiableAt (by simp)) hYe ha]
    rfl

/-- The evolution equation at times `t` and `1`, with the curvature term eliminated, read in a
chart. -/
theorem pde_chart (hLC : cov.IsLeviCivitaConnection) (b : Module.Basis (Fin 2) ℝ E)
    {k : ℝ} {w : ℝ → M → ℝ} (hsl : ∀ t : ℝ, 0 < t → ContMDiff I 𝓘(ℝ, ℝ) ∞ (w t))
    (Kf : (Π y : M, TangentSpace I y) → (Π y : M, TangentSpace I y) → M → ℝ)
    (hRF : ∀ t : ℝ, 0 < t → ∀ (X Y : Π y : M, TangentSpace I y),
      ContMDiff I I.tangent ∞ (T% X) → ContMDiff I I.tangent ∞ (T% Y) →
      ∀ x : M, inner ℝ (X x) (X x) = (1 : ℝ) → inner ℝ (Y x) (Y x) = (1 : ℝ) →
        inner ℝ (X x) (Y x) = (0 : ℝ) →
        HasDerivAt (fun s : ℝ => w s x) (k + Real.exp (-2 * w t x) *
          (((mvfderiv I (fun y : M => mvfderiv I (w t) y (X y)) x (X x)
              - mvfderiv I (w t) x (cov X x (X x)))
            + (mvfderiv I (fun y : M => mvfderiv I (w t) y (Y y)) x (Y x)
              - mvfderiv I (w t) x (cov Y x (Y x)))) - Kf X Y x)) t)
    (x₀ : M) {z : E} (hz : z ∈ (extChartAt I x₀).target) {t : ℝ} (ht : 0 < t) :
    lapC b (Gc I x₀) ((fun y => w t y - w 1 y) ∘ (extChartAt I x₀).symm) z =
      Real.exp (2 * w t ((extChartAt I x₀).symm z)) *
          (deriv (fun s => w s ((extChartAt I x₀).symm z)) t - k)
        - Real.exp (2 * w 1 ((extChartAt I x₀).symm z)) *
          (deriv (fun s => w s ((extChartAt I x₀).symm z)) 1 - k) := by
  have hy : (extChartAt I x₀).symm z ∈ (extChartAt I x₀).source := (extChartAt I x₀).map_target hz
  have hφy : extChartAt I x₀ ((extChartAt I x₀).symm z) = z := (extChartAt I x₀).right_inv hz
  obtain ⟨X, Y, hX, hY, h11, h22, h12, hlap⟩ := lap_chart (cov := cov) hLC b hy
  have hwt := hsl t ht
  have hw1 := hsl 1 one_pos
  have hd := hlap (fun y => w t y - w 1 y) (hwt.sub hw1)
  rw [hφy] at hd
  have h1 := (hRF t ht X Y hX hY _ h11 h22 h12).deriv
  have h2 := (hRF 1 one_pos X Y hX hY _ h11 h22 h12).deriv
  exact solve_alg_cpde (exp_mul_exp_neg_cpde _) (exp_mul_exp_neg_cpde _) h1 h2
    (hess_sub_cpde hX _ _ hwt hw1) (hess_sub_cpde hY _ _ hwt hw1) hd

end Submission.Obl.SphereFlow__StationaryLimit__energy_dissipation
