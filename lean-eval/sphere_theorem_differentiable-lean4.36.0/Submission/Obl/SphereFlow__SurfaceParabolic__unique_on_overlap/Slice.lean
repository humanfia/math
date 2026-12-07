import Mathlib
import Submission.Seed.SphereBridge
import Submission.Obl.SphereFlow__connection_regularity
import Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap.Chart

/-!
# Linearity and smoothness facts for `unique_on_overlap`

* `hess_const_mul_sub`: the operator `f ↦ X(X f)(x₀) - df_{x₀}(u)` is linear.
* `contMDiff_slice`, `contDiffOn_chart_line`: smoothness of time slices and of the
  restriction of a jointly smooth `w(t,x)` to `time × chart line`.
-/

open Set Filter Topology Bundle
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] in
/-- The derivative of `z ↦ c * (h z - k z)` is `c` times the difference of the derivatives. -/
private theorem mvfderiv_const_mul_sub_apply {h k : M → ℝ} {y : M}
    (hh : MDifferentiableAt I 𝓘(ℝ, ℝ) h y) (hk : MDifferentiableAt I 𝓘(ℝ, ℝ) k y) (c : ℝ)
    (v : TangentSpace I y) :
    mvfderiv I (fun z => c * (h z - k z)) y v = c * (mvfderiv I h y v - mvfderiv I k y v) := by
  have h1 : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun z => h z - k z) y := hh.sub hk
  rw [mvfderiv_fun_mul mdifferentiableAt_const h1, mvfderiv_fun_sub hh hk, mvfderiv_const]
  simp

/-- Linearity of `f ↦ X(X f)(x₀) - df_{x₀}(u)` on smooth functions. -/
theorem hess_const_mul_sub (x₀ : M) {X : Π y : M, TangentSpace I y}
    (hX : ContMDiff I I.tangent ∞ (T% X)) (u : E) {f g : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g) (c : ℝ) :
    mvfderiv I (fun y => mvfderiv I (fun z => c * (f z - g z)) y (X y)) x₀ (X x₀)
        - mvfderiv I (fun z => c * (f z - g z)) x₀ u =
      c * ((mvfderiv I (fun y => mvfderiv I f y (X y)) x₀ (X x₀) - mvfderiv I f x₀ u)
        - (mvfderiv I (fun y => mvfderiv I g y (X y)) x₀ (X x₀) - mvfderiv I g x₀ u)) := by
  have hfd : ∀ y, MDifferentiableAt I 𝓘(ℝ, ℝ) f y := fun y => (hf y).mdifferentiableAt (by simp)
  have hgd : ∀ y, MDifferentiableAt I 𝓘(ℝ, ℝ) g y := fun y => (hg y).mdifferentiableAt (by simp)
  have hfun : (fun y => mvfderiv I (fun z => c * (f z - g z)) y (X y)) =
      fun y => c * (mvfderiv I f y (X y) - mvfderiv I g y (X y)) := by
    funext y
    exact mvfderiv_const_mul_sub_apply (hfd y) (hgd y) c (X y)
  have hFd : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => mvfderiv I f y (X y)) x₀ :=
    (Submission.Obl.SphereFlow__connection_regularity.contMDiffAt_mvfderiv_apply (hf x₀)
      (hX x₀)).mdifferentiableAt (by simp)
  have hGd : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => mvfderiv I g y (X y)) x₀ :=
    (Submission.Obl.SphereFlow__connection_regularity.contMDiffAt_mvfderiv_apply (hg x₀)
      (hX x₀)).mdifferentiableAt (by simp)
  rw [hfun, mvfderiv_const_mul_sub_apply hFd hGd c (X x₀),
    mvfderiv_const_mul_sub_apply (hfd x₀) (hgd x₀) c u]
  ring

/-- A time slice of a jointly smooth function is smooth. -/
theorem contMDiff_slice {w : ℝ → M → ℝ} {S : Set ℝ} (hS : IsOpen S)
    (hw : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => w p.1 p.2) {p | p.1 ∈ S})
    {τ : ℝ} (hτ : τ ∈ S) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (w τ) := by
  have hopen : IsOpen {p : ℝ × M | p.1 ∈ S} := hS.preimage continuous_fst
  intro y
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => w p.1 p.2) (τ, y) :=
    hw.contMDiffAt (hopen.mem_nhds (show ((τ, y) : ℝ × M) ∈ {p : ℝ × M | p.1 ∈ S} from hτ))
  have h2 : ContMDiffAt I (𝓘(ℝ, ℝ).prod I) ∞ (fun y : M => ((τ, y) : ℝ × M)) y :=
    contMDiffAt_const.prodMk contMDiffAt_id
  exact h1.comp y h2

/-- A jointly smooth function, restricted to `time × (a line through x₀ in the chart at x₀)`,
is smooth near `time × {0}`. -/
theorem contDiffOn_chart_line {w : ℝ → M → ℝ} {S : Set ℝ} (hS : IsOpen S)
    (hw : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => w p.1 p.2) {p | p.1 ∈ S})
    (x₀ : M) (v : E) :
    ∃ ρ > 0, ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ => w p.1 (chartLine I x₀ v p.2))
      (S ×ˢ Ioo (-ρ) ρ) := by
  have htgt : IsOpen (extChartAt I x₀).target := isOpen_extChartAt_target x₀
  have hx₀ : extChartAt I x₀ x₀ ∈ (extChartAt I x₀).target := mem_extChartAt_target x₀
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp htgt _ hx₀
  have hv1 : 0 < ‖v‖ + 1 := by positivity
  refine ⟨ε / (‖v‖ + 1), by positivity, ?_⟩
  have hmem : ∀ r ∈ Ioo (-(ε / (‖v‖ + 1))) (ε / (‖v‖ + 1)),
      extChartAt I x₀ x₀ + r • v ∈ (extChartAt I x₀).target := by
    intro r hr
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have hr' : |r| < ε / (‖v‖ + 1) := abs_lt.mpr hr
    calc |r| * ‖v‖ ≤ |r| * (‖v‖ + 1) := by
          gcongr
          linarith
      _ < ε / (‖v‖ + 1) * (‖v‖ + 1) := by gcongr
      _ = ε := by field_simp
  have hlin : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞
      (fun p : ℝ × ℝ => (extChartAt I x₀).symm (extChartAt I x₀ x₀ + p.2 • v))
      (S ×ˢ Ioo (-(ε / (‖v‖ + 1))) (ε / (‖v‖ + 1))) := by
    have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞
        (fun p : ℝ × ℝ => extChartAt I x₀ x₀ + p.2 • v) :=
      (contDiff_const.add (contDiff_snd.smul contDiff_const)).contMDiff
    exact (contMDiffOn_extChartAt_symm x₀).comp h1.contMDiffOn (fun p hp => hmem p.2 hp.2)
  have hφ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod I) ∞
      (fun p : ℝ × ℝ => (p.1, (extChartAt I x₀).symm (extChartAt I x₀ x₀ + p.2 • v)))
      (S ×ˢ Ioo (-(ε / (‖v‖ + 1))) (ε / (‖v‖ + 1))) :=
    (contDiff_fst.contMDiff.contMDiffOn).prodMk hlin
  have hcomp := hw.comp hφ (fun p hp => hp.1)
  exact hcomp.contDiffOn

end Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap
