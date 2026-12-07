import Mathlib
import Submission.Obl.SphereFlow__StationaryLimit__energy_dissipation.Chart

/-!
# The gradient pairing `g(∇f, ∇h)` for `energy_dissipation`

* `gradv I f y`: the tangent vector dual to `d f_y` (Riesz), chosen by its defining property.
* `gpair I f h y = d h_y (∇ f (y))`, which equals `g(∇f, ∇h)(y)`.
* Chart formula, symmetry, linearity in the second slot, continuity and support.
-/

open Set Filter Topology Bundle
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__StationaryLimit__energy_dissipation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

variable (I) in
open Classical in
/-- The Riemannian gradient of `f` at `y`. -/
noncomputable def gradv (f : M → ℝ) (y : M) : TangentSpace I y :=
  if h : ∃ v : TangentSpace I y, ∀ w : TangentSpace I y, inner ℝ v w = mvfderiv I f y w
  then h.choose else 0

variable (I) in
/-- The gradient pairing `g(∇f, ∇h)(y) = d h_y (∇f(y))`. -/
noncomputable def gpair (f h : M → ℝ) (y : M) : ℝ := mvfderiv I h y (gradv I f y)

/-- The defining property of the gradient. -/
theorem inner_gradv (f : M → ℝ) (y : M) (w : TangentSpace I y) :
    inner ℝ (gradv I f y) w = mvfderiv I f y w := by
  -- Riesz representation in the (complete) fibre `TangentSpace I y`
  have hex : ∃ v : TangentSpace I y, ∀ w : TangentSpace I y, inner ℝ v w = mvfderiv I f y w :=
    ⟨(InnerProductSpace.toDual ℝ (TangentSpace I y)).symm (mvfderiv I f y),
      fun w => InnerProductSpace.toDual_symm_apply⟩
  rw [gradv, dite_eq_left hex]
  exact hex.choose_spec w

/-- The gradient is characterized by its defining property. -/
lemma gradv_eq_of_inner {f : M → ℝ} {y : M} {v : TangentSpace I y}
    (hv : ∀ w : TangentSpace I y, inner ℝ v w = mvfderiv I f y w) : gradv I f y = v := by
  apply ext_inner_right ℝ
  intro w
  rw [inner_gradv, hv]

/-- The gradient in a chart. -/
theorem gradv_chart (b : Module.Basis (Fin 2) ℝ E) {x₀ y : M}
    (hy : y ∈ (extChartAt I x₀).source) {f : M → ℝ}
    (hf : DifferentiableAt ℝ (f ∘ (extChartAt I x₀).symm) (extChartAt I x₀ y)) :
    gradv I f y = cfield I x₀ (sharp b (Gc I x₀ (extChartAt I x₀ y))
      (fderiv ℝ (f ∘ (extChartAt I x₀).symm) (extChartAt I x₀ y))) y := by
  apply gradv_eq_of_inner
  intro w
  have hz : extChartAt I x₀ y ∈ (extChartAt I x₀).target := (extChartAt I x₀).map_source hy
  calc inner ℝ (cfield I x₀ (sharp b (Gc I x₀ (extChartAt I x₀ y))
          (fderiv ℝ (f ∘ (extChartAt I x₀).symm) (extChartAt I x₀ y))) y) w
      = inner ℝ (cfield I x₀ (sharp b (Gc I x₀ (extChartAt I x₀ y))
          (fderiv ℝ (f ∘ (extChartAt I x₀).symm) (extChartAt I x₀ y))) y)
          (cfield I x₀ ((trivializationAt E (TangentSpace I : M → Type _) x₀).continuousLinearMapAt
            ℝ y w) y) := by rw [cfield_clm hy w]
    _ = Gc I x₀ (extChartAt I x₀ y) (sharp b (Gc I x₀ (extChartAt I x₀ y))
          (fderiv ℝ (f ∘ (extChartAt I x₀).symm) (extChartAt I x₀ y)))
          ((trivializationAt E (TangentSpace I : M → Type _) x₀).continuousLinearMapAt ℝ y w) :=
        (Gc_chart_apply hy _ _).symm
    _ = fderiv ℝ (f ∘ (extChartAt I x₀).symm) (extChartAt I x₀ y)
          ((trivializationAt E (TangentSpace I : M → Type _) x₀).continuousLinearMapAt ℝ y w) :=
        sharp_apply b _ (Gc_posSymm hz) _ _
    _ = mvfderiv I f y w := (mvfderiv_chart hy hf w).symm

/-- The gradient pairing in a chart. -/
theorem gpair_chart (b : Module.Basis (Fin 2) ℝ E) {x₀ y : M}
    (hy : y ∈ (extChartAt I x₀).source) {f h : M → ℝ}
    (hf : DifferentiableAt ℝ (f ∘ (extChartAt I x₀).symm) (extChartAt I x₀ y))
    (hh : DifferentiableAt ℝ (h ∘ (extChartAt I x₀).symm) (extChartAt I x₀ y)) :
    gpair I f h y = fderiv ℝ (h ∘ (extChartAt I x₀).symm) (extChartAt I x₀ y)
      (sharp b (Gc I x₀ (extChartAt I x₀ y))
        (fderiv ℝ (f ∘ (extChartAt I x₀).symm) (extChartAt I x₀ y))) := by
  rw [gpair, gradv_chart b hy hf, mvfderiv_cfield hy hh]

/-- Symmetry of the gradient pairing. -/
theorem gpair_comm (f h : M → ℝ) (y : M) : gpair I f h y = gpair I h f y := by
  show mvfderiv I h y (gradv I f y) = mvfderiv I f y (gradv I h y)
  rw [← inner_gradv h y (gradv I f y), ← inner_gradv f y (gradv I h y), real_inner_comm]

/-- Linearity of the gradient pairing in its second slot (finite sums). -/
theorem gpair_sum_right {ι : Type*} (s : Finset ι) (f : M → ℝ) (h : ι → M → ℝ) (y : M)
    (hh : ∀ i ∈ s, MDifferentiableAt I 𝓘(ℝ, ℝ) (h i) y) :
    gpair I f (fun y' => ∑ i ∈ s, h i y') y = ∑ i ∈ s, gpair I f (h i) y := by
  classical
  unfold gpair
  induction s using Finset.induction_on with
  | empty => simp [mvfderiv_const]
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, MDifferentiableAt I 𝓘(ℝ, ℝ) (h i) y := fun i hi =>
      hh i (Finset.mem_insert_of_mem hi)
    have hsum : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y' => ∑ i ∈ s, h i y') y := by
      have h1 := MDifferentiableAt.sum hs
      have h2 : (∑ i ∈ s, h i) = fun y' => ∑ i ∈ s, h i y' := by
        funext y'
        exact Finset.sum_apply y' s h
      rw [h2] at h1
      exact h1
    have e1 : (fun y' => ∑ i ∈ insert a s, h i y') = fun y' => h a y' + ∑ i ∈ s, h i y' := by
      funext y'
      exact Finset.sum_insert ha
    rw [e1, mvfderiv_fun_add (hh a (Finset.mem_insert_self a s)) hsum, Finset.sum_insert ha,
      add_apply, ih hs]

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
/-- Continuity of `sharp` in its arguments, where the Gram determinant does not vanish. -/
private lemma continuousOn_sharp {X : Type*} [TopologicalSpace X]
    (b : Module.Basis (Fin 2) ℝ E) {B : X → E →L[ℝ] E →L[ℝ] ℝ} {α : X → E →L[ℝ] ℝ}
    {s : Set X} (hB : ContinuousOn B s) (hα : ContinuousOn α s)
    (hd : ∀ x ∈ s, gdet b (B x) ≠ 0) :
    ContinuousOn (fun x => sharp b (B x) (α x)) s := by
  have hgr : ∀ i j, ContinuousOn (fun x => gr b (B x) i j) s := fun i j =>
    (hB.clm_apply continuousOn_const).clm_apply continuousOn_const
  have hαb : ∀ i, ContinuousOn (fun x => α x (b i)) s := fun i =>
    hα.clm_apply continuousOn_const
  have hgd : ContinuousOn (fun x => gdet b (B x)) s :=
    ((hgr 0 0).mul (hgr 1 1)).sub ((hgr 0 1).mul (hgr 1 0))
  have h0 : ContinuousOn (fun x => (gr b (B x) 1 1 * α x (b 0) - gr b (B x) 0 1 * α x (b 1)) /
      gdet b (B x)) s :=
    (((hgr 1 1).mul (hαb 0)).sub ((hgr 0 1).mul (hαb 1))).div₀ hgd hd
  have h1 : ContinuousOn (fun x => (gr b (B x) 0 0 * α x (b 1) - gr b (B x) 1 0 * α x (b 0)) /
      gdet b (B x)) s :=
    (((hgr 0 0).mul (hαb 1)).sub ((hgr 1 0).mul (hαb 0))).div₀ hgd hd
  exact (h0.smul continuousOn_const).add (h1.smul continuousOn_const)

/-- The gradient pairing of smooth functions is continuous. -/
theorem gpair_continuous (b : Module.Basis (Fin 2) ℝ E) {f h : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) :
    Continuous (gpair I f h) := by
  rw [continuous_iff_continuousAt]
  intro y₀
  have hT : IsOpen (extChartAt I y₀).target := isOpen_extChartAt_target y₀
  have hF : ContDiffOn ℝ ∞ (f ∘ (extChartAt I y₀).symm) (extChartAt I y₀).target :=
    Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap.contDiffOn_comp_extChartAt_symm
      y₀ hf
  have hH : ContDiffOn ℝ ∞ (h ∘ (extChartAt I y₀).symm) (extChartAt I y₀).target :=
    Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap.contDiffOn_comp_extChartAt_symm
      y₀ hh
  have hFd : ∀ z ∈ (extChartAt I y₀).target, DifferentiableAt ℝ (f ∘ (extChartAt I y₀).symm) z :=
    fun z hz => (hF.contDiffAt (hT.mem_nhds hz)).differentiableAt (by simp)
  have hHd : ∀ z ∈ (extChartAt I y₀).target, DifferentiableAt ℝ (h ∘ (extChartAt I y₀).symm) z :=
    fun z hz => (hH.contDiffAt (hT.mem_nhds hz)).differentiableAt (by simp)
  -- the pairing read in the chart at `y₀`
  let Φ : E → ℝ := fun z => fderiv ℝ (h ∘ (extChartAt I y₀).symm) z
    (sharp b (Gc I y₀ z) (fderiv ℝ (f ∘ (extChartAt I y₀).symm) z))
  have hev : Φ ∘ extChartAt I y₀ =ᶠ[𝓝 y₀] gpair I f h := by
    filter_upwards [(isOpen_extChartAt_source y₀).mem_nhds (mem_extChartAt_source (I := I) y₀)]
      with y hy
    exact (gpair_chart b hy (hFd _ ((extChartAt I y₀).map_source hy))
      (hHd _ ((extChartAt I y₀).map_source hy))).symm
  have hΦc : ContinuousOn Φ (extChartAt I y₀).target := by
    have hDF : ContinuousOn (fun z => fderiv ℝ (f ∘ (extChartAt I y₀).symm) z)
        (extChartAt I y₀).target := hF.continuousOn_fderiv_of_isOpen hT (by simp)
    have hDH : ContinuousOn (fun z => fderiv ℝ (h ∘ (extChartAt I y₀).symm) z)
        (extChartAt I y₀).target := hH.continuousOn_fderiv_of_isOpen hT (by simp)
    have hG : ContinuousOn (Gc I y₀) (extChartAt I y₀).target := (Gc_contDiffOn y₀).continuousOn
    have hS : ContinuousOn (fun z => sharp b (Gc I y₀ z)
        (fderiv ℝ (f ∘ (extChartAt I y₀).symm) z)) (extChartAt I y₀).target :=
      continuousOn_sharp b hG hDF fun z hz => (gdet_pos b _ (Gc_posSymm hz)).ne'
    exact hDH.clm_apply hS
  have hz₀ : extChartAt I y₀ y₀ ∈ (extChartAt I y₀).target :=
    (extChartAt I y₀).map_source (mem_extChartAt_source y₀)
  have hc : ContinuousAt (Φ ∘ extChartAt I y₀) y₀ :=
    (hΦc.continuousAt (hT.mem_nhds hz₀)).comp (continuousAt_extChartAt y₀)
  exact hc.congr hev

/-- The gradient pairing vanishes where the second function vanishes near the point. -/
theorem tsupport_gpair_subset_right (f h : M → ℝ) : tsupport (gpair I f h) ⊆ tsupport h := by
  apply closure_minimal _ (isClosed_tsupport h)
  intro y hy
  by_contra hyn
  apply hy
  have hev : h =ᶠ[𝓝 y] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hyn
  show mvfderiv I h y (gradv I f y) = 0
  rw [mvfderiv_congr hev, mvfderiv_const]
  rfl

end Submission.Obl.SphereFlow__StationaryLimit__energy_dissipation
