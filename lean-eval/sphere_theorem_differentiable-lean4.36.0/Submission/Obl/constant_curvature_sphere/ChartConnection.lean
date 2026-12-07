import Submission.Obl.constant_curvature_sphere.LocalConnection

open Bundle CovariantDerivative Set Filter ContinuousLinearMap
open scoped Manifold ContDiff Topology

namespace Submission.Obl.constant_curvature_sphere
namespace ChartConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

noncomputable abbrev triv (x₀ : M) := trivializationAt E (TangentSpace I) x₀

noncomputable def domain (x₀ : M) : Set M := (triv (I := I) x₀).baseSet

noncomputable def coord (x₀ : M) (Y : ∀ x : M, TangentSpace I x) (x : M) : E :=
  (triv (I := I) x₀).continuousLinearMapAt ℝ x (Y x)

noncomputable def lift (x₀ : M) (f : M → E) (x : M) : TangentSpace I x :=
  (triv (I := I) x₀).symmL ℝ x (f x)

theorem domain_eq (x₀ : M) : domain (I := I) x₀ = (chartAt H x₀).source :=
  TangentBundle.trivializationAt_baseSet x₀

theorem open_domain (x₀ : M) : IsOpen (domain (I := I) x₀) :=
  (triv (I := I) x₀).open_baseSet

theorem mem_domain (x₀ : M) : x₀ ∈ domain (I := I) x₀ :=
  mem_baseSet_trivializationAt E (TangentSpace I) x₀

theorem coord_lift (x₀ : M) (f : M → E) {x : M} (hx : x ∈ domain (I := I) x₀) :
    coord (I := I) x₀ (lift x₀ f) x = f x :=
  (triv (I := I) x₀).continuousLinearMapAt_symmL hx (f x)

theorem lift_coord (x₀ : M) (Y : ∀ x : M, TangentSpace I x) {x : M}
    (hx : x ∈ domain (I := I) x₀) : lift x₀ (coord x₀ Y) x = Y x :=
  (triv (I := I) x₀).symmL_continuousLinearMapAt hx (Y x)

private theorem coord_eventuallyEq (x₀ : M) (Y : ∀ x : M, TangentSpace I x) {x : M}
    (hx : x ∈ domain (I := I) x₀) :
    coord x₀ Y =ᶠ[𝓝 x] (fun y ↦ ((triv x₀) (TotalSpace.mk' E y (Y y))).2) := by
  filter_upwards [(open_domain (I := I) x₀).mem_nhds hx] with y hy
  simp only [coord, Trivialization.continuousLinearMapAt_apply,
    Trivialization.linearMapAt_apply, show y ∈ (triv (I := I) x₀).baseSet from hy, ite_true]

/-- Smoothness of a vector field in a fixed tangent-bundle chart. -/
theorem contMDiffAt_coord_iff (x₀ : M) {Y : ∀ x : M, TangentSpace I x} {x : M}
    (hx : x ∈ domain (I := I) x₀) :
    ContMDiffAt I 𝓘(ℝ, E) ∞ (coord x₀ Y) x ↔ ContMDiffAt I I.tangent ∞ (T% Y) x := by
  have ht : MemTrivializationAtlas (triv (I := I) x₀) := inferInstance
  rw [(coord_eventuallyEq x₀ Y hx).contMDiffAt_iff]
  exact ((triv (I := I) x₀).contMDiffAt_section_iff hx).symm

/-- Differentiability of a vector field in a fixed tangent-bundle chart. -/
theorem mdifferentiableAt_coord_iff (x₀ : M) {Y : ∀ x : M, TangentSpace I x} {x : M}
    (hx : x ∈ domain (I := I) x₀) :
    MDifferentiableAt I 𝓘(ℝ, E) (coord x₀ Y) x ↔ MDifferentiableAt I I.tangent (T% Y) x := by
  have ht : MemTrivializationAtlas (triv (I := I) x₀) := inferInstance
  rw [(coord_eventuallyEq x₀ Y hx).mdifferentiableAt_iff]
  exact ((triv (I := I) x₀).mdifferentiableAt_section_iff I Y hx).symm

theorem contMDiffAt_lift (x₀ : M) {f : M → E} {x : M}
    (hx : x ∈ domain (I := I) x₀) (hf : ContMDiffAt I 𝓘(ℝ, E) ∞ f x) :
    ContMDiffAt I I.tangent ∞ (T% (lift (I := I) x₀ f)) x := by
  apply (contMDiffAt_coord_iff x₀ hx).mp
  apply hf.congr_of_eventuallyEq
  exact Filter.eventuallyEq_of_mem ((open_domain (I := I) x₀).mem_nhds hx)
    (fun y hy ↦ coord_lift x₀ f hy)

theorem contMDiffOn_lift_const (x₀ : M) (v : E) :
    ContMDiffOn I I.tangent ∞ (T% (lift (I := I) x₀ (fun _ ↦ v))) (domain (I := I) x₀) :=
  fun _ hx ↦ (contMDiffAt_lift x₀ hx contMDiffAt_const).contMDiffWithinAt

/-- The connection obtained by differentiating coordinates in a fixed trivialization. -/
noncomputable def flatDerivative (x₀ : M) (Y : ∀ x : M, TangentSpace I x) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  ((triv (I := I) x₀).symmL ℝ x).comp (mvfderiv I (coord x₀ Y) x)

theorem isCovariantDerivativeOn_flatDerivative (x₀ : M) :
    IsCovariantDerivativeOn E (flatDerivative (I := I) x₀) (domain (I := I) x₀) := by
  constructor
  · intro X Y x hX hY hx
    have he : coord x₀ (X + Y) = coord x₀ X + coord x₀ Y := by
      funext y
      simp only [coord, Pi.add_apply, map_add]
    unfold flatDerivative
    rw [he, mvfderiv_add ((mdifferentiableAt_coord_iff x₀ hx).mpr hX)
      ((mdifferentiableAt_coord_iff x₀ hx).mpr hY), ContinuousLinearMap.comp_add]
  · intro Y f x hY hf hx
    have he : coord x₀ (f • Y) = f • coord x₀ Y := by
      funext y
      simp only [coord, Pi.smul_apply', map_smul]
    unfold flatDerivative
    rw [he, mvfderiv_smul hf ((mdifferentiableAt_coord_iff x₀ hx).mpr hY)]
    ext v
    simp only [comp_apply, add_apply, smul_apply, smulRight_apply, map_add, map_smul]
    rw [show (triv (I := I) x₀).symmL ℝ x (coord x₀ Y x) = Y x from lift_coord x₀ Y hx]

variable [FiniteDimensional ℝ E]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

/-- Christoffel coefficients, formed as the difference from coordinate differentiation. -/
noncomputable def gamma (x₀ x : M) : E →L[ℝ] E →L[ℝ] E :=
  let t := triv (I := I) x₀
  let D := cov.isCovariantDerivativeOn.difference (isCovariantDerivativeOn_flatDerivative x₀) x
  LinearMap.toContinuousLinearMap
    { toFun := fun h ↦ LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ t.continuousLinearMapAt ℝ x (D (t.symmL ℝ x v) (t.symmL ℝ x h))
          map_add' := fun v w ↦ by simp
          map_smul' := fun a v ↦ by simp }
      map_add' := fun h k ↦ by ext v; simp
      map_smul' := fun a h ↦ by ext v; simp }

/-- The coordinate formula for covariant differentiation. -/
theorem coord_cov (x₀ : M) {Y : ∀ x : M, TangentSpace I x} {x : M}
    (hx : x ∈ domain (I := I) x₀) (hY : MDifferentiableAt I I.tangent (T% Y) x)
    (w : TangentSpace I x) :
    (triv (I := I) x₀).continuousLinearMapAt ℝ x (cov Y x w) =
      mvfderiv I (coord x₀ Y) x w +
        gamma cov x₀ x ((triv (I := I) x₀).continuousLinearMapAt ℝ x w) (coord x₀ Y x) := by
  have hd := cov.isCovariantDerivativeOn.difference_apply
    (isCovariantDerivativeOn_flatDerivative x₀) hx hY
  have he := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x ↦
    (triv (I := I) x₀).continuousLinearMapAt ℝ x (L w)) hd
  simp only [sub_apply, map_sub, flatDerivative, comp_apply,
    (triv (I := I) x₀).continuousLinearMapAt_symmL hx] at he
  rw [← sub_eq_iff_eq_add']
  exact he.symm.trans (by
    change _ = (triv (I := I) x₀).continuousLinearMapAt ℝ x
      ((cov.isCovariantDerivativeOn.difference (isCovariantDerivativeOn_flatDerivative x₀) x)
        ((triv (I := I) x₀).symmL ℝ x (coord x₀ Y x))
        ((triv (I := I) x₀).symmL ℝ x ((triv (I := I) x₀).continuousLinearMapAt ℝ x w)))
    simp only [coord, (triv (I := I) x₀).symmL_continuousLinearMapAt hx])

theorem gamma_apply (x₀ : M) {x : M} (hx : x ∈ domain (I := I) x₀) (h v : E) :
    gamma cov x₀ x h v = coord x₀
      (fun y ↦ cov (lift x₀ (fun _ ↦ v)) y (lift x₀ (fun _ ↦ h) y)) x := by
  have hY := (contMDiffAt_lift (I := I) x₀ hx (contMDiffAt_const (n := ∞) (c := v))).mdifferentiableAt (by simp)
  have hd := coord_cov cov x₀ hx hY (lift x₀ (fun _ ↦ h) x)
  have he : coord (I := I) x₀ (lift x₀ (fun _ ↦ v)) =ᶠ[𝓝 x] (fun _ ↦ v) :=
    Filter.eventuallyEq_of_mem ((open_domain (I := I) x₀).mem_nhds hx)
      (fun y hy ↦ coord_lift x₀ (fun _ ↦ v) hy)
  have he' : mvfderiv I (coord (I := I) x₀ (lift x₀ (fun _ ↦ v))) x = 0 := by
    unfold mvfderiv
    rw [he.mfderiv_eq]
    simp
  rw [he', zero_apply, zero_add, coord_lift x₀ (fun _ ↦ v) hx] at hd
  simpa only [coord, lift, (triv (I := I) x₀).continuousLinearMapAt_symmL hx] using hd.symm

variable [T2Space M] [ContMDiffCovariantDerivative cov ∞]

/-- The Christoffel coefficients of a smooth connection are smooth in the chart. -/
theorem contMDiffOn_gamma (x₀ : M) :
    ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E) ∞ (gamma cov x₀) (domain (I := I) x₀) := by
  intro x hx
  apply ContMDiffAt.contMDiffWithinAt
  apply contMDiffAt_clm_of_apply
  intro h
  apply contMDiffAt_clm_of_apply
  intro v
  have hc := contMDiffOn_cov_apply cov (open_domain (I := I) x₀)
    (contMDiffOn_lift_const x₀ h) (contMDiffOn_lift_const x₀ v)
  apply ((contMDiffAt_coord_iff x₀ hx).mpr
    (hc.contMDiffAt ((open_domain (I := I) x₀).mem_nhds hx))).congr_of_eventuallyEq
  exact Filter.eventuallyEq_of_mem ((open_domain (I := I) x₀).mem_nhds hx)
    (fun y hy ↦ gamma_apply cov x₀ hy h v)

end ChartConnection
end Submission.Obl.constant_curvature_sphere
