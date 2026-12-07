import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.MetricRate

open Set
open scoped Topology ContDiff Manifold
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization

open NavierStokes.ParametricODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless] [CompactSpace M]

variable (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (S : Set ℝ)
    (hS : UniqueDiffOn ℝ S) (hg : MetricTests g S)
    (b : ℝ) (hb : 0 ≤ b) (hsubset : Icc 0 b ⊆ S)

/-- The continuous time-connection coefficient at a fixed base point. -/
noncomputable def timeCoefficient (x : M) : Coefficient 0 b E :=
  ⟨fun t => timeGenerator g S t x,
    (timeGenerator_time_smooth g S hS hg x).continuousOn.comp_continuous
      continuous_subtype_val (fun t => hsubset t.2)⟩

/-- Uhlenbeck time transport, indexed intrinsically by the fixed tangent fiber. -/
noncomputable def timeTransport (t : ℝ) (x : M) : E →L[ℝ] E :=
  linearTransport hb (timeCoefficient g S hS hg b hsubset x) t

theorem timeTransport_initial (x : M) :
    timeTransport g S hS hg b hb hsubset 0 x = ContinuousLinearMap.id ℝ E :=
  linearTransport_initial hb _

theorem timeTransport_hasDerivWithinAt (x : M) (v : E) {t : ℝ} (ht : t ∈ Icc 0 b) :
    HasDerivWithinAt (fun r => timeTransport g S hS hg b hb hsubset r x v)
      (timeGenerator g S t x (timeTransport g S hS hg b hb hsubset t x v)) (Icc 0 b) t :=
  linearTransport_hasDerivWithinAt hb _ v ht

/-- Orthonormality is preserved from the initial metric to every later metric. -/
theorem timeTransport_preserves (x : M) {t : ℝ} (ht : t ∈ Icc 0 b) (v w : E) :
    (g t).inner x (timeTransport g S hS hg b hb hsubset t x v)
      (timeTransport g S hS hg b hb hsubset t x w) = (g 0).inner x v w := by
  let G : ℝ → E →L[ℝ] E →L[ℝ] ℝ := fun r => metricAt (g r) x
  let H : ℝ → E →L[ℝ] E →L[ℝ] ℝ := metricRate G S
  have hd (s : ℝ) (hs : s ∈ Icc 0 b) :
      HasDerivWithinAt G ((-2 : ℝ) • H s) (Icc 0 b) s := by
    have hdiff : DifferentiableWithinAt ℝ G S s :=
      (metric_time_smooth g S hg x).differentiableOn (by simp) s (hsubset hs)
    have hder : HasDerivWithinAt G ((-2 : ℝ) • H s) S s :=
      metricRate_hasDerivWithinAt (E := E) (G := G) hdiff
    exact HasDerivWithinAt.mono (F := E →L[ℝ] E →L[ℝ] ℝ) (f := G) hder hsubset
  exact metricTransport_preserves hb (timeCoefficient g S hS hg b hsubset x) G H hd
    (fun s _ => metric_inner_isInvertible (g s) x)
    (fun s _ => (g s).symm x)
    (fun s hs => metricRate_symmetric (hS s (hsubset hs)) (hsubset hs)
      ((metric_time_smooth g S hg x).differentiableOn (by simp) s (hsubset hs))
      (fun r _ => (g r).symm x)) (fun _ => rfl) ht v w

/-- The time transport covers every orthonormal frame at the later time. -/
theorem timeTransport_bijective (x : M) {t : ℝ} (ht : t ∈ Icc 0 b) :
    Function.Bijective (timeTransport g S hS hg b hb hsubset t x) := by
  have hi : Function.Injective (timeTransport g S hS hg b hb hsubset t x) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have he := timeTransport_preserves g S hS hg b hb hsubset x ht v v
    rw [hv] at he
    have hz : (g 0).inner x v v = 0 := by simpa using he.symm
    by_contra hn
    exact (g 0).pos x v hn |>.ne' hz
  exact ⟨hi, (LinearMap.injective_iff_surjective
    (f := (timeTransport g S hS hg b hb hsubset t x).toLinearMap)).mp hi⟩

/-- A genuine differentiable curve representing each transported vector on the
closed interval, including its right endpoint. -/
theorem timeTransport_extension (x : M) (v : E) :
    ∃ f : ℝ → E,
      EqOn f (fun r => timeTransport g S hS hg b hb hsubset r x v) (Icc 0 b) ∧
      ∀ t ∈ Icc 0 b, HasDerivAt f (timeGenerator g S t x (f t)) t := by
  let A := timeCoefficient g S hS hg b hsubset x
  refine ⟨solutionExtension hb A v 0, ?_, ?_⟩
  · intro t ht
    change solutionExtension hb A v 0 t = linearTransport hb A t v
    rw [linearTransport_apply, solutionExtension_coe hb A v 0 ⟨t, ht⟩]
    exact (extend_coe hb _ ⟨t, ht⟩).symm
  · intro t ht
    convert solutionExtension_hasDerivAt hb A v 0 ⟨t, ht⟩ using 1 <;>
      simp only [ContinuousMap.zero_apply, add_zero] <;> rfl

end Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
