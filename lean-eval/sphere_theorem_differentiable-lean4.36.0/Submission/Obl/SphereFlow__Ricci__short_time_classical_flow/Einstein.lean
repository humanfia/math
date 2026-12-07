import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Scaling

/-! Explicit short-time classical Ricci flow for Einstein initial metrics,
including shrinking and expanding solutions. -/

open Bundle
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow

/-- Use an arbitrary positive value wherever a proposed scale is not positive. -/
noncomputable def positiveScale (a : ℝ) : ℝ := if 0 < a then a else 1

lemma positiveScale_pos (a : ℝ) : 0 < positiveScale a := by
  classical
  unfold positiveScale
  split_ifs with h
  · exact h
  · exact zero_lt_one

@[simp] lemma positiveScale_of_pos {a : ℝ} (ha : 0 < a) : positiveScale a = a :=
  ite_eq_left ha

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- The Einstein solution `(1 - 2 κ t) g`, with arbitrary metric values after
its positive scale ceases to exist. -/
noncomputable def einsteinMetric
    (g : RiemannianMetric (TangentSpace I : M → Type _)) (κ t : ℝ) :
    RiemannianMetric (TangentSpace I : M → Type _) :=
  scaleMetric g (positiveScale (1 - 2 * κ * t)) (positiveScale_pos _)

@[simp] lemma einsteinMetric_zero
    (g : RiemannianMetric (TangentSpace I : M → Type _)) (κ : ℝ) :
    einsteinMetric g κ 0 = g := by
  simp [einsteinMetric]

lemma einsteinMetric_inner
    (g : RiemannianMetric (TangentSpace I : M → Type _)) (κ t : ℝ)
    (ht : 0 < 1 - 2 * κ * t) (x : M) (v w : TangentSpace I x) :
    (einsteinMetric g κ t).inner x v w = (1 - 2 * κ * t) * g.inner x v w := by
  simp [einsteinMetric, ht]

lemma jointlySmooth_einsteinMetric
    (g : RiemannianMetric (TangentSpace I : M → Type _)) (hg : SmoothMetric g)
    (κ : ℝ) (D : Set ℝ) (hD : ∀ t ∈ D, 0 < 1 - 2 * κ * t) :
    JointlySmooth (einsteinMetric g κ) D := by
  apply (jointlySmooth_const g hg D).scaleMetric
  have hs : ContDiff ℝ ∞ (fun t : ℝ => 1 - 2 * κ * t) := by fun_prop
  exact hs.contDiffOn.congr (fun t ht => positiveScale_of_pos (hD t ht))

/-- The explicit affine metric solves the full frozen flow equation on every
interval where its scale is positive. -/
theorem einstein_classicalFlow
    (g : RiemannianMetric (TangentSpace I : M → Type _)) (hg : SmoothMetric g)
    (c : CovariantDerivative I E (TangentSpace I : M → Type _))
    (R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (hG : GeometryWitness g c R)
    (κ : ℝ) (hEin : ∀ x (v : TangentSpace I x),
      LinearMap.trace ℝ E (((R x).flip v).flip v) = κ * g.inner x v v)
    (L : WithTop ℝ) (hL : ∀ t ∈ timeDomain L, 0 < 1 - 2 * κ * t) :
    ClassicalFlow L (einsteinMetric g κ) (fun _ => c) (fun _ => R) := by
  rw [classicalFlow_iff]
  refine ⟨jointlySmooth_einsteinMetric g hg κ _ hL, fun t ht => ⟨?_, ?_⟩⟩
  · exact hG.scaleMetric hg _ (positiveScale_pos _)
  · intro x v
    rw [hEin]
    have hd : HasDerivAt (fun s : ℝ => (1 - 2 * κ * s) * g.inner x v v)
        (-2 * (κ * g.inner x v v)) t := by
      convert (((hasDerivAt_id t).const_mul (2 * κ)).const_sub 1).mul_const
        (g.inner x v v) using 1
      · simp only [id_eq]
      · ring
    exact hd.hasDerivWithinAt.congr_of_mem
      (fun s hs => einsteinMetric_inner g κ s (hL s hs) x v v) ht

variable [I.Boundaryless] [CompactSpace M]

/-- Einstein initial metrics, with either sign of the Einstein constant, have
positive short-time classical flows. -/
theorem short_time_of_einstein
    (g₀ : RiemannianMetric (TangentSpace I : M → Type _)) (hg₀ : SmoothMetric g₀)
    (κ : ℝ) (hEin : ∀ x (v : TangentSpace I x),
      ricciForm g₀ hg₀ x v = κ * g₀.inner x v v) :
    ∃ (T : ℝ) (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
      (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
      (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E),
      0 < T ∧ g 0 = g₀ ∧ ClassicalFlow T g c R := by
  have hcont : Continuous (fun t : ℝ => 1 - 2 * κ * t) := by fun_prop
  have hn : {t : ℝ | 0 < 1 - 2 * κ * t} ∈ 𝓝 (0 : ℝ) :=
    hcont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 - 2 * κ * 0))
  obtain ⟨T, hT, hsub⟩ := Metric.mem_nhds_iff.mp hn
  have hpos : ∀ t ∈ timeDomain (T : WithTop ℝ), 0 < 1 - 2 * κ * t := by
    intro t ht
    rw [timeDomain_coe] at ht
    apply hsub
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg ht.1] using ht.2
  let G := metricGeometry g₀ hg₀
  exact ⟨T, einsteinMetric g₀ κ, fun _ => G.connection, fun _ => G.curvature,
    hT, einsteinMetric_zero g₀ κ,
    einstein_classicalFlow g₀ hg₀ G.connection G.curvature G.property κ hEin T hpos⟩

end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
