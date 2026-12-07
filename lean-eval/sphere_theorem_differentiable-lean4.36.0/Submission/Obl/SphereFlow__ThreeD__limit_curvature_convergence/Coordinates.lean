import Submission.Obl.SphereFlow__ThreeD__limit_curvature_convergence.Formula

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__ThreeD__limit_curvature_convergence

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

abbrev MetricSmooth (g : RiemannianMetric (TangentSpace I : M → Type _)) : Prop :=
  ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
    (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x))

abbrev FieldSmooth (X : (x : M) → TangentSpace I x) : Prop :=
  ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x))

lemma coordinate_smooth (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : MetricSmooth g) (x : M) (u v : E) {z : E} (hz : z ∈ (extChartAt I x).target) :
    ContDiffAt ℝ ∞ (fun y => coordMetric1 g x y u v) z := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨g.inner, hg, fun _ _ _ => rfl⟩
  exact crlG_contDiffAt x u v hz

/-- Test-field convergence gives convergence of every coordinate metric jet. -/
theorem coordinate_jets {A : Type*} {L : Filter A} [NeBot L]
    (g : A → RiemannianMetric (TangentSpace I : M → Type _))
    (g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (hs : ∀ᶠ a in L, MetricSmooth (g a))
    (hc : ∀ X Y : (x : M) → TangentSpace I x, FieldSmooth X → FieldSmooth Y →
      ∀ x : M, ∃ U ∈ 𝓝 (extChartAt I x x), ∀ k : ℕ, ∃ F,
        TendstoUniformlyOn (fun a => iteratedFDeriv ℝ k (fun z =>
          (g a).inner ((extChartAt I x).symm z) (X ((extChartAt I x).symm z))
            (Y ((extChartAt I x).symm z)))) F L U)
    (hp : ∀ x (u v : TangentSpace I x), Tendsto (fun a => (g a).inner x u v) L
      (𝓝 (g₀.inner x u v))) (x : M) (u v : E) (k : ℕ) :
    Tendsto (fun a => iteratedFDeriv ℝ k (fun z => coordMetric1 (g a) x z u v)
      (extChartAt I x x)) L
      (𝓝 (iteratedFDeriv ℝ k (fun z => coordMetric1 g₀ x z u v) (extChartAt I x x))) := by
  obtain ⟨X, hX, heX⟩ := crl_exists_field (I := I) x x (mem_chart_source H x) u
  obtain ⟨Y, hY, heY⟩ := crl_exists_field (I := I) x x (mem_chart_source H x) v
  obtain ⟨U, hU, hC⟩ := hc X Y hX hY x
  have htarget : (extChartAt I x).target ∈ 𝓝 (extChartAt I x x) :=
    extChartAt_target_mem_nhds x
  have hψ : ContinuousAt (extChartAt I x).symm (extChartAt I x x) :=
    ((contMDiffWithinAt_extChartAt_symm_target (n := ∞) x (mem_extChartAt_target x)).contMDiffAt
      htarget).continuousAt
  have hxy : ∀ᶠ z in 𝓝 (extChartAt I x x),
      X ((extChartAt I x).symm z) = frameMap I x ((extChartAt I x).symm z) u ∧
      Y ((extChartAt I x).symm z) = frameMap I x ((extChartAt I x).symm z) v := by
    have htψ : Tendsto (extChartAt I x).symm (𝓝 (extChartAt I x x)) (𝓝 x) := by
      simpa using hψ.tendsto
    exact htψ.eventually (heX.and heY)
  obtain ⟨V, hVsub, hVopen, hxV⟩ := mem_nhds_iff.mp (inter_mem hU (inter_mem htarget hxy))
  have hVU : V ⊆ U := fun z hz => (hVsub hz).1
  have hVT : V ⊆ (extChartAt I x).target := fun z hz => (hVsub hz).2.1
  have heq (a : A) : EqOn
      (fun z => (g a).inner ((extChartAt I x).symm z)
        (X ((extChartAt I x).symm z)) (Y ((extChartAt I x).symm z)))
      (fun z => coordMetric1 (g a) x z u v) V := by
    intro z hz
    simp only [coordMetric1, (hVsub hz).2.2.1, (hVsub hz).2.2.2]
  have hc' : ∀ j : ℕ, ∃ F, TendstoUniformlyOn
      (fun a => iteratedFDeriv ℝ j (fun z => coordMetric1 (g a) x z u v)) F L V := by
    intro j
    obtain ⟨F, hF⟩ := hC j
    refine ⟨F, (hF.mono hVU).congr (Eventually.of_forall fun a => ?_)⟩
    intro z hz
    exact ((heq a).eventuallyEq_of_mem (hVopen.mem_nhds hz)).iteratedFDeriv ℝ j |>.self_of_nhds
  apply (uniform_jet_limit hVopen ?_ hc' ?_ k).tendsto_at hxV
  · filter_upwards [hs] with a ha z hz
    exact coordinate_smooth (g a) ha x u v (hVT hz)
  · intro z hz
    exact hp _ _ _

end Submission.Obl.SphereFlow__ThreeD__limit_curvature_convergence
