import Submission.Obl.SphereFlow__ThreeD__bounded_ricci_flow_extension.Endpoint
import Submission.Obl.SphereFlow__ThreeD__bounded_ricci_flow_extension.Geometry
import Submission.Obl.SphereFlow__metric_regularity

namespace Submission.Obl.SphereFlow__ThreeD__bounded_ricci_flow_extension

open Set Filter Bundle
open scoped Topology Manifold ContDiff
open Submission.Obl.SphereFlow__Ricci__maximalize_classical_flow (Flow)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {T B : ℝ}
  {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
  {c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}
  {gT : RiemannianMetric (TangentSpace I : M → Type _)}

/-- The time Lipschitz estimate persists at the left endpoint limit. -/
lemma quadratic_endpoint_error (hF : Flow I M T g c R) (hT : 0 < T) (hB : 0 ≤ B)
    (hb : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
      |LinearMap.trace ℝ E (((R t x).flip v).flip v)| ≤ B * (g t).inner x v v)
    (hlim : ∀ x (v : TangentSpace I x),
      Tendsto (fun t => (g t).inner x v v) (𝓝[<] T) (𝓝 (gT.inner x v v)))
    {t : ℝ} (ht : t ∈ Ico 0 T) (x : M) (v : TangentSpace I x) :
    |gT.inner x v v - (g t).inner x v v| ≤
      (2 * B) * (Real.exp (2 * B * T) * (g 0).inner x v v) * (T - t) := by
  have hid : Tendsto (fun s : ℝ => s) (𝓝[<] T) (𝓝 T) := nhdsWithin_le_nhds
  have hr : Tendsto
      (fun s => (2 * B) * (Real.exp (2 * B * T) * (g 0).inner x v v) * |s - t|)
      (𝓝[<] T)
      (𝓝 ((2 * B) * (Real.exp (2 * B * T) * (g 0).inner x v v) * |T - t|)) :=
    tendsto_const_nhds.mul ((hid.sub_const t).abs)
  rw [abs_of_pos (sub_pos.mpr ht.2)] at hr
  apply le_of_tendsto_of_tendsto ((hlim x v).sub_const ((g t).inner x v v)).abs hr
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (eventually_ge_nhds hT)] with s hs hs0
  exact quadratic_sub_bound hF hT hB hb ht ⟨hs0, hs⟩ x v

/-- Polarization makes the endpoint error uniform on vectors of bounded initial length. -/
lemma inner_endpoint_error (hF : Flow I M T g c R) (hT : 0 < T) (hB : 0 ≤ B)
    (hb : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
      |LinearMap.trace ℝ E (((R t x).flip v).flip v)| ≤ B * (g t).inner x v v)
    (hlim : ∀ x (v : TangentSpace I x),
      Tendsto (fun t => (g t).inner x v v) (𝓝[<] T) (𝓝 (gT.inner x v v)))
    {t : ℝ} (ht : t ∈ Ico 0 T) (x : M) (u v : TangentSpace I x) :
    |gT.inner x u v - (g t).inner x u v| ≤
      B * Real.exp (2 * B * T) * (T - t) *
        ((g 0).inner x u u + (g 0).inner x v v) := by
  have hp := quadratic_endpoint_error hF hT hB hb hlim ht x (u + v)
  have hm := quadratic_endpoint_error hF hT hB hb hlim ht x (u - v)
  simp only [map_add, map_sub, add_apply, sub_apply,
    (g 0).symm x v u, (g t).symm x v u, gT.symm x v u, abs_le] at hp hm
  rw [abs_le]
  constructor <;> nlinarith [hp.1, hp.2, hm.1, hm.2]

/-- Bounded test fields see uniform convergence, with respect to the initial metric. -/
lemma inner_tendstoUniformly_of_bound (hF : Flow I M T g c R)
    (hT : 0 < T) (hB : 0 ≤ B)
    (hb : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
      |LinearMap.trace ℝ E (((R t x).flip v).flip v)| ≤ B * (g t).inner x v v)
    (hlim : ∀ x (v : TangentSpace I x),
      Tendsto (fun t => (g t).inner x v v) (𝓝[<] T) (𝓝 (gT.inner x v v)))
    (X Y : (x : M) → TangentSpace I x) {C : ℝ}
    (hC : ∀ x, (g 0).inner x (X x) (X x) + (g 0).inner x (Y x) (Y x) ≤ C) :
    TendstoUniformly (fun t x => (g t).inner x (X x) (Y x))
      (fun x => gT.inner x (X x) (Y x)) (𝓝[<] T) := by
  have hid : Tendsto (fun s : ℝ => s) (𝓝[<] T) (𝓝 T) := nhdsWithin_le_nhds
  have he : Tendsto (fun t => B * Real.exp (2 * B * T) * (T - t) * C)
      (𝓝[<] T) (𝓝 0) := by
    simpa only [sub_self, mul_zero, zero_mul] using
      ((tendsto_const_nhds (x := B * Real.exp (2 * B * T))).mul
        ((tendsto_const_nhds (x := T)).sub hid)).mul_const C
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (eventually_ge_nhds hT),
    he.eventually (gt_mem_nhds hε)] with t ht ht0 heps
  intro x
  rw [Real.dist_eq]
  apply lt_of_le_of_lt (inner_endpoint_error hF hT hB hb hlim ⟨ht0, ht⟩ x (X x) (Y x))
  apply lt_of_le_of_lt _ heps
  exact mul_le_mul_of_nonneg_left (hC x)
    (mul_nonneg (mul_nonneg hB (Real.exp_pos _).le) (sub_nonneg.mpr ht.le))

/-- On a compact manifold, the metric pairings of smooth fields converge uniformly. -/
lemma inner_tendstoUniformly [CompactSpace M] (hF : Flow I M T g c R)
    (hT : 0 < T) (hB : 0 ≤ B)
    (hb : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
      |LinearMap.trace ℝ E (((R t x).flip v).flip v)| ≤ B * (g t).inner x v v)
    (hlim : ∀ x (v : TangentSpace I x),
      Tendsto (fun t => (g t).inner x v v) (𝓝[<] T) (𝓝 (gT.inner x v v)))
    (X Y : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)))
    (hY : ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x))) :
    TendstoUniformly (fun t x => (g t).inner x (X x) (Y x))
      (fun x => gT.inner x (X x) (Y x)) (𝓝[<] T) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g 0⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨(g 0).inner, flow_metric_slice hF ⟨le_rfl, hT⟩, fun _ _ _ => rfl⟩
  have hXX' : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞
      (fun x => @inner ℝ (TangentSpace I x) _ (X x) (X x)) :=
    ContMDiff.inner_bundle (E := TangentSpace I) hX hX
  have hYY' : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞
      (fun x => @inner ℝ (TangentSpace I x) _ (Y x) (Y x)) :=
    ContMDiff.inner_bundle (E := TangentSpace I) hY hY
  have hXX : Continuous (fun x => (g 0).inner x (X x) (X x)) := hXX'.continuous
  have hYY : Continuous (fun x => (g 0).inner x (Y x) (Y x)) := hYY'.continuous
  obtain ⟨C, hC⟩ := (isCompact_range (hXX.add hYY)).bddAbove
  exact inner_tendstoUniformly_of_bound hF hT hB hb hlim X Y
    (fun x => hC (mem_range_self x))

/-- The endpoint metric has continuous pairings against all smooth test fields. -/
lemma endpoint_inner_continuous [CompactSpace M] (hF : Flow I M T g c R)
    (hT : 0 < T) (hB : 0 ≤ B)
    (hb : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
      |LinearMap.trace ℝ E (((R t x).flip v).flip v)| ≤ B * (g t).inner x v v)
    (hlim : ∀ x (v : TangentSpace I x),
      Tendsto (fun t => (g t).inner x v v) (𝓝[<] T) (𝓝 (gT.inner x v v)))
    (X Y : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)))
    (hY : ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x))) :
    Continuous (fun x => gT.inner x (X x) (Y x)) := by
  apply (inner_tendstoUniformly hF hT hB hb hlim X Y hX hY).continuous
  apply Filter.Eventually.frequently
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (eventually_ge_nhds hT)] with t ht ht0
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g t⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨(g t).inner, flow_metric_slice hF ⟨ht0, ht⟩, fun _ _ _ => rfl⟩
  have hXY : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞
      (fun x => @inner ℝ (TangentSpace I x) _ (X x) (Y x)) :=
    ContMDiff.inner_bundle (E := TangentSpace I) hX hY
  exact hXY.continuous

/-- Continuous pairings with smooth fields detect continuity of a metric section. -/
lemma metric_continuous_of_pairings [T2Space M]
    (g₁ : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      Continuous (fun x => g₁.inner x (X x) (Y x))) :
    Continuous (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₁.inner x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [FiberBundle.continuousAt_section]
  simp only [hom_trivializationAt_apply]
  apply continuousAt_clm_apply.mpr
  intro u
  apply continuousAt_clm_apply.mpr
  intro v
  obtain ⟨X, hX, heX⟩ :=
    Submission.Obl.SphereFlow__metric_regularity.exists_smooth_symm (I := I) x u
  obtain ⟨Y, hY, heY⟩ :=
    Submission.Obl.SphereFlow__metric_regularity.exists_smooth_symm (I := I) x v
  apply (hg X Y hX hY).continuousAt.congr_of_eventuallyEq
  filter_upwards [heX, heY,
    (trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E (TangentSpace I) x)] with y hXy hYy hy
  rw [inCoordinates_apply_eq₂ hy hy (by simp)]
  simp [hXy, hYy]

/-- Bounded Ricci gives continuity, positivity and a quantitative convergence rate
for the endpoint metric. Spatial differentiability is a separate estimate. -/
lemma exists_continuous_endpoint_metric [T2Space M] [CompactSpace M]
    (hF : Flow I M T g c R) (hT : 0 < T) (hB : 0 ≤ B)
    (hb : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
      |LinearMap.trace ℝ E (((R t x).flip v).flip v)| ≤ B * (g t).inner x v v) :
    ∃ gT : RiemannianMetric (TangentSpace I : M → Type _),
      (∀ x (u v : TangentSpace I x),
        Tendsto (fun t => (g t).inner x u v) (𝓝[<] T) (𝓝 (gT.inner x u v))) ∧
      Continuous (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (gT.inner x)) ∧
      (∀ x (v : TangentSpace I x),
        Real.exp (-(2 * B * T)) * (g 0).inner x v v ≤ gT.inner x v v) ∧
      (∀ t ∈ Ico 0 T, ∀ x (u v : TangentSpace I x),
        |gT.inner x u v - (g t).inner x u v| ≤
          B * Real.exp (2 * B * T) * (T - t) *
            ((g 0).inner x u u + (g 0).inner x v v)) := by
  obtain ⟨gT, hlim, hpos⟩ := exists_endpoint_metric hF hT hB hb
  have hdiag := fun x v => hlim x v v
  refine ⟨gT, hlim, ?_, hpos, ?_⟩
  · exact metric_continuous_of_pairings gT
      (endpoint_inner_continuous hF hT hB hb hdiag)
  · intro t ht x u v
    exact inner_endpoint_error hF hT hB hb hdiag ht x u v

end Submission.Obl.SphereFlow__ThreeD__bounded_ricci_flow_extension
