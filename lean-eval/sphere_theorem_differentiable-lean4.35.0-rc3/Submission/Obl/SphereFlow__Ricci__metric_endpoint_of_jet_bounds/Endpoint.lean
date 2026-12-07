import Submission.Obl.SphereFlow__Ricci__metric_endpoint_of_jet_bounds.Local

/-!
# Assembly of the endpoint metric

Local smooth extensions determine pointwise limits. The lower metric bound makes these
limits positive definite. Uniqueness of scalar limits identifies the resulting metric with
every local extension, so the extended family is smooth on the closed time slab.
-/

open Bundle Set Filter Topology
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__Ricci__metric_endpoint_of_jet_bounds

set_option synthInstance.maxHeartbeats 400000

section Slab

variable {E : Type*} [TopologicalSpace E] {F : Type*} [TopologicalSpace F]

theorem mem_closure_top_face {a T : ℝ} (ha : a < T) {s : Set E} {z : E} (hz : z ∈ s) :
    (T, z) ∈ closure (Ioo a T ×ˢ s) := by
  rw [closure_prod_eq, closure_Ioo ha.ne]
  exact ⟨⟨ha.le, le_rfl⟩, subset_closure hz⟩

theorem tendsto_top_face {a T : ℝ} (ha : a < T) {s : Set E} {z : E} (hz : z ∈ s)
    {f : ℝ × E → F} (hf : ContinuousOn f (closure (Ioo a T ×ˢ s))) :
    Tendsto (fun t => f (t, z)) (𝓝[<] T) (𝓝 (f (T, z))) := by
  apply (hf _ (mem_closure_top_face ha hz)).tendsto.comp
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · exact (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  · filter_upwards [Ioo_mem_nhdsLT ha] with t ht
    exact subset_closure ⟨ht, hz⟩

end Slab

section Endpoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [T2Space M]

/-- Every local continuous extension has the coordinates of the pointwise limit metric on
its top face. -/
theorem local_extension_top_eq {T : ℝ} (hT : 0 < T)
    {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
    {gT : RiemannianMetric (TangentSpace I : M → Type _)}
    (hlim : ∀ x : M, Tendsto (fun t => asBilin ((g t).inner x)) (𝓝[<] T)
      (𝓝 (asBilin (gT.inner x))))
    {x₀ : M} {r : ℝ} {F : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ}
    (hsub : Metric.ball (extChartAt I x₀ x₀) r ⊆ (extChartAt I x₀).target)
    (hF : ContinuousOn F (closure (Ioo (T / 2) T ×ˢ Metric.ball (extChartAt I x₀ x₀) r)))
    (heq : EqOn F (coordFun (fun t => (g t).inner) x₀)
      (Ioo (T / 2) T ×ˢ Metric.ball (extChartAt I x₀ x₀) r))
    {z : E} (hz : z ∈ Metric.ball (extChartAt I x₀ x₀) r) :
    F (T, z) = coordFun (fun _ => gT.inner) x₀ (T, z) := by
  have hhalf : T / 2 < T := by linarith
  have htF := tendsto_top_face hhalf hz hF
  ext v w
  rw [coordFun_apply _ x₀ (hsub hz)]
  have hleft := ((continuous_eval₂ v w).tendsto _).comp htF
  have hright := ((continuous_eval₂ (E := E)
    ((trivializationAt E (TangentSpace I) x₀).symm ((extChartAt I x₀).symm z) v)
    ((trivializationAt E (TangentSpace I) x₀).symm ((extChartAt I x₀).symm z) w)).tendsto _).comp
      (hlim ((extChartAt I x₀).symm z))
  apply tendsto_nhds_unique hleft
  apply hright.congr'
  filter_upwards [Ioo_mem_nhdsLT hhalf] with t ht
  dsimp only [Function.comp_apply, asBilin]
  rw [heq ⟨ht, hz⟩, coordFun_apply _ x₀ (hsub hz)]
  rfl

/-- The endpoint construction requires only the lower metric bound and smooth local
extensions of the coordinate bilinear forms. -/
theorem exists_endpoint_of_local_extensions {T : ℝ} (hT : 0 < T)
    {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => @TotalSpace.mk' M
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        (E →L[ℝ] E →L[ℝ] ℝ) p.2 ((g p.1).inner p.2)) (Ico 0 T ×ˢ univ))
    (A : ℝ) (hA : 1 ≤ A)
    (hlow : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M, ∀ v : TangentSpace I x,
      A⁻¹ * (g 0).inner x v v ≤ (g t).inner x v v)
    (hext : ∀ x₀ : M, ∃ r > 0, ∃ F : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ,
      Metric.ball (extChartAt I x₀ x₀) r ⊆ (extChartAt I x₀).target ∧
      ContDiffOn ℝ ∞ F (closure (Ioo (T / 2) T ×ˢ Metric.ball (extChartAt I x₀ x₀) r)) ∧
      EqOn F (coordFun (fun t => (g t).inner) x₀)
        (Ioo (T / 2) T ×ˢ Metric.ball (extChartAt I x₀ x₀) r)) :
    ∃ h : ℝ → RiemannianMetric (TangentSpace I : M → Type _),
      (∀ t ∈ Ico (0 : ℝ) T, h t = g t) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun p : ℝ × M => @TotalSpace.mk' M
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
          (E →L[ℝ] E →L[ℝ] ℝ) p.2 ((h p.1).inner p.2)) (Icc 0 T ×ˢ univ) ∧
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x ((h T).inner x)) := by
  classical
  have hhalf : T / 2 < T := by linarith
  have hlim : ∀ x : M, ∃ L : E →L[ℝ] E →L[ℝ] ℝ,
      Tendsto (fun t => asBilin ((g t).inner x)) (𝓝[<] T) (𝓝 L) := by
    intro x
    obtain ⟨r, hr, F, hsub, hF, heq⟩ := hext x
    refine ⟨F (T, extChartAt I x x), ?_⟩
    apply (tendsto_top_face hhalf (Metric.mem_ball_self hr) hF.continuousOn).congr'
    filter_upwards [Ioo_mem_nhdsLT hhalf] with t ht
    rw [heq ⟨ht, Metric.mem_ball_self hr⟩, coordFun_center]
  let gT := limitMetric g T A hT hA hlow hlim
  have hgT : ∀ x : M, Tendsto (fun t => asBilin ((g t).inner x)) (𝓝[<] T)
      (𝓝 (asBilin (gT.inner x))) := tendsto_limitMetric g T A hT hA hlow hlim
  let h : ℝ → RiemannianMetric (TangentSpace I : M → Type _) :=
    fun t => if t < T then g t else gT
  have hbelow : ∀ t, t < T → h t = g t := fun t ht => ite_eq_left ht
  have htop : h T = gT := ite_eq_right (lt_irrefl T)
  have hsmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => @TotalSpace.mk' M
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        (E →L[ℝ] E →L[ℝ] ℝ) p.2 ((h p.1).inner p.2)) (Icc 0 T ×ˢ univ) := by
    rintro ⟨t, x⟩ ⟨ht, -⟩
    change 0 ≤ t ∧ t ≤ T at ht
    rcases lt_or_eq_of_le ht.2 with hlt | hteq
    · have hmem : Ico 0 T ×ˢ (univ : Set M) ∈ 𝓝[Icc 0 T ×ˢ univ] (t, x) := by
        have hnear : Iio T ×ˢ (univ : Set M) ∈ 𝓝 (t, x) :=
          prod_mem_nhds (Iio_mem_nhds hlt) univ_mem
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hnear] with p hp hn
        exact ⟨⟨hp.1.1, hn.1⟩, mem_univ _⟩
      have hgAt := (hg (t, x) ⟨⟨ht.1, hlt⟩, mem_univ _⟩).mono_of_mem_nhdsWithin hmem
      apply hgAt.congr_of_eventuallyEq_of_mem _ ⟨ht, mem_univ _⟩
      have hnear : Iio T ×ˢ (univ : Set M) ∈ 𝓝 (t, x) :=
        prod_mem_nhds (Iio_mem_nhds hlt) univ_mem
      filter_upwards [nhdsWithin_le_nhds hnear] with p hp
      rw [hbelow p.1 hp.1]
    · subst t
      obtain ⟨r, hr, F, hsub, hF, heq⟩ := hext x
      apply contMDiffWithinAt_of_coordFun (b := fun t => (h t).inner) (x₀ := x)
      have hnear : Ioi (T / 2) ×ˢ Metric.ball (extChartAt I x x) r ∈
          𝓝 (T, extChartAt I x x) :=
        prod_mem_nhds (Ioi_mem_nhds hhalf) (Metric.ball_mem_nhds _ hr)
      have hmem : closure (Ioo (T / 2) T ×ˢ Metric.ball (extChartAt I x x) r) ∈
          𝓝[Icc 0 T ×ˢ univ] (T, extChartAt I x x) := by
        rw [closure_prod_eq, closure_Ioo hhalf.ne]
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hnear] with p hp hn
        exact ⟨⟨hn.1.le, hp.1.2⟩, subset_closure hn.2⟩
      have hFtop := hF _ (mem_closure_top_face hhalf (Metric.mem_ball_self hr))
      apply (hFtop.mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq_of_mem _
        ⟨⟨hT.le, le_rfl⟩, mem_univ _⟩
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hnear] with p hp hn
      rcases lt_or_eq_of_le hp.1.2 with hlt | hteq
      · rw [heq ⟨⟨hn.1, hlt⟩, hn.2⟩]
        exact coordFun_congr (by rw [hbelow p.1 hlt]) p.2
      · have hpT : p = (T, p.2) := Prod.ext hteq rfl
        rw [hpT, local_extension_top_eq hT hgT hsub hF.continuousOn heq hn.2]
        exact coordFun_congr (by rw [htop]) p.2
  refine ⟨h, fun t ht => hbelow t ht.2, hsmooth, ?_⟩
  exact hsmooth.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
    (fun x => ⟨⟨hT.le, le_rfl⟩, mem_univ x⟩)

end Endpoint

end Submission.Obl.SphereFlow__Ricci__metric_endpoint_of_jet_bounds
