import Mathlib

/-!
# Coordinates of a time-dependent family of bilinear forms on the tangent bundle

For a family `b t x` of bilinear forms on the tangent spaces, `coordFun b x₀ (t, z)` is the
bilinear form `b t y` written in the trivialization of the tangent bundle at `x₀`, at the point
`y = (extChartAt I x₀).symm z`. Smoothness of the section `(t, x) ↦ b t x` of the bundle of
bilinear forms is equivalent to smoothness of `coordFun b x₀` near the corresponding points.
-/

open Bundle Set Filter Topology
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__Ricci__metric_endpoint_of_jet_bounds

section Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A bilinear form on a tangent space, seen as a bilinear form on the model space. -/
def asBilin {x : M} (B : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    E →L[ℝ] E →L[ℝ] ℝ := B

theorem asBilin_apply {x : M} (B : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (v w : E) : asBilin B v w = B v w := rfl

/-- The coordinates, in the trivialization at `x₀`, of a family of bilinear forms on the tangent
spaces, as a function of time and of the chart at `x₀`. -/
noncomputable def coordFun
    (b : ℝ → (x : M) → (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))
    (x₀ : M) (q : ℝ × E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x₀
      (TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) ((extChartAt I x₀).symm q.2)
        (b q.1 ((extChartAt I x₀).symm q.2)))).2

/-- The trivialization of the tangent bundle at `x₀` is the identity on the fiber over `x₀`. -/
theorem symm_center (x₀ : M) (v : E) :
    (trivializationAt E (TangentSpace I) x₀).symm x₀ v = v := by
  have := TangentBundle.symmL_trivializationAt_eq_core (I := I) (𝕜 := ℝ) (mem_chart_source H x₀)
  rw [← Trivialization.symmL_apply (R := ℝ) (trivializationAt E (TangentSpace I) x₀)
    (by simp) v, this]
  exact (tangentBundleCore I M).coordChange_self _ _ (mem_achart_source H x₀) v

theorem coord_apply (x₀ y : M) (hy : y ∈ (chartAt H x₀).source)
    (B : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) (v w : E) :
    (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x₀
      (TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) y B)).2 v w =
    B ((trivializationAt E (TangentSpace I) x₀).symm y v)
      ((trivializationAt E (TangentSpace I) x₀).symm y w) := by
  rw [hom_trivializationAt_apply]
  rw [inCoordinates_apply_eq₂ (by simpa using hy) (by simpa using hy) (by simp)]
  simp

theorem coord_center (x₀ : M)
    (B : TangentSpace I x₀ →L[ℝ] TangentSpace I x₀ →L[ℝ] ℝ) :
    (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x₀
      (TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x₀ B)).2 = asBilin B := by
  ext v w
  rw [coord_apply x₀ x₀ (mem_chart_source H x₀), symm_center, symm_center]
  rfl

theorem symm_mem_chart_source {x₀ : M} {z : E} (hz : z ∈ (extChartAt I x₀).target) :
    (extChartAt I x₀).symm z ∈ (chartAt H x₀).source := by
  have := (extChartAt I x₀).map_target hz
  simpa using this

theorem coordFun_apply
    (b : ℝ → (x : M) → (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))
    (x₀ : M) {t : ℝ} {z : E} (hz : z ∈ (extChartAt I x₀).target) (v w : E) :
    coordFun b x₀ (t, z) v w =
      b t ((extChartAt I x₀).symm z)
        ((trivializationAt E (TangentSpace I) x₀).symm ((extChartAt I x₀).symm z) v)
        ((trivializationAt E (TangentSpace I) x₀).symm ((extChartAt I x₀).symm z) w) :=
  coord_apply x₀ _ (symm_mem_chart_source hz) _ v w

theorem coordFun_congr
    {b b' : ℝ → (x : M) → (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)}
    {x₀ : M} {t : ℝ} (h : b t = b' t) (z : E) :
    coordFun b x₀ (t, z) = coordFun b' x₀ (t, z) := by
  unfold coordFun
  simp only
  rw [h]

theorem coordFun_center
    (b : ℝ → (x : M) → (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))
    (x₀ : M) (t : ℝ) :
    coordFun b x₀ (t, extChartAt I x₀ x₀) = asBilin (b t x₀) := by
  have h : (extChartAt I x₀).symm (extChartAt I x₀ x₀) = x₀ := extChartAt_to_inv x₀
  unfold coordFun
  simp only
  rw [h]
  exact coord_center x₀ _

set_option synthInstance.maxHeartbeats 400000 in
/-- Smoothness of a section of the bundle of bilinear forms at a point gives smoothness of its
coordinates in any chart around that point. -/
theorem contDiffAt_coordFun [I.Boundaryless]
    {b : ℝ → (x : M) → (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)}
    {x₀ : M} {t : ℝ} {z : E} (hz : z ∈ (extChartAt I x₀).target)
    (h : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => @TotalSpace.mk' M
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        (E →L[ℝ] E →L[ℝ] ℝ) p.2 (b p.1 p.2)) (t, (extChartAt I x₀).symm z)) :
    ContDiffAt ℝ ∞ (coordFun b x₀) (t, z) := by
  have hy := symm_mem_chart_source hz
  rw [(trivializationAt _ _ x₀).contMDiffAt_iff (by simpa using hy)] at h
  have hψ : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod I) ∞
      (fun q : ℝ × E => (q.1, (extChartAt I x₀).symm q.2)) (t, z) := by
    apply contMDiffAt_fst.prodMk
    exact ((contMDiffOn_extChartAt_symm x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hz)).comp _ contMDiffAt_snd
  have h3 := h.2.comp (t, z) hψ
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h3
  exact h3.contDiffAt

set_option synthInstance.maxHeartbeats 400000 in
/-- Smoothness of the coordinates of a section of the bundle of bilinear forms at the center of
the chart, within a time slab, gives smoothness of the section within that slab. -/
theorem contMDiffWithinAt_of_coordFun [I.Boundaryless]
    {b : ℝ → (x : M) → (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)}
    {x₀ : M} {t₀ : ℝ} {S : Set ℝ}
    (hc : ContDiffWithinAt ℝ ∞ (coordFun b x₀) (S ×ˢ univ) (t₀, extChartAt I x₀ x₀)) :
    ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => @TotalSpace.mk' M
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        (E →L[ℝ] E →L[ℝ] ℝ) p.2 (b p.1 p.2)) (S ×ˢ univ) (t₀, x₀) := by
  rw [(trivializationAt _ _ x₀).contMDiffWithinAt_iff (by simp)]
  refine ⟨contMDiffWithinAt_snd, ?_⟩
  rw [contMDiffWithinAt_iff_source, contMDiffWithinAt_iff_contDiffWithinAt]
  simp only [extChartAt_prod, extChartAt_model_space_eq_id, PartialEquiv.prod_symm,
    PartialEquiv.refl_symm, PartialEquiv.prod_coe, PartialEquiv.refl_coe, id_eq,
    ModelWithCorners.range_prod, ModelWithCorners.Boundaryless.range_eq_univ,
    modelWithCornersSelf_coe, range_id, univ_prod_univ, inter_univ]
  convert hc using 1
  · rfl
  · ext p
    simp

end Coordinates

end Submission.Obl.SphereFlow__Ricci__metric_endpoint_of_jet_bounds
