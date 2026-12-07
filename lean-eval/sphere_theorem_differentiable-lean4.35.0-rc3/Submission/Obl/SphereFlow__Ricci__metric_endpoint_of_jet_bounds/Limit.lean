import Mathlib
import Submission.Obl.SphereFlow__Ricci__metric_endpoint_of_jet_bounds.Coordinates

/-!
# Bilinear forms in a basis, and the limit metric

* `bilin_eq_sum`: a bilinear form on a finite dimensional space is the sum of its matrix
  entries times elementary bilinear forms.
* `limitMetric`: the limit from the left at time `T` of a family of Riemannian metrics which
  is bounded below by a multiple of a fixed metric, provided the limits exist.
-/

open Bundle Set Filter Topology
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__Ricci__metric_endpoint_of_jet_bounds

set_option synthInstance.maxHeartbeats 400000

section Basis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι]

/-- The elementary bilinear form `(u, w) ↦ (b.repr u i) * (b.repr w j)` of a basis. -/
noncomputable def elemBilin (b : Module.Basis ι ℝ E) (i j : ι) : E →L[ℝ] E →L[ℝ] ℝ :=
  (LinearMap.toContinuousLinearMap (b.coord i)).smulRight
    (LinearMap.toContinuousLinearMap (b.coord j))

theorem elemBilin_apply (b : Module.Basis ι ℝ E) (i j : ι) (u w : E) :
    elemBilin b i j u w = b.repr u i * b.repr w j := by
  simp [elemBilin]

theorem bilin_eq_sum (b : Module.Basis ι ℝ E) (L : E →L[ℝ] E →L[ℝ] ℝ) :
    L = ∑ i, ∑ j, L (b i) (b j) • elemBilin b i j := by
  ext u w
  have hL : L u w = L (∑ i, b.repr u i • b i) (∑ j, b.repr w j • b j) := by
    rw [b.sum_repr, b.sum_repr]
  rw [hL]
  simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, elemBilin_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

end Basis

theorem continuous_eval₂ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v w : E) :
    Continuous (fun L : E →L[ℝ] E →L[ℝ] ℝ => L v w) :=
  (continuous_id.clm_apply continuous_const).clm_apply continuous_const

section LimitMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The limit, from the left at time `T`, of a family of Riemannian metrics which is bounded
below by a multiple of `g 0` near `T`, provided the limits of the bilinear forms exist. -/
noncomputable def limitMetric (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (T A : ℝ) (hT : 0 < T) (hA : 1 ≤ A)
    (hlow : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M, ∀ v : TangentSpace I x,
      A⁻¹ * (g 0).inner x v v ≤ (g t).inner x v v)
    (hlim : ∀ x : M, ∃ L : E →L[ℝ] E →L[ℝ] ℝ,
      Tendsto (fun t => asBilin ((g t).inner x)) (𝓝[<] T) (𝓝 L)) :
    RiemannianMetric (TangentSpace I : M → Type _) where
  inner x := Classical.choose (hlim x)
  symm x v w := by
    have hL := Classical.choose_spec (hlim x)
    have h1 := ((continuous_eval₂ (E := E) v w).tendsto _).comp hL
    have h2 := ((continuous_eval₂ (E := E) w v).tendsto _).comp hL
    refine tendsto_nhds_unique h1 (h2.congr (fun t => ?_))
    exact (g t).symm x w v
  pos x v hv := by
    have hL := Classical.choose_spec (hlim x)
    have h1 := ((continuous_eval₂ (E := E) v v).tendsto _).comp hL
    have hb : ∀ᶠ t in 𝓝[<] T, A⁻¹ * (g 0).inner x v v ≤
        ((fun L : E →L[ℝ] E →L[ℝ] ℝ => L v v) ∘ fun t => asBilin ((g t).inner x)) t := by
      filter_upwards [Ioo_mem_nhdsLT hT] with t ht
      exact hlow t ⟨ht.1.le, ht.2⟩ x v
    have h3 := ge_of_tendsto h1 hb
    have hA0 : 0 < A := by linarith
    have hpos := (g 0).pos x v hv
    exact lt_of_lt_of_le (mul_pos (inv_pos.mpr hA0) hpos) h3
  continuousAt x := by
    let L : E →L[ℝ] E →L[ℝ] ℝ := Classical.choose (hlim x)
    show ContinuousAt (fun v : E => L v v) 0
    exact (L.continuous.clm_apply continuous_id).continuousAt
  isVonNBounded x := by
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g 0⟩
    have hL := Classical.choose_spec (hlim x)
    apply (NormedSpace.isVonNBounded_iff ℝ).mpr
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨A, fun v hv => ?_⟩
    change Classical.choose (hlim x) v v < 1 at hv
    have h1 := ((continuous_eval₂ (E := E) v v).tendsto _).comp hL
    have hb : ∀ᶠ t in 𝓝[<] T, A⁻¹ * (g 0).inner x v v ≤
        ((fun L : E →L[ℝ] E →L[ℝ] ℝ => L v v) ∘ fun t => asBilin ((g t).inner x)) t := by
      filter_upwards [Ioo_mem_nhdsLT hT] with t ht
      exact hlow t ⟨ht.1.le, ht.2⟩ x v
    have h3 := ge_of_tendsto h1 hb
    have hinner : (g 0).inner x v v = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
    have hA0 : 0 < A := by linarith
    have h4 : A⁻¹ * ‖v‖ ^ 2 < 1 := by
      rw [← hinner]
      exact lt_of_le_of_lt h3 hv
    have h5 : ‖v‖ ^ 2 < A := by
      have := mul_lt_mul_of_pos_left h4 hA0
      rwa [← mul_assoc, mul_inv_cancel₀ hA0.ne', one_mul, mul_one] at this
    nlinarith [norm_nonneg v]

theorem tendsto_limitMetric (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (T A : ℝ) (hT : 0 < T) (hA : 1 ≤ A)
    (hlow : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M, ∀ v : TangentSpace I x,
      A⁻¹ * (g 0).inner x v v ≤ (g t).inner x v v)
    (hlim : ∀ x : M, ∃ L : E →L[ℝ] E →L[ℝ] ℝ,
      Tendsto (fun t => asBilin ((g t).inner x)) (𝓝[<] T) (𝓝 L)) (x : M) :
    Tendsto (fun t => asBilin ((g t).inner x)) (𝓝[<] T)
      (𝓝 (asBilin ((limitMetric g T A hT hA hlow hlim).inner x))) :=
  Classical.choose_spec (hlim x)

end LimitMetric

end Submission.Obl.SphereFlow__Ricci__metric_endpoint_of_jet_bounds
