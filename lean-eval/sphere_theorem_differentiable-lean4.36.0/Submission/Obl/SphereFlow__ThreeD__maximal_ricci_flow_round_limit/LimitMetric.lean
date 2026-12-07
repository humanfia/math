import Submission.Obl.SphereFlow__ThreeD__maximal_ricci_flow_round_limit.Convergence

/-!
# Constructing a metric from positive limits of diagonal pairings

This finite-dimensional step is independent of smoothness and curvature. In
particular, it does not assert that pointwise convergence preserves smoothness.
-/

open Set Filter Bornology
open scoped Topology

namespace Submission.Obl.SphereFlow__ThreeD__maximal_ricci_flow_round_limit

section Bilinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A positive definite continuous bilinear form controls the original norm in
finite dimension. Symmetry is not needed for this assertion. -/
theorem exists_pos_bilinear_lower_bound
    (b : E →L[ℝ] E →L[ℝ] ℝ) (hpos : ∀ v : E, v ≠ 0 → 0 < b v v) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v : E, ε * ‖v‖ ^ 2 ≤ b v v := by
  classical
  by_cases hs : Subsingleton E
  · let := hs
    refine ⟨1, by norm_num, ?_⟩
    intro v
    have hv : v = 0 := Subsingleton.elim _ _
    simp [hv]
  · let : Nontrivial E := not_subsingleton_iff_nontrivial.mp hs
    have hcont : Continuous (fun v => b v v) := b.continuous.clm_apply continuous_id
    obtain ⟨w, hw, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.mpr (by norm_num : (0 : ℝ) ≤ 1)) hcont.continuousOn
    have hwNorm : ‖w‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hw
    have hw0 : w ≠ 0 := by intro h; simp [h] at hwNorm
    refine ⟨b w w, hpos w hw0, ?_⟩
    intro v
    by_cases hv : v = 0
    · simp [hv]
    have hvNorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have hvSphere : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E) 1 := by
      simp [norm_smul, hvNorm]
    have hle := mul_le_mul_of_nonneg_right (hmin hvSphere) (sq_nonneg ‖v‖)
    calc
      b w w * ‖v‖ ^ 2 ≤ b (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) * ‖v‖ ^ 2 := hle
      _ = b v v := by
        simp only [map_smul, smul_apply, smul_eq_mul]
        field_simp

/-- The unit sublevel set of a positive definite bilinear form is bounded. -/
theorem isVonNBounded_bilinear_unitSublevel
    (b : E →L[ℝ] E →L[ℝ] ℝ) (hpos : ∀ v : E, v ≠ 0 → 0 < b v v) :
    IsVonNBounded ℝ {v : E | b v v < 1} := by
  obtain ⟨ε, hε, hbound⟩ := exists_pos_bilinear_lower_bound b hpos
  apply (NormedSpace.isVonNBounded_iff ℝ).mpr
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨ε⁻¹ + 1, ?_⟩
  intro v hv
  have hsq : ‖v‖ ^ 2 < ε⁻¹ := by
    rw [← one_div, lt_div_iff₀ hε]
    exact (by simpa [mul_comm] using (hbound v).trans_lt (show b v v < 1 from hv))
  nlinarith [sq_nonneg (‖v‖ - 1 / 2)]

/-- Pointwise limits of finite-dimensional bilinear forms are continuous
bilinear forms. -/
theorem exists_bilinear_limit
    {α : Type*} {l : Filter α} [NeBot l]
    (b : α → E →L[ℝ] E →L[ℝ] ℝ)
    (h : ∀ u v, ∃ L : ℝ, Tendsto (fun a => b a u v) l (𝓝 L)) :
    ∃ B : E →L[ℝ] E →L[ℝ] ℝ,
      ∀ u v, Tendsto (fun a => b a u v) l (𝓝 (B u v)) := by
  classical
  choose L hL using h
  have hadd₁ : ∀ u v w, L (u + v) w = L u w + L v w := by
    intro u v w
    apply tendsto_nhds_unique (hL (u + v) w)
    simpa using (hL u w).add (hL v w)
  have hsmul₁ : ∀ (r : ℝ) u v, L (r • u) v = r • L u v := by
    intro r u v
    apply tendsto_nhds_unique (hL (r • u) v)
    simpa using (hL u v).const_smul r
  have hadd₂ : ∀ u v w, L u (v + w) = L u v + L u w := by
    intro u v w
    apply tendsto_nhds_unique (hL u (v + w))
    simpa using (hL u v).add (hL u w)
  have hsmul₂ : ∀ (r : ℝ) u v, L u (r • v) = r • L u v := by
    intro r u v
    apply tendsto_nhds_unique (hL u (r • v))
    simpa using (hL u v).const_smul r
  let B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ L hadd₁ hsmul₁ hadd₂ hsmul₂
  let Bc : E →L[ℝ] E →L[ℝ] ℝ :=
    (((LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ)).toLinearMap).comp
      B).toContinuousLinearMap
  exact ⟨Bc, hL⟩

/-- Positive limits of diagonal pairings determine a positive definite,
symmetric limiting bilinear form. -/
theorem exists_pos_bilinear_limit_of_diagonal
    {α : Type*} {l : Filter α} [NeBot l]
    (b : α → E →L[ℝ] E →L[ℝ] ℝ)
    (hsymm : ∀ a u v, b a u v = b a v u)
    (hdiag : ∀ u : E, u ≠ 0 →
      ∃ L : ℝ, 0 < L ∧ Tendsto (fun a => b a u u) l (𝓝 L)) :
    ∃ B : E →L[ℝ] E →L[ℝ] ℝ,
      (∀ u v, B u v = B v u) ∧ (∀ u, u ≠ 0 → 0 < B u u) ∧
      ∀ u v, Tendsto (fun a => b a u v) l (𝓝 (B u v)) := by
  have hdiag' : ∀ u : E, ∃ L : ℝ, Tendsto (fun a => b a u u) l (𝓝 L) := by
    intro u
    by_cases hu : u = 0
    · subst u
      exact ⟨0, by simp⟩
    · obtain ⟨L, _, hL⟩ := hdiag u hu
      exact ⟨L, hL⟩
  have hpair : ∀ u v : E, ∃ L : ℝ, Tendsto (fun a => b a u v) l (𝓝 L) := by
    intro u v
    obtain ⟨Luv, huv⟩ := hdiag' (u + v)
    obtain ⟨Lu, hu⟩ := hdiag' u
    obtain ⟨Lv, hv⟩ := hdiag' v
    refine ⟨(Luv - Lu - Lv) / 2, ?_⟩
    have h := ((huv.sub hu).sub hv).div_const 2
    simpa only [← pairing_polarization _ (hsymm _)] using h
  obtain ⟨B, hB⟩ := exists_bilinear_limit b hpair
  refine ⟨B, ?_, ?_, hB⟩
  · intro u v
    apply tendsto_nhds_unique (hB u v)
    simpa only [hsymm] using hB v u
  · intro u hu
    obtain ⟨L, hLpos, hL⟩ := hdiag u hu
    rwa [tendsto_nhds_unique (hB u u) hL]

end Bilinear

/-- Assemble a Riemannian metric from positive limits of its diagonal pairings.
Spatial regularity must be established separately. -/
theorem exists_metric_of_pos_diagonal_limits
    {X : Type*} {V : X → Type*}
    [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
    [∀ x, FiniteDimensional ℝ (V x)]
    {α : Type*} {l : Filter α} [NeBot l]
    (b : α → (x : X) → V x →L[ℝ] V x →L[ℝ] ℝ)
    (hsymm : ∀ a x u v, b a x u v = b a x v u)
    (hdiag : ∀ x (u : V x), u ≠ 0 →
      ∃ L : ℝ, 0 < L ∧ Tendsto (fun a => b a x u u) l (𝓝 L)) :
    ∃ g : Bundle.RiemannianMetric V,
      ∀ x (u v : V x), Tendsto (fun a => b a x u v) l (𝓝 (g.inner x u v)) := by
  classical
  choose B hsym hpos hlim using
    fun x => exists_pos_bilinear_limit_of_diagonal (fun a => b a x)
      (fun a => hsymm a x) (hdiag x)
  refine ⟨{
    inner := B
    symm := hsym
    pos := hpos
    continuousAt := fun x => ((B x).continuous.clm_apply continuous_id).continuousAt
    isVonNBounded := fun x => isVonNBounded_bilinear_unitSublevel (B x) (hpos x)
  }, hlim⟩

/-- An integrable relative Ricci defect for every nonzero tangent vector gives
a pointwise limit metric for the normalized flow. This does not yet establish
smoothness or the curvature of the limit. -/
theorem exists_normalized_metric_limit_of_integrable_relative_ricci
    {X : Type*} {V : X → Type*}
    [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
    [∀ x, FiniteDimensional ℝ (V x)]
    (T : ℝ) (g : ℝ → Bundle.RiemannianMetric V)
    (r : ℝ → (x : X) → V x → ℝ) (hT : 0 < T)
    (hevol : ∀ t ∈ Ico 0 T, ∀ x (v : V x),
      HasDerivWithinAt (fun s => (g s).inner x v v) (-2 * r t x v) (Ico 0 T) t)
    (hint : ∀ x (v : V x), v ≠ 0 →
      MeasureTheory.IntegrableOn
        (fun t => (T - t)⁻¹ - 2 * r t x v / (g t).inner x v v) (Ioo 0 T)) :
    ∃ gLimit : Bundle.RiemannianMetric V, ∀ x (u v : V x),
      Tendsto (fun t => (4 * (T - t))⁻¹ * (g t).inner x u v)
        (nhdsWithin T (Iio T)) (𝓝 (gLimit.inner x u v)) := by
  apply exists_metric_of_pos_diagonal_limits
    (fun t x => (4 * (T - t))⁻¹ • (g t).inner x)
  · intro t x u v
    simp only [smul_apply, smul_eq_mul, (g t).symm x u v]
  · intro x v hv
    exact exists_pos_normalized_pairing_limit hT
      (fun t _ => (g t).pos x v hv) (fun t ht => hevol t ht x v) (hint x v hv)

section TangentBundle

open Bundle
open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The pointwise convergence part of the frozen theorem, conditional on the
integrability estimate that the Hamilton analysis must establish. The time
derivative is exactly the diagonal trace convention in the frozen statement. -/
theorem pointwise_metric_limit_of_relative_ricci_integrable
    (T : ℝ) (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (hT : 0 < T)
    (hevol : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
      HasDerivWithinAt (fun s => (g s).inner x v v)
        (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)) (Ico 0 T) t)
    (hint : ∀ x (v : TangentSpace I x), v ≠ 0 →
      MeasureTheory.IntegrableOn (fun t => (T - t)⁻¹ -
        2 * LinearMap.trace ℝ E (((R t x).flip v).flip v) / (g t).inner x v v)
        (Ioo 0 T)) :
    ∃ gLimit : RiemannianMetric (TangentSpace I : M → Type _),
      ∀ x (u v : TangentSpace I x),
      Tendsto (fun t => (4 * (T - t))⁻¹ * (g t).inner x u v)
        (nhdsWithin T (Iio T)) (𝓝 (gLimit.inner x u v)) := by
  let : (x : M) → NormedAddCommGroup (TangentSpace I x) :=
    fun _ => inferInstanceAs (NormedAddCommGroup E)
  let : (x : M) → NormedSpace ℝ (TangentSpace I x) :=
    fun _ => inferInstanceAs (NormedSpace ℝ E)
  let : (x : M) → FiniteDimensional ℝ (TangentSpace I x) :=
    fun _ => inferInstanceAs (FiniteDimensional ℝ E)
  exact exists_normalized_metric_limit_of_integrable_relative_ricci T g
    (fun t x v => LinearMap.trace ℝ E (((R t x).flip v).flip v)) hT hevol hint

end TangentBundle

end Submission.Obl.SphereFlow__ThreeD__maximal_ricci_flow_round_limit
