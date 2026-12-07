import Mathlib

open Filter MeasureTheory MeasureTheory.Measure Set Metric
open scoped Topology NNReal ENNReal

namespace Submission.Obl.br3_affine_subsequence_of_averaged_gradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [IsAddHaarMeasure (volume : Measure E)] [ProperSpace E]

/-- The fundamental theorem of calculus on almost every parallel segment. -/
theorem ae_integral_fderiv_segment {K : ℝ≥0} {u : E → ℝ}
    (hu : LipschitzWith K u) (v : E) :
    ∀ᵐ z : E, (∫ t in (0 : ℝ)..1, fderiv ℝ u (z + t • v) v) =
      u (z + v) - u z := by
  let L : ℝ →ₗ[ℝ] E := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight v
  have hdiff : ∀ᵐ z : E, ∀ᵐ t : ℝ, DifferentiableAt ℝ u (z + t • v) :=
    (ae_ae_add_linearMap_mem_iff L volume volume
      (measurableSet_of_differentiableAt ℝ u)).2 hu.ae_differentiableAt
  filter_upwards [hdiff] with z hz
  let g : ℝ → ℝ := fun t => u (z + t • v)
  let Lc : ℝ →L[ℝ] E := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v
  have hg : LipschitzWith (K * ‖Lc‖₊) g :=
    by simpa [g, Function.comp_def, Lc] using hu.comp ((LipschitzWith.const z).add Lc.lipschitzWith)
  have hac := hg.lipschitzOnWith.absolutelyContinuousOnInterval (a := (0 : ℝ)) (b := 1)
  have heq : (fun t => fderiv ℝ u (z + t • v) v) =ᵐ[volume] deriv g := by
    filter_upwards [hz] with t ht
    simpa [g, Function.comp_def] using ((ht.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).smul_const v |>.const_add z)).deriv).symm
  rw [intervalIntegral.integral_congr_ae (heq.mono fun t ht _ => ht)]
  simpa [g] using hac.integral_deriv_eq_sub

/-- Averaging over a compact set differentiates a Lipschitz function along every
parallel line, despite its exceptional set of ambient differentiability points. -/
theorem hasDerivAt_setIntegral_translate {K : ℝ≥0} {u : E → ℝ}
    (hu : LipschitzWith K u) {B : Set E} (hB : IsCompact B) (v : E) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ z in B, u (z + t • v))
      (∫ z in B, fderiv ℝ u (z + t₀ • v) v) t₀ := by
  haveI : IsFiniteMeasure (volume.restrict B) := ⟨by
    simpa using hB.measure_lt_top⟩
  let L : ℝ →L[ℝ] E := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v
  have hline (z : E) : LipschitzWith (K * ‖L‖₊) (fun t : ℝ => u (z + t • v)) :=
    by simpa [Function.comp_def, L] using hu.comp ((LipschitzWith.const z).add L.lipschitzWith)
  have hdiff : ∀ᵐ z : E, DifferentiableAt ℝ u (z + t₀ • v) :=
    (measurePreserving_add_right volume (t₀ • v)).quasiMeasurePreserving.ae
      hu.ae_differentiableAt
  apply (hasDerivAt_integral_of_dominated_loc_of_lip (s := univ)
    (bound := fun _ : E => ((K * ‖L‖₊ : ℝ≥0) : ℝ)) (by simp)
    (Eventually.of_forall fun t =>
      (hu.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
    ((hu.continuous.comp (continuous_id.add continuous_const)).continuousOn.integrableOn_compact hB)
    (((measurable_fderiv_apply_const ℝ u v).comp
      (measurable_id.add measurable_const)).aestronglyMeasurable)
    (Eventually.of_forall fun z => by simpa using hline z)
    (integrable_const _) ?_).2
  filter_upwards [ae_restrict_of_ae hdiff] with z hz
  simpa [Function.comp_def] using hz.hasFDerivAt.comp_hasDerivAt t₀
    ((hasDerivAt_id t₀).smul_const v |>.const_add z)

/-- Averaging on a ball controls increments by the integral of the ambient
derivative on any compact set containing the resulting tube. -/
theorem increment_le_integral_fderiv {K : ℝ≥0} {u : E → ℝ}
    (hu : LipschitzWith K u) (x y : E) {δ : ℝ} (hδ : 0 < δ)
    {U : Set E} (hU : IsCompact U)
    (htube : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ closedBall y δ,
      z + t • (x - y) ∈ U) :
    ‖u x - u y‖ ≤ 2 * (K : ℝ) * δ +
      (‖x - y‖ / volume.real (closedBall y δ)) * ∫ p in U, ‖fderiv ℝ u p‖ := by
  let B := closedBall y δ
  let M := volume.real B
  let v := x - y
  have hB : IsCompact B := isCompact_closedBall y δ
  haveI : IsFiniteMeasure (volume.restrict B) := ⟨by simpa using hB.measure_lt_top⟩
  haveI : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using hU.measure_lt_top⟩
  have hM : 0 < M := ENNReal.toReal_pos (measure_closedBall_pos volume y hδ).ne'
    hB.measure_lt_top.ne
  have hDint : IntegrableOn (fun p => ‖fderiv ℝ u p‖) U :=
    (integrable_const (K : ℝ)).mono'
      (measurable_fderiv ℝ u).norm.aestronglyMeasurable
      (Eventually.of_forall fun p => by simpa using norm_fderiv_le_of_lipschitz ℝ hu (x₀ := p))
  have hbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖∫ z in B, fderiv ℝ u (z + t • v) v‖ ≤
        ‖v‖ * ∫ p in U, ‖fderiv ℝ u p‖ := by
    let T : Set E := (fun z => z + t • v) '' B
    have hTU : T ⊆ U := by
      rintro _ ⟨z, hz, rfl⟩
      exact htube t ht z hz
    have hT : IsCompact T := hB.image (continuous_id.add continuous_const)
    haveI : IsFiniteMeasure (volume.restrict T) := ⟨by simpa using hT.measure_lt_top⟩
    rw [← (measurePreserving_add_right volume (t • v)).setIntegral_image_emb
      (MeasurableEquiv.addRight (t • v)).measurableEmbedding
      (fun p => fderiv ℝ u p v) B]
    calc
      ‖∫ p in T, fderiv ℝ u p v‖ ≤ ∫ p in T, ‖fderiv ℝ u p v‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ p in T, ‖fderiv ℝ u p‖ * ‖v‖ := by
        apply integral_mono_ae
          ((integrable_const ((K : ℝ) * ‖v‖)).mono'
            (measurable_fderiv_apply_const ℝ u v).norm.aestronglyMeasurable
            (Eventually.of_forall fun p => by
              simpa using (ContinuousLinearMap.le_opNorm (fderiv ℝ u p) v).trans
                (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hu) (norm_nonneg v))))
          ((hDint.mono_set hTU).mul_const _) (Eventually.of_forall fun p =>
            ContinuousLinearMap.le_opNorm (fderiv ℝ u p) v)
      _ ≤ ∫ p in U, ‖fderiv ℝ u p‖ * ‖v‖ :=
        setIntegral_mono_set (hDint.mul_const _) (Eventually.of_forall fun p => by positivity)
          (Eventually.of_forall hTU)
      _ = ‖v‖ * ∫ p in U, ‖fderiv ℝ u p‖ := by rw [integral_mul_const, mul_comm]
  have hinc : ‖(∫ z in B, u (z + v)) - ∫ z in B, u z‖ ≤
      ‖v‖ * ∫ p in U, ‖fderiv ℝ u p‖ := by
    simpa only [one_smul, zero_smul, add_zero] using
      norm_image_sub_le_of_norm_deriv_le_segment_01'
        (fun t ht => (hasDerivAt_setIntegral_translate hu hB v t).hasDerivWithinAt)
        (fun t ht => hbound t (Ico_subset_Icc_self ht))
  have happ (a : E) : ‖(∫ z in B, u (z + a)) - M * u (y + a)‖ ≤ (K : ℝ) * δ * M := by
    have hint : IntegrableOn (fun z => u (z + a)) B :=
      (hu.continuous.comp (continuous_id.add continuous_const)).continuousOn.integrableOn_compact hB
    have heq : (∫ _z in B, u (y + a)) = M * u (y + a) := by
      simp [M, smul_eq_mul]
    rw [← heq, ← integral_sub hint (integrable_const _)]
    apply norm_setIntegral_le_of_norm_le_const_ae hB.measure_lt_top
    filter_upwards [ae_restrict_mem hB.measurableSet] with z hz
    calc
      ‖u (z + a) - u (y + a)‖ ≤ (K : ℝ) * ‖(z + a) - (y + a)‖ := hu.norm_sub_le _ _
      _ ≤ (K : ℝ) * δ := by
        simp only [add_sub_add_right_eq_sub]
        exact mul_le_mul_of_nonneg_left (by simpa [B, dist_eq_norm] using hz) K.coe_nonneg
  have hraw : ‖M * (u x - u y)‖ ≤ 2 * (K : ℝ) * δ * M +
      ‖v‖ * ∫ p in U, ‖fderiv ℝ u p‖ := by
    have h1 := happ v
    have h0 := happ 0
    have htri := (norm_add_le
      ((M * u (y + v) - ∫ z in B, u (z + v)) +
        ((∫ z in B, u (z + v)) - ∫ z in B, u z))
      ((∫ z in B, u z) - M * u y)).trans
        (add_le_add (norm_add_le
          (M * u (y + v) - ∫ z in B, u (z + v))
          ((∫ z in B, u (z + v)) - ∫ z in B, u z)) (le_refl _))
    simp only [add_zero] at h0
    rw [norm_sub_rev] at h1
    have heq : (y + v) = x := by dsimp [v]; abel
    rw [heq] at h1 htri
    have halg : M * u x - (∫ z in B, u (z + v)) +
        ((∫ z in B, u (z + v)) - ∫ z in B, u z) +
        ((∫ z in B, u z) - M * u y) = M * (u x - u y) := by ring
    rw [halg] at htri
    linarith
  rw [norm_mul, Real.norm_of_nonneg hM.le] at hraw
  calc
    ‖u x - u y‖ ≤ (2 * (K : ℝ) * δ * M +
        ‖v‖ * ∫ p in U, ‖fderiv ℝ u p‖) / M := (le_div_iff₀ hM).2 (by nlinarith)
    _ = _ := by
      change (2 * (K : ℝ) * δ * M + ‖v‖ * ∫ p in U, ‖fderiv ℝ u p‖) / M =
        2 * (K : ℝ) * δ + (‖v‖ / M) * ∫ p in U, ‖fderiv ℝ u p‖
      field_simp [hM.ne']

/-- Vanishing local gradient integrals identify increments at interior points. -/
theorem increment_tendsto_zero_interior {K : ℝ≥0} {u : ℕ → E → ℝ}
    (hu : ∀ l, LipschitzWith K (u l)) {C : Set E} (hC : IsClosed C)
    (hconv : Convex ℝ C)
    (hlim : ∀ R : ℝ, 0 < R → Tendsto
      (fun l => ∫ p in C ∩ closedBall 0 R, ‖fderiv ℝ (u l) p‖) atTop (𝓝 0))
    {x y : E} (hx : x ∈ interior C) (hy : y ∈ interior C) :
    Tendsto (fun l => u l x - u l y) atTop (𝓝 0) := by
  obtain ⟨rx, hrx, hxb⟩ := nhds_basis_closedBall.mem_iff.1 (mem_interior_iff_mem_nhds.1 hx)
  obtain ⟨ry, hry, hyb⟩ := nhds_basis_closedBall.mem_iff.1 (mem_interior_iff_mem_nhds.1 hy)
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ := min rx (min ry (ε / (4 * ((K : ℝ) + 1))))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδx : δ ≤ rx := min_le_left _ _
  have hδy : δ ≤ ry := (min_le_right _ _).trans (min_le_left _ _)
  have hδε : δ ≤ ε / (4 * ((K : ℝ) + 1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hsmall : 2 * (K : ℝ) * δ < ε / 2 := by
    have := (le_div_iff₀ (by positivity : 0 < 4 * ((K : ℝ) + 1))).1 hδε
    nlinarith [K.coe_nonneg]
  let R := ‖y‖ + δ + ‖x - y‖ + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have htube : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ closedBall y δ,
      z + t • (x - y) ∈ C ∩ closedBall 0 R := by
    intro t ht z hz
    have hzC : z ∈ C := hyb (closedBall_subset_closedBall hδy hz)
    have hz' : z + (x - y) ∈ C := by
      apply hxb
      have heq : z + (x - y) - x = z - y := by abel
      simpa only [mem_closedBall, dist_eq_norm, heq] using
        (closedBall_subset_closedBall hδx hz)
    constructor
    · have hc := hconv hzC hz' (sub_nonneg.2 ht.2) ht.1 (by ring : (1 - t) + t = 1)
      convert hc using 1 <;> module
    · rw [mem_closedBall, dist_zero_right]
      have hzdist : ‖z - y‖ ≤ δ := by simpa [dist_eq_norm] using hz
      have hznorm : ‖z‖ ≤ ‖y‖ + δ := by
        have := norm_add_le (z - y) y
        rw [sub_add_cancel] at this
        linarith
      have htnorm : ‖t • (x - y)‖ ≤ ‖x - y‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact mul_le_of_le_one_left (norm_nonneg _) ht.2
      have := norm_add_le z (t • (x - y))
      dsimp [R]
      linarith
  have hterm := (hlim R hR).const_mul (‖x - y‖ / volume.real (closedBall y δ))
  simp only [mul_zero] at hterm
  filter_upwards [hterm.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2))] with l hl
  have hb := increment_le_integral_fderiv (hu l) x y hδ
    ((isCompact_closedBall (0 : E) R).inter_left hC) htube
  simpa only [dist_zero_right, Real.norm_eq_abs] using (hb.trans_lt (by linarith))

/-- Uniform Lipschitz control upgrades vanishing local gradient integrals to
uniform convergence on bounded pieces of a closed convex set. -/
theorem uniform_zero_of_gradient_integrals {K : ℝ≥0} {u : ℕ → E → ℝ}
    (hu : ∀ l, LipschitzWith K (u l)) (hz : ∀ l, u l 0 = 0)
    {C : Set E} (hC : IsClosed C) (hconv : Convex ℝ C) (h0 : (0 : E) ∈ C)
    (hinterior : (interior C).Nonempty)
    (hlim : ∀ R : ℝ, 0 < R → Tendsto
      (fun l => ∫ p in C ∩ closedBall 0 R, ‖fderiv ℝ (u l) p‖) atTop (𝓝 0)) :
    ∀ R ε : ℝ, 0 < R → 0 < ε → ∀ᶠ l in atTop,
      ∀ x ∈ C, ‖x‖ ≤ R → |u l x| ≤ ε := by
  obtain ⟨a, ha⟩ := hinterior
  let v : ℕ → E → ℝ := fun l x => u l x - u l a
  have hvLip : ∀ l, LipschitzWith K (v l) := by
    intro l
    simpa [v] using (hu l).sub (LipschitzWith.const (u l a))
  have hEq := (LipschitzWith.uniformEquicontinuous v K hvLip).equicontinuous
  have hv (x : E) (hx : x ∈ C) : Tendsto (fun l => v l x) atTop (𝓝 0) := by
    apply (hEq x).tendsto_of_mem_closure (f := fun _ => (0 : ℝ)) tendsto_const_nhds
      (fun y hy => increment_tendsto_zero_interior hu hC hconv hlim hy ha)
    rwa [hconv.closure_interior_eq_closure_of_nonempty_interior ⟨a, ha⟩, hC.closure_eq]
  have hp (x : E) (hx : x ∈ C) : Tendsto (fun l => u l x) atTop (𝓝 0) := by
    have ht := (hv x hx).sub (hv 0 h0)
    simpa [v, hz] using ht
  intro R ε hR hε
  let S := C ∩ closedBall (0 : E) R
  have hS : IsCompact S := (isCompact_closedBall (0 : E) R).inter_left hC
  haveI : CompactSpace S := isCompact_iff_compactSpace.1 hS
  let w : ℕ → S → ℝ := fun l x => u l x
  have hwLip : ∀ l, LipschitzWith K (w l) := by
    intro l
    simpa [w, Function.comp_def] using (hu l).comp (isometry_subtype_coe.lipschitzWith)
  have hwEq := (LipschitzWith.uniformEquicontinuous w K hwLip).equicontinuous
  have ht : Tendsto w atTop (𝓝 (fun _ => (0 : ℝ))) :=
    tendsto_pi_nhds.2 (fun x => hp x x.property.1)
  have huni : TendstoUniformly w (fun _ => (0 : ℝ)) atTop :=
    UniformFun.tendsto_iff_tendstoUniformly.1
      ((hwEq.tendsto_uniformFun_iff_pi atTop (fun _ => (0 : ℝ))).2 ht)
  filter_upwards [(Metric.tendstoUniformly_iff.1 huni) ε hε] with l hl
  intro x hx hxR
  have he : |u l x| < ε := by
    simpa [w, dist_zero_right, Real.norm_eq_abs] using hl (⟨x, hx, by simpa using hxR⟩ : S)
  exact he.le

end Submission.Obl.br3_affine_subsequence_of_averaged_gradient
