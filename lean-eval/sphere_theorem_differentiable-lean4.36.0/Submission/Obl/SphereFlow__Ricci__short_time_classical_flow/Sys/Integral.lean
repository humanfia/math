import Mathlib
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.Basic

/-!
# The reference integral (§1), in dimension `d`

`d`-dimensional version of o071's `An/Integral.lean` (same names, same statements):

* `dens_smooth`, `dens_pos`: the density of the reference measure in a chart is smooth and
  positive on the chart target. Each summand of `dens i` is either identically zero near a point
  (as `tsupport (σ l) ⊆ (ch l).source`) or a smooth function there; the Jacobian determinant of a
  transition map does not vanish, since the transition in the other direction is a smooth inverse.
  The determinant is smooth on `Rn d →L[ℝ] Rn d` by the Leibniz formula (`det_Rn`).
* `integral_eq_chart` (KEY lemma): for a continuous `f` supported in the source of chart `j`,
  the reference integral is computed in chart `j` against the density. Proof: split the density
  into its summands, and change variables `w = tr j l z` in the `l`-th summand, using Mathlib's
  `integral_target_eq_integral_abs_det_fderiv_smul` for the open partial homeomorphism
  `(ch j).symm.trans (ch l)`.
* the elementary properties of `Atlas.integral`: additivity, homogeneity, monotonicity,
  positivity, the sup-norm bound and definiteness on continuous functions.

For a continuous `f`, every chart integrand `ext0 i (σ_i² f ∘ (ch i).symm)` is continuous with
compact support (inside `ch i '' tsupport (σ i)`), hence integrable.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys

variable {d : ℕ}

/-! ### Helpers on `Rn d` -/

section IntegralHelpersRn

/-- The determinant of an endomorphism of `Rn d`, in coordinates (Leibniz formula). -/
private lemma det_Rn (L : Rn d →L[ℝ] (Rn d)) :
    L.det = ∑ s : Equiv.Perm (Fin d), ((Equiv.Perm.sign s : ℤ) : ℝ) * ∏ k, L (eb k) (s k) := by
  rw [ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis, Matrix.det_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  congr 1

/-- The determinant is a smooth function on the endomorphisms of `Rn d` (a polynomial in the
matrix entries). -/
private lemma contDiff_det_Rn : ContDiff ℝ ∞ (fun L : Rn d →L[ℝ] (Rn d) => L.det) := by
  have h : ∀ k m : Fin d, ContDiff ℝ ∞ (fun L : Rn d →L[ℝ] (Rn d) => L (eb k) m) := fun k m =>
    ((EuclideanSpace.proj m).comp (ContinuousLinearMap.apply ℝ (Rn d) (eb k))).contDiff
  simp_rw [det_Rn]
  exact ContDiff.sum fun s _ => contDiff_const.mul (contDiff_prod fun k _ => h k (s k))

/-- A function continuous on an open set `U` and vanishing outside a compact set `K ⊆ U` is
continuous and integrable. -/
private lemma continuous_integrable_of_vanish {g : Rn d → ℝ} {U K : Set (Rn d)} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hg : ContinuousOn g U) (hz : ∀ z ∉ K, g z = 0) :
    Continuous g ∧ Integrable g := by
  have hts : tsupport g ⊆ K :=
    closure_minimal (fun z hz' => by_contra fun h => hz' (hz z h)) hK.isClosed
  have hc : Continuous g := hg.continuous_of_tsupport_subset hU (hts.trans hKU)
  exact ⟨hc, hc.integrable_of_hasCompactSupport (hK.of_isClosed_subset (isClosed_tsupport g) hts)⟩

end IntegralHelpersRn

/-! ### Transition maps -/

section IntegralHelpersAtlas

variable {M : Type*} [TopologicalSpace M] (A : Atlas d M)

/-- The transition map `tr i l` as an open partial homeomorphism of `Rn d`. -/
private noncomputable def trP (i l : A.ι) : OpenPartialHomeomorph (Rn d) (Rn d) :=
  (A.ch i).symm.trans (A.ch l)

private lemma trP_coe (i l : A.ι) : ⇑(trP A i l) = A.tr i l := rfl

private lemma trP_symm_coe (i l : A.ι) : ⇑(trP A i l).symm = A.tr l i := rfl

private lemma trP_source (i l : A.ι) :
    (trP A i l).source = (A.ch i).target ∩ (A.ch i).symm ⁻¹' (A.ch l).source := by
  simp [trP]

private lemma trP_target (i l : A.ι) :
    (trP A i l).target = (trP A l i).source := by
  simp [trP]

private lemma symm_tr (i l : A.ι) {z : Rn d} (hz : z ∈ (trP A i l).source) :
    (A.ch l).symm (A.tr i l z) = (A.ch i).symm z := by
  rw [trP_source] at hz
  exact (A.ch l).left_inv hz.2

private lemma tr_contDiffOn (i l : A.ι) : ContDiffOn ℝ ∞ (A.tr i l) (trP A i l).source := by
  rw [trP_source]; exact A.trans_smooth i l

private lemma tr_hasFDerivAt (i l : A.ι) {z : Rn d} (hz : z ∈ (trP A i l).source) :
    HasFDerivAt (A.tr i l) (fderiv ℝ (A.tr i l) z) z :=
  (((tr_contDiffOn A i l).differentiableOn (by simp)).differentiableAt
    ((trP A i l).open_source.mem_nhds hz)).hasFDerivAt

/-- The Jacobian determinant of a transition map does not vanish: the transition in the other
direction is a differentiable inverse. -/
private lemma tr_det_ne_zero (i l : A.ι) {z : Rn d} (hz : z ∈ (trP A i l).source) :
    (fderiv ℝ (A.tr i l) z).det ≠ 0 := by
  have hw : A.tr i l z ∈ (trP A l i).source := by
    rw [← trP_target, ← trP_coe]; exact (trP A i l).map_source hz
  have h3 := (tr_hasFDerivAt A l i hw).comp z (tr_hasFDerivAt A i l hz)
  have h4 : (A.tr l i ∘ A.tr i l) =ᶠ[𝓝 z] id := by
    filter_upwards [(trP A i l).open_source.mem_nhds hz] with y hy
    rw [← trP_coe, ← trP_symm_coe]
    exact (trP A i l).left_inv hy
  have h5 : HasFDerivAt (A.tr l i ∘ A.tr i l) (ContinuousLinearMap.id ℝ (Rn d)) z :=
    (hasFDerivAt_id z).congr_of_eventuallyEq h4
  have h7 := congrArg ContinuousLinearMap.det (h3.unique h5)
  rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp, ContinuousLinearMap.coe_id, LinearMap.det_id] at h7
  intro h
  have h' : LinearMap.det (fderiv ℝ (A.tr i l) z : Rn d →ₗ[ℝ] (Rn d)) = 0 := h
  rw [h', mul_zero] at h7
  exact zero_ne_one h7

/-- The Jacobian determinant of a transition map is continuous on its domain. -/
private lemma continuousOn_tr_det (i l : A.ι) :
    ContinuousOn (fun z => (fderiv ℝ (A.tr i l) z).det) (trP A i l).source :=
  contDiff_det_Rn.continuous.comp_continuousOn
    ((tr_contDiffOn A i l).continuousOn_fderiv_of_isOpen (trP A i l).open_source (by simp))

/-! ### Elementary properties of the reference integral -/

private lemma int_smul (c : ℝ) (f : M → ℝ) : A.integral (c • f) = c * A.integral f := by
  unfold Atlas.integral
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← MeasureTheory.integral_const_mul]
  congr 1
  funext z
  simp only [Atlas.ext0, Pi.smul_apply, smul_eq_mul]
  by_cases hz : z ∈ (A.ch i).target
  · simp only [indicator_of_mem hz]; ring
  · simp only [indicator_of_notMem hz]; ring

/-- The chart integrands of the reference integral of a nonnegative function are nonnegative. -/
private lemma ext0_nonneg (f : M → ℝ) (hf : ∀ x, 0 ≤ f x) (i : A.ι) :
    0 ≤ A.ext0 i (fun z => A.σ i ((A.ch i).symm z) ^ 2 * f ((A.ch i).symm z)) := by
  intro z
  simp only [Atlas.ext0, Pi.zero_apply]
  by_cases hz : z ∈ (A.ch i).target
  · simp only [indicator_of_mem hz]; exact mul_nonneg (sq_nonneg _) (hf _)
  · simp only [indicator_of_notMem hz]; exact le_rfl

private lemma int_nonneg (f : M → ℝ) (hf : ∀ x, 0 ≤ f x) : 0 ≤ A.integral f :=
  Finset.sum_nonneg fun i _ => MeasureTheory.integral_nonneg (ext0_nonneg A f hf i)

end IntegralHelpersAtlas

section IntegralHelpersCompact

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] (A : Atlas d M)

set_option maxHeartbeats 20000000 in
/-- The chart integrands of the reference integral of a continuous function are continuous and
integrable. -/
private lemma continuous_integrable_chart (i : A.ι) (f : M → ℝ) (hf : Continuous f) :
    Continuous (A.ext0 i (fun z => A.σ i ((A.ch i).symm z) ^ 2 * f ((A.ch i).symm z))) ∧
    Integrable (A.ext0 i (fun z => A.σ i ((A.ch i).symm z) ^ 2 * f ((A.ch i).symm z))) := by
  have hK : IsCompact ((A.ch i) '' tsupport (A.σ i)) :=
    (isClosed_tsupport _).isCompact.image_of_continuousOn
      ((A.ch i).continuousOn.mono (A.σ_supp i))
  refine continuous_integrable_of_vanish (A.ch i).open_target hK
    (fun z ⟨x, hx, hxz⟩ => hxz ▸ (A.ch i).map_source (A.σ_supp i hx)) ?_ ?_
  · refine ContinuousOn.congr (f := fun z => A.σ i ((A.ch i).symm z) ^ 2 * f ((A.ch i).symm z))
      (((A.σ_smooth i i).continuousOn.pow 2).mul
        (hf.comp_continuousOn (A.ch i).continuousOn_symm)) ?_
    intro z hz
    simp only [Atlas.ext0, indicator_of_mem hz]
  · intro z hz
    simp only [Atlas.ext0]
    by_cases hzt : z ∈ (A.ch i).target
    · rw [indicator_of_mem hzt]
      have : A.σ i ((A.ch i).symm z) = 0 := by
        by_contra hne
        exact hz ⟨(A.ch i).symm z, subset_tsupport _ hne, (A.ch i).right_inv hzt⟩
      simp [this]
    · exact indicator_of_notMem hzt _

private lemma int_mono (f g : M → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ x, f x ≤ g x) : A.integral f ≤ A.integral g := by
  unfold Atlas.integral
  refine Finset.sum_le_sum fun i _ => ?_
  refine MeasureTheory.integral_mono (continuous_integrable_chart A i f hf).2
    (continuous_integrable_chart A i g hg).2 fun z => ?_
  simp only [Atlas.ext0]
  by_cases hz : z ∈ (A.ch i).target
  · simp only [indicator_of_mem hz]; exact mul_le_mul_of_nonneg_left (hfg _) (sq_nonneg _)
  · simp only [indicator_of_notMem hz]; exact le_rfl

end IntegralHelpersCompact

/-! ## §1 The reference integral -/

section Integral

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] (A : Atlas d M)

-- The section variables `[CompactSpace M] [T2Space M]` are those of the original statements;
-- some of the proofs do not need them.
set_option linter.unusedSectionVars false

theorem dens_smooth (i : A.ι) : ContDiffOn ℝ ∞ (A.dens i) (A.ch i).target := by
  intro z₀ hz₀
  refine ContDiffAt.contDiffWithinAt ?_
  unfold Atlas.dens
  refine ContDiffAt.sum fun l _ => ?_
  by_cases hx : (A.ch i).symm z₀ ∈ tsupport (A.σ l)
  · -- near `z₀`, the summand is `σ_l² |det D(tr i l)|`, a smooth function
    have hsrc : z₀ ∈ (trP A i l).source := by
      rw [trP_source]; exact ⟨hz₀, A.σ_supp l hx⟩
    have hσ : ContDiffAt ℝ ∞ (fun z => A.σ l ((A.ch i).symm z)) z₀ :=
      (A.σ_smooth i l).contDiffAt ((A.ch i).open_target.mem_nhds hz₀)
    have hD : ContDiffAt ℝ ∞ (fun z => (fderiv ℝ (A.tr i l) z).det) z₀ :=
      contDiff_det_Rn.contDiffAt.comp z₀
        (((tr_contDiffOn A i l).fderiv_of_isOpen (trP A i l).open_source (by simp)).contDiffAt
          ((trP A i l).open_source.mem_nhds hsrc))
    refine ((hσ.pow 2).mul ((contDiffAt_abs (tr_det_ne_zero A i l hsrc)).comp z₀ hD))
      |>.congr_of_eventuallyEq ?_
    filter_upwards [(trP A i l).open_source.mem_nhds hsrc] with z hz
    rw [trP_source] at hz
    have hz2 : (A.ch i).symm z ∈ (A.ch l).source := hz.2
    rw [ite_eq_left hz2]
    rfl
  · -- near `z₀`, the summand vanishes identically
    have h0 : ∀ᶠ z in 𝓝 z₀, A.σ l ((A.ch i).symm z) = 0 :=
      ((A.ch i).continuousAt_symm hz₀).eventually (notMem_tsupport_iff_eventuallyEq.mp hx)
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [h0] with z hz
    simp [hz]

theorem dens_pos (i : A.ι) : ∀ z ∈ (A.ch i).target, 0 < A.dens i z := by
  intro z hz
  obtain ⟨l, hl⟩ : ∃ l, A.σ l ((A.ch i).symm z) ≠ 0 := by
    by_contra h
    push Not at h
    have := A.σ_sum ((A.ch i).symm z)
    simp [h] at this
  have hsrc : z ∈ (trP A i l).source := by
    rw [trP_source]; exact ⟨hz, A.σ_supp l (subset_tsupport _ hl)⟩
  unfold Atlas.dens
  refine Finset.sum_pos' (fun l' _ => ?_) ⟨l, Finset.mem_univ l, ?_⟩
  · split_ifs
    · positivity
    · exact le_rfl
  · have hsrc' := hsrc
    rw [trP_source] at hsrc'
    have hz2 : (A.ch i).symm z ∈ (A.ch l).source := hsrc'.2
    rw [ite_eq_left hz2]
    exact mul_pos (pow_pos (lt_of_le_of_ne (A.σ_nonneg _ _) (Ne.symm hl)) 2)
      (abs_pos.mpr (tr_det_ne_zero A i l hsrc))

/-- KEY lemma: a continuous function supported in the source of chart `j` is integrated in that
chart against the density. -/
theorem integral_eq_chart (j : A.ι) (f : M → ℝ) (hf : Continuous f)
    (hs : tsupport f ⊆ (A.ch j).source) :
    A.integral f = ∫ z, A.ext0 j (fun z => f ((A.ch j).symm z) * A.dens j z) z := by
  -- the integrand of the reference integral in chart `l`
  set G : A.ι → Rn d → ℝ := fun l w => A.σ l ((A.ch l).symm w) ^ 2 * f ((A.ch l).symm w) with hG
  -- the contribution of chart `l` to the right-hand side
  set g : A.ι → Rn d → ℝ := fun l => (trP A j l).source.indicator
    (fun z => |(fderiv ℝ (A.tr j l) z).det| • G l (trP A j l z)) with hg
  -- Step 1: decomposition of the right-hand side
  have hsum : ∀ z, A.ext0 j (fun z => f ((A.ch j).symm z) * A.dens j z) z = ∑ l, g l z := by
    intro z
    simp only [Atlas.ext0, Atlas.dens]
    by_cases hz : z ∈ (A.ch j).target
    · rw [indicator_of_mem hz, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hzl : (A.ch j).symm z ∈ (A.ch l).source
      · have hzs : z ∈ (trP A j l).source := by rw [trP_source]; exact ⟨hz, hzl⟩
        rw [ite_eq_left hzl]
        simp only [hg, hG, indicator_of_mem hzs, smul_eq_mul, trP_coe, symm_tr A j l hzs]
        ring
      · have hzs : z ∉ (trP A j l).source := by rw [trP_source]; exact fun h => hzl h.2
        rw [ite_eq_right hzl, mul_zero]
        simp only [hg, indicator_of_notMem hzs]
    · rw [indicator_of_notMem hz]
      symm
      refine Finset.sum_eq_zero fun l _ => ?_
      have hzs : z ∉ (trP A j l).source := by rw [trP_source]; exact fun h => hz h.1
      simp only [hg, indicator_of_notMem hzs]
  -- Step 2: each contribution is integrable (continuous, supported in a compact subset of the
  -- domain of the transition map)
  have hint : ∀ l, Integrable (g l) := by
    intro l
    have hK : IsCompact ((A.ch j) '' (tsupport f ∩ tsupport (A.σ l))) :=
      ((isClosed_tsupport _).inter (isClosed_tsupport _)).isCompact.image_of_continuousOn
        ((A.ch j).continuousOn.mono (inter_subset_left.trans hs))
    have hKU : (A.ch j) '' (tsupport f ∩ tsupport (A.σ l)) ⊆ (trP A j l).source := by
      rintro z ⟨x, ⟨hxf, hxσ⟩, rfl⟩
      rw [trP_source]
      refine ⟨(A.ch j).map_source (hs hxf), ?_⟩
      rw [mem_preimage, (A.ch j).left_inv (hs hxf)]
      exact A.σ_supp l hxσ
    have hT : (trP A j l).source ⊆ (A.ch j).target := by
      rw [trP_source]; exact inter_subset_left
    refine (continuous_integrable_of_vanish (trP A j l).open_source hK hKU ?_ ?_).2
    · refine ContinuousOn.congr (f := fun z => |(fderiv ℝ (A.tr j l) z).det| *
          (A.σ l ((A.ch j).symm z) ^ 2 * f ((A.ch j).symm z))) ?_ ?_
      · exact (continuous_abs.comp_continuousOn (continuousOn_tr_det A j l)).mul
          ((((A.σ_smooth j l).continuousOn.mono hT).pow 2).mul
            (hf.comp_continuousOn ((A.ch j).continuousOn_symm.mono hT)))
      · intro z hz
        simp only [hg, hG, indicator_of_mem hz, smul_eq_mul, trP_coe, symm_tr A j l hz]
    · intro z hz
      simp only [hg]
      by_cases hzs : z ∈ (trP A j l).source
      · rw [indicator_of_mem hzs]
        simp only [hG, smul_eq_mul, trP_coe, symm_tr A j l hzs]
        have hzt : z ∈ (A.ch j).target := hT hzs
        by_cases h1 : f ((A.ch j).symm z) = 0
        · simp [h1]
        by_cases h2 : A.σ l ((A.ch j).symm z) = 0
        · simp [h2]
        exact absurd ⟨(A.ch j).symm z, ⟨subset_tsupport _ h1, subset_tsupport _ h2⟩,
          (A.ch j).right_inv hzt⟩ hz
      · exact indicator_of_notMem hzs _
  -- Step 3: change of variables `w = tr j l z` in each contribution
  have hpiece : ∀ l, ∫ z, g l z = ∫ w, A.ext0 l (G l) w := by
    intro l
    have hcv := integral_target_eq_integral_abs_det_fderiv_smul volume (f := trP A j l)
      (f' := fun z => fderiv ℝ (A.tr j l) z) (fun z hz => tr_hasFDerivAt A j l hz) (G l)
    calc ∫ z, g l z
        = ∫ z in (trP A j l).source, |(fderiv ℝ (A.tr j l) z).det| • G l (trP A j l z) :=
          integral_indicator (trP A j l).open_source.measurableSet
      _ = ∫ w in (trP A j l).target, G l w := hcv.symm
      _ = ∫ w, (trP A j l).target.indicator (G l) w :=
          (integral_indicator (trP A j l).open_target.measurableSet).symm
      _ = ∫ w, A.ext0 l (G l) w := by
          congr 1
          funext w
          simp only [Atlas.ext0]
          have htl : (trP A j l).target =
              (A.ch l).target ∩ (A.ch l).symm ⁻¹' (A.ch j).source := by
            rw [trP_target, trP_source]
          by_cases hw : w ∈ (trP A j l).target
          · rw [indicator_of_mem hw, indicator_of_mem (by rw [htl] at hw; exact hw.1)]
          · rw [indicator_of_notMem hw]
            by_cases hwt : w ∈ (A.ch l).target
            · rw [indicator_of_mem hwt]
              have hwj : (A.ch l).symm w ∉ (A.ch j).source := fun h =>
                hw (by rw [htl]; exact ⟨hwt, h⟩)
              have hf0 : f ((A.ch l).symm w) = 0 :=
                image_eq_zero_of_notMem_tsupport fun h => hwj (hs h)
              simp [hG, hf0]
            · rw [indicator_of_notMem hwt]
  -- conclusion
  symm
  calc ∫ z, A.ext0 j (fun z => f ((A.ch j).symm z) * A.dens j z) z
      = ∫ z, ∑ l, g l z := by
        congr 1
        funext z
        exact hsum z
    _ = ∑ l, ∫ z, g l z := integral_finsetSum _ fun l _ => hint l
    _ = ∑ l, ∫ w, A.ext0 l (G l) w := Finset.sum_congr rfl fun l _ => hpiece l
    _ = A.integral f := rfl

theorem integral_add (f g : M → ℝ) (hf : Continuous f) (hg : Continuous g) :
    A.integral (f + g) = A.integral f + A.integral g := by
  unfold Atlas.integral
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← MeasureTheory.integral_add (continuous_integrable_chart A i f hf).2
    (continuous_integrable_chart A i g hg).2]
  congr 1
  funext z
  simp only [Atlas.ext0, Pi.add_apply]
  by_cases hz : z ∈ (A.ch i).target
  · simp only [indicator_of_mem hz]; ring
  · simp only [indicator_of_notMem hz]; ring

theorem integral_smul (c : ℝ) (f : M → ℝ) : A.integral (c • f) = c * A.integral f :=
  int_smul A c f

theorem integral_mono (f g : M → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ x, f x ≤ g x) : A.integral f ≤ A.integral g :=
  int_mono A f g hf hg hfg

theorem integral_nonneg (f : M → ℝ) (hf : ∀ x, 0 ≤ f x) : 0 ≤ A.integral f :=
  int_nonneg A f hf

/-- The reference integral is bounded by the sup norm. -/
theorem integral_abs_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : M → ℝ), Continuous f → ∀ B : ℝ,
    (∀ x, |f x| ≤ B) → |A.integral f| ≤ C * B := by
  refine ⟨A.integral (fun _ => 1), int_nonneg A _ (fun _ => zero_le_one), fun f hf B hB => ?_⟩
  have hconst : ∀ c : ℝ, A.integral (fun _ => c) = c * A.integral (fun _ => 1) := by
    intro c
    rw [← int_smul A c (fun _ => 1)]
    congr 1
    funext x
    simp
  have h1 : A.integral f ≤ A.integral (fun _ => B) :=
    int_mono A f _ hf continuous_const fun x => (le_abs_self _).trans (hB x)
  have h2 : A.integral (fun _ => -B) ≤ A.integral f :=
    int_mono A _ f continuous_const hf fun x => by
      have := hB x
      rw [abs_le] at this
      linarith
  rw [hconst] at h1 h2
  rw [abs_le]
  constructor <;> linarith

/-- A nonnegative continuous function with zero integral vanishes. -/
theorem eq_zero_of_integral_eq_zero (f : M → ℝ) (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x)
    (hI : A.integral f = 0) : ∀ x, f x = 0 := by
  intro x
  obtain ⟨i, hi⟩ : ∃ i, A.σ i x ≠ 0 := by
    by_contra h
    push Not at h
    have := A.σ_sum x
    simp [h] at this
  unfold Atlas.integral at hI
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg
    (fun l _ => MeasureTheory.integral_nonneg (ext0_nonneg A f h0 l))).mp hI i (Finset.mem_univ i)
  obtain ⟨hc, hint⟩ := continuous_integrable_chart A i f hf
  have hae := (MeasureTheory.integral_eq_zero_iff_of_nonneg (ext0_nonneg A f h0 i) hint).mp hterm
  have heq := (hc.ae_eq_iff_eq volume continuous_zero).mp hae
  have hxs : x ∈ (A.ch i).source := A.σ_supp i (subset_tsupport _ hi)
  have := congrFun heq ((A.ch i) x)
  simp only [Atlas.ext0, indicator_of_mem ((A.ch i).map_source hxs), (A.ch i).left_inv hxs,
    Pi.zero_apply] at this
  rcases mul_eq_zero.mp this with h | h
  · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h) hi
  · exact h

end Integral

end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys
