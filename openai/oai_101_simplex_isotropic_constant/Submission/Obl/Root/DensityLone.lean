import Submission.Obl.Root.InterpolationEntropy
import Submission.Obl.Entropy__affine_exponential_moments.Affine

open MeasureTheory Filter Set
open scoped Topology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.DensityLone

/-- Nonnegative densities with convergent masses converge in L1 once they converge pointwise a.e. -/
theorem tendsto_integral_abs_sub {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    {l : Filter ι} [l.IsCountablyGenerated] {f : α → ℝ} {g : ι → α → ℝ}
    (hf : Integrable f μ) (hg : ∀ i, Integrable (g i) μ)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ i x, 0 ≤ g i x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i => g i x) l (𝓝 (f x)))
    (hmass : Tendsto (fun i => ∫ x, g i x ∂μ) l (𝓝 (∫ x, f x ∂μ))) :
    Tendsto (fun i => ∫ x, |g i x - f x| ∂μ) l (𝓝 0) := by
  have hmin (i) : Integrable (fun x => min (g i x) (f x)) μ := (hg i).inf hf
  have hminlim : Tendsto (fun i => ∫ x, min (g i x) (f x) ∂μ) l (𝓝 (∫ x, f x ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence f
    · exact Eventually.of_forall fun i => (hmin i).aestronglyMeasurable
    · exact Eventually.of_forall fun i => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hg0 i x) (hf0 x))]
        exact min_le_right _ _
    · exact hf
    · filter_upwards [hlim] with x hx
      simpa only [min_self] using hx.min (tendsto_const_nhds (x := f x))
  have heq (i : ι) : (∫ x, |g i x - f x| ∂μ) =
      (∫ x, g i x ∂μ) + (∫ x, f x ∂μ) - 2 * ∫ x, min (g i x) (f x) ∂μ := by
    have hpoint (x) : |g i x - f x| = g i x + f x - 2 * min (g i x) (f x) := by
      rcases le_total (g i x) (f x) with h | h
      · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
        ring
      · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
        ring
    simp_rw [hpoint]
    have hs := integral_sub ((hg i).add hf) ((hmin i).const_mul 2)
    have ha := integral_add (hg i) hf
    simp only [Pi.add_apply] at hs ha
    rw [hs, ha, integral_const_mul]
  simp_rw [heq]
  have ht := (hmass.add_const (∫ x, f x ∂μ)).sub (hminlim.const_mul 2)
  convert! ht using 1 <;> ring

open Submission.Obl.Entropy__affine_exponential_moments

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

set_option synthInstance.maxHeartbeats 200000 in
theorem tendsto_symm_clm {ι : Type*} {l : Filter ι}
    {Ln : ι → E ≃L[ℝ] E} {L : E ≃L[ℝ] E}
    (hL : Tendsto (fun i => (Ln i : E →L[ℝ] E)) l (𝓝 (L : E →L[ℝ] E))) :
    Tendsto (fun i => ((Ln i).symm : E →L[ℝ] E)) l (𝓝 (L.symm : E →L[ℝ] E)) := by
  have hi := (NormedRing.inverse_continuousAt ((ContinuousLinearEquiv.unitsEquiv ℝ E).symm L)).tendsto
  have h := hi.comp hL
  change Tendsto (fun i => Ring.inverse (Ln i : E →L[ℝ] E)) l
    (𝓝 (Ring.inverse (L : E →L[ℝ] E))) at h
  simpa only [Function.comp_apply, ContinuousLinearMap.ringInverse_equiv,
    ContinuousLinearMap.inverse_equiv] using h

/-- Jointly continuous probability densities remain L1-continuous under varying affine maps. -/
theorem tendsto_affineDensity_l1 {T ι : Type*} [TopologicalSpace T] {l : Filter ι}
    [l.IsCountablyGenerated] {s : Set T} {f : T → E → ℝ} {tn : ι → T} {t : T}
    (hc : ContinuousOn (fun p : T × E => f p.1 p.2) (s ×ˢ univ))
    (hi : ∀ a ∈ s, Integrable (f a) volume) (hp : ∀ a ∈ s, ∀ x, 0 ≤ f a x)
    (hmass : ∀ a ∈ s, ∫ x, f a x = 1)
    (ht : t ∈ s) (htn : ∀ i, tn i ∈ s) (hlim : Tendsto tn l (𝓝 t))
    {Ln : ι → E ≃L[ℝ] E} {L : E ≃L[ℝ] E}
    (hL : Tendsto (fun i => (Ln i : E →L[ℝ] E)) l (𝓝 (L : E →L[ℝ] E)))
    {bn : ι → E} {b : E} (hb : Tendsto bn l (𝓝 b)) :
    Tendsto (fun i => ∫ x, |affineDensity (Ln i) (bn i) (f (tn i)) x -
      affineDensity L b (f t) x|) l (𝓝 0) := by
  apply tendsto_integral_abs_sub (integrable_affineDensity L b (hi t ht))
    (fun i => integrable_affineDensity (Ln i) (bn i) (hi (tn i) (htn i)))
    (affineDensity_nonneg L b (hp t ht))
    (fun i => affineDensity_nonneg (Ln i) (bn i) (hp (tn i) (htn i)))
  · have hdet : Tendsto (fun i => |LinearMap.det (Ln i).toLinearMap|⁻¹) l
        (𝓝 |LinearMap.det L.toLinearMap|⁻¹) :=
      ((ContinuousLinearMap.continuous_det.tendsto (L : E →L[ℝ] E)).comp hL).abs.inv₀
        (abs_ne_zero.mpr L.toLinearEquiv.isUnit_det'.ne_zero)
    filter_upwards [] with x
    have happ : Continuous (fun p : (E →L[ℝ] E) × E => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    have hx : Tendsto (fun i => (Ln i).symm (x - bn i)) l (𝓝 (L.symm (x - b))) :=
      happ.continuousAt.tendsto.comp ((tendsto_symm_clm hL).prodMk_nhds (tendsto_const_nhds.sub hb))
    have harg : Tendsto (fun i => (tn i, (Ln i).symm (x - bn i))) l
        (𝓝[s ×ˢ univ] (t, L.symm (x - b))) :=
      tendsto_nhdsWithin_iff.mpr ⟨hlim.prodMk_nhds hx,
        Eventually.of_forall fun i => ⟨htn i, mem_univ _⟩⟩
    exact hdet.mul (Filter.Tendsto.comp (hc (t, L.symm (x - b)) ⟨ht, mem_univ _⟩) harg)
  · simpa only [integral_affineDensity, hmass t ht, hmass _ (htn _)] using
      (tendsto_const_nhds : Tendsto (fun _ : ι => (1 : ℝ)) l (𝓝 1))

open Submission.Obl.Entropy__smooth_approximation HomotopyPotential InterpolationEntropy

/-- The target densities in the affine-normalization homotopy converge in L1. -/
theorem tendsto_affine_normalizedPotential_l1 {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {V : E → ℝ} (hV : Regular V) {θn : ι → ℝ} {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hθn : ∀ i, θn i ∈ Icc (0 : ℝ) 1)
    (hlim : Tendsto θn l (𝓝 θ)) {Ln : ι → E ≃L[ℝ] E} {L : E ≃L[ℝ] E}
    (hL : Tendsto (fun i => (Ln i : E →L[ℝ] E)) l (𝓝 (L : E →L[ℝ] E)))
    {bn : ι → E} {b : E} (hb : Tendsto bn l (𝓝 b)) :
    Tendsto (fun i => ∫ x,
      |affineDensity (Ln i) (bn i) (density (normalizedPotential V (θn i))) x -
        affineDensity L b (density (normalizedPotential V θ)) x|) l (𝓝 0) := by
  have hr (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := regular_normalizedPotential hV ht
  exact tendsto_affineDensity_l1
    (Real.continuous_exp.comp_continuousOn
      (continuousOn_normalizedPotential hV.1.1.continuous hV.2.1).neg)
    (fun t ht => (hr t ht).2.1) (fun _ _ x => (Real.exp_pos _).le)
    (fun t ht => (hr t ht).2.2.1) hθ hθn hlim hL hb

theorem affineDensity_eq_exp_potential (W : E → ℝ) (L : E ≃L[ℝ] E) (b x : E) :
    affineDensity L b (density W) x =
      Real.exp (-(W (L.symm (x - b)) + Real.log |LinearMap.det L.toLinearMap|)) := by
  have hd : 0 < |LinearMap.det L.toLinearMap| :=
    abs_pos.mpr L.toLinearEquiv.isUnit_det'.ne_zero
  simp only [affineDensity, density, neg_add, Real.exp_add, Real.exp_neg,
    Real.exp_log hd]
  ring

noncomputable def affinePotential (V : E → ℝ) (θ : ℝ) (L : E ≃L[ℝ] E) (b x : E) : ℝ :=
  normalizedPotential V θ (L.symm (x - b)) + Real.log |LinearMap.det L.toLinearMap|

theorem tendsto_affinePotential {ι : Type*} {l : Filter ι}
    {V : E → ℝ} (hVc : Continuous V) (hVi : Integrable (fun x => Real.exp (-V x)) volume)
    {θn : ι → ℝ} {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (hθn : ∀ i, θn i ∈ Icc (0 : ℝ) 1)
    (hlim : Tendsto θn l (𝓝 θ)) {Ln : ι → E ≃L[ℝ] E} {L : E ≃L[ℝ] E}
    (hL : Tendsto (fun i => (Ln i : E →L[ℝ] E)) l (𝓝 (L : E →L[ℝ] E)))
    {bn xn : ι → E} {b x : E} (hb : Tendsto bn l (𝓝 b)) (hx : Tendsto xn l (𝓝 x)) :
    Tendsto (fun i => affinePotential V (θn i) (Ln i) (bn i) (xn i)) l
      (𝓝 (affinePotential V θ L b x)) := by
  have happ : Continuous (fun p : (E →L[ℝ] E) × E => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hy : Tendsto (fun i => (Ln i).symm (xn i - bn i)) l (𝓝 (L.symm (x - b))) :=
    happ.continuousAt.tendsto.comp ((tendsto_symm_clm hL).prodMk_nhds (hx.sub hb))
  have harg : Tendsto (fun i => (θn i, (Ln i).symm (xn i - bn i))) l
      (𝓝[Icc (0 : ℝ) 1 ×ˢ univ] (θ, L.symm (x - b))) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim.prodMk_nhds hy,
      Eventually.of_forall fun i => ⟨hθn i, mem_univ _⟩⟩
  have hbase := Filter.Tendsto.comp
    (continuousOn_normalizedPotential hVc hVi (θ, L.symm (x - b)) ⟨hθ, mem_univ _⟩) harg
  have hdet : Tendsto (fun i => Real.log |LinearMap.det (Ln i).toLinearMap|) l
      (𝓝 (Real.log |LinearMap.det L.toLinearMap|)) :=
    ((ContinuousLinearMap.continuous_det.tendsto (L : E →L[ℝ] E)).comp hL).abs.log
      (abs_ne_zero.mpr L.toLinearEquiv.isUnit_det'.ne_zero)
  exact hbase.add hdet

set_option maxHeartbeats 600000 in
/-- Varying the homotopy parameter and affine map preserves local uniform potential convergence. -/
theorem tendstoLocallyUniformly_affinePotential {ι : Type*} {l : Filter ι}
    {V : E → ℝ} (hVc : Continuous V) (hVi : Integrable (fun x => Real.exp (-V x)) volume)
    {θn : ι → ℝ} {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (hθn : ∀ i, θn i ∈ Icc (0 : ℝ) 1)
    (hlim : Tendsto θn l (𝓝 θ)) {Ln : ι → E ≃L[ℝ] E} {L : E ≃L[ℝ] E}
    (hL : Tendsto (fun i => (Ln i : E →L[ℝ] E)) l (𝓝 (L : E →L[ℝ] E)))
    {bn : ι → E} {b : E} (hb : Tendsto bn l (𝓝 b)) :
    TendstoLocallyUniformly (fun i => affinePotential V (θn i) (Ln i) (bn i))
      (affinePotential V θ L b) l := by
  apply tendstoLocallyUniformly_iff_forall_tendsto.mpr
  intro x
  have hcbase : Continuous (normalizedPotential V θ) := by
    unfold normalizedPotential potential
    fun_prop
  have hcoord : Continuous (fun x : E => L.symm (x - b)) :=
    L.symm.continuous.comp (continuous_id.sub continuous_const)
  have hc : Continuous (affinePotential V θ L b) := (hcbase.comp hcoord).add continuous_const
  have hleft : Tendsto (fun p : ι × E => affinePotential V θ L b p.2)
      (l ×ˢ 𝓝 x) (𝓝 (affinePotential V θ L b x)) :=
    hc.continuousAt.tendsto.comp tendsto_snd
  have hright : Tendsto (fun p : ι × E => affinePotential V (θn p.1) (Ln p.1) (bn p.1) p.2)
      (l ×ˢ 𝓝 x) (𝓝 (affinePotential V θ L b x)) :=
    tendsto_affinePotential (ι := ι × E) (l := l ×ˢ 𝓝 x)
      (θn := fun p => θn p.1) (Ln := fun p => Ln p.1) (bn := fun p => bn p.1)
      (xn := fun p => p.2) hVc hVi hθ (fun p => hθn p.1) (hlim.comp tendsto_fst)
      (hL.comp tendsto_fst) (hb.comp tendsto_fst) tendsto_snd
  exact (hleft.prodMk_nhds hright).mono_right (nhds_le_uniformity _)

end Submission.Obl.Root.DensityLone
