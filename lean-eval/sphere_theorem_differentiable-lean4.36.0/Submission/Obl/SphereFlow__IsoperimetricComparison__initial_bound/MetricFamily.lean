import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.MetricJet
import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.QuadraticEstimate

open Set Filter Metric
open scoped Topology ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable local instance MetricFamily_local_1 : NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance MetricFamily_local_2 : NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
noncomputable local instance MetricFamily_local_3 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance MetricFamily_local_4 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
noncomputable local instance MetricFamily_local_5 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance MetricFamily_local_6 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

lemma contDiff_metricKoszul {n : ℕ∞ω} :
    ContDiff ℝ n (metricKoszul (E := E)) := by
  let S := (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hflip : ContDiff ℝ n
      (fun D : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ => D.flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E (E →L[ℝ] ℝ)).toContinuousLinearEquiv.contDiff
  exact ((contDiff_id.add (hflip.comp (contDiff_const.clm_comp contDiff_id))).sub
    (contDiff_const.clm_comp hflip)).const_smul (1 / 2 : ℝ)

lemma contDiffAt_metricChristoffel [CompleteSpace E]
    {B : E →L[ℝ] E →L[ℝ] ℝ} (hB : B.IsInvertible)
    (D : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) {n : ℕ∞ω} :
    ContDiffAt ℝ n
      (fun p : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) =>
        metricChristoffel p.1 p.2) (B, D) := by
  have hi := hB.contDiffAt_map_inverse (n := n)
  have hleft := (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E).contDiff.contDiffAt.comp
    (B, D) (hi.comp (B, D) contDiffAt_fst)
  exact hleft.clm_comp (contDiff_metricKoszul.contDiffAt.comp (B, D) contDiffAt_snd)

/-- The quadratic coordinate correction varies smoothly with its bilinear
coefficient and its coordinate argument. -/
lemma contDiff_normalCoordinateMap_family {n : ℕ∞ω} :
    ContDiff ℝ n
      (fun p : (E →L[ℝ] E →L[ℝ] E) × E => normalCoordinateMap p.1 p.2) := by
  exact contDiff_snd.sub
    ((contDiff_fst.clm_apply contDiff_snd).clm_apply contDiff_snd |>.const_smul (1 / 2 : ℝ))

lemma contDiff_bilinearComp_family {n : ℕ∞ω} :
    ContDiff ℝ n
      (fun p : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E) =>
        p.1.bilinearComp p.2 p.2) := by
  have hflip : ContDiff ℝ n (fun B : E →L[ℝ] E →L[ℝ] ℝ => B.flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.contDiff
  exact hflip.comp ((hflip.comp (contDiff_fst.clm_comp contDiff_snd)).clm_comp contDiff_snd)

/-- The Christoffel coefficient of a metric in a fixed coordinate chart. -/
noncomputable def chartChristoffel (G : E → E →L[ℝ] E →L[ℝ] ℝ) (p : E) :
    E →L[ℝ] E →L[ℝ] E := metricChristoffel (G p) (fderiv ℝ G p)

/-- The pullback metric after centering the quadratic correction at `p`.
For symmetric metrics its two linear factors are the differential of the
coordinate correction. -/
noncomputable def normalMetric (G : E → E →L[ℝ] E →L[ℝ] ℝ) (p v : E) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  let Γ := chartChristoffel G p
  let A := ContinuousLinearMap.id ℝ E - Γ v
  (G (p + normalCoordinateMap Γ v)).bilinearComp A A

lemma normalMetric_zero (G : E → E →L[ℝ] E →L[ℝ] ℝ) (p : E) :
    normalMetric G p 0 = G p := by
  ext a b
  simp [normalMetric, normalCoordinateMap_zero]

lemma contDiffAt_chartChristoffel [CompleteSpace E]
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} {p : E}
    (hG : ContDiffAt ℝ ∞ G p) (hinv : (G p).IsInvertible) :
    ContDiffAt ℝ ∞ (chartChristoffel G) p := by
  exact (contDiffAt_metricChristoffel hinv (fderiv ℝ G p)).comp p
    (hG.prodMk (hG.fderiv_right (by simp)))

set_option maxHeartbeats 800000 in
lemma contDiffAt_normalMetric [CompleteSpace E]
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} {p v : E}
    (hp : ContDiffAt ℝ ∞ G p) (hinv : (G p).IsInvertible)
    (hv : ContDiffAt ℝ ∞ G (p + normalCoordinateMap (chartChristoffel G p) v)) :
    ContDiffAt ℝ ∞ (Function.uncurry (normalMetric G)) (p, v) := by
  have hΓ : ContDiffAt ℝ ∞ (fun q : E × E => chartChristoffel G q.1) (p, v) :=
    (contDiffAt_chartChristoffel hp hinv).comp (p, v) contDiffAt_fst
  have hΨ : ContDiffAt ℝ ∞
      (fun q : E × E => normalCoordinateMap (chartChristoffel G q.1) q.2) (p, v) :=
    contDiff_normalCoordinateMap_family.contDiffAt.comp (p, v) (hΓ.prodMk contDiffAt_snd)
  have hA : ContDiffAt ℝ ∞
      (fun q : E × E => ContinuousLinearMap.id ℝ E - chartChristoffel G q.1 q.2) (p, v) :=
    contDiffAt_const.sub (hΓ.clm_apply contDiffAt_snd)
  have hB : ContDiffAt ℝ ∞
      (fun q : E × E => G (q.1 + normalCoordinateMap (chartChristoffel G q.1) q.2))
      (p, v) := hv.comp (p, v) (contDiffAt_fst.add hΨ)
  have hh := (contDiff_bilinearComp_family (E := E) (n := ∞)).contDiffAt.comp
    (p, v) (hB.prodMk hA)
  convert hh using 1
  funext q
  rfl

lemma normalMetric_hasFDerivAt_zero [CompleteSpace E]
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} {p : E}
    (hG : ContDiffAt ℝ ∞ G p) (hinv : (G p).IsInvertible)
    (hsym : ∀ᶠ q in 𝓝 p, ∀ a b, G q a b = G q b a) :
    HasFDerivAt (normalMetric G p) (0 : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (0 : E) := by
  let Gp : E → E →L[ℝ] E →L[ℝ] ℝ := fun v => G (p + v)
  have hd : HasFDerivAt Gp (fderiv ℝ G p) 0 := by
    have hshift : HasFDerivAt (fun v : E => p + v) (ContinuousLinearMap.id ℝ E) 0 := by
      exact (hasFDerivAt_id (0 : E)).const_add p
    have hg' : HasFDerivAt G (fderiv ℝ G p) (p + 0) := by
      simpa only [add_zero] using (hG.differentiableAt (by simp)).hasFDerivAt
    simpa only [Gp, Function.comp_def, ContinuousLinearMap.comp_id] using
      hg'.comp (0 : E) hshift
  have hsymp : ∀ᶠ q in 𝓝 (0 : E), ∀ a b, Gp q a b = Gp q b a := by
    have ht : Tendsto (fun v : E => p + v) (𝓝 0) (𝓝 p) := by
      simpa only [id_eq, add_zero] using (continuous_id.const_add p).tendsto (0 : E)
    exact ht hsym
  have hΓ : ∀ a b, chartChristoffel G p a b = chartChristoffel G p b a :=
    metricChristoffel_symmetric _ (metric_derivative_symmetric hd hsymp)
  have hcoef (a b : E) : HasFDerivAt (fun v => normalMetric G p v a b)
      (0 : E →L[ℝ] ℝ) (0 : E) := by
    have h := metric_normalCoordinateMap_hasFDerivAt_zero hd
      (by simpa only [Gp, add_zero] using hinv) hsymp a b
    have hh : HasFDerivAt (fun v => G (p + normalCoordinateMap (chartChristoffel G p) v)
      (fderiv ℝ (normalCoordinateMap (chartChristoffel G p)) v a)
      (fderiv ℝ (normalCoordinateMap (chartChristoffel G p)) v b)) (0 : E →L[ℝ] ℝ) 0 := by
      simpa only [Gp, add_zero, chartChristoffel] using h
    simpa only [normalMetric, ContinuousLinearMap.bilinearComp_apply,
      fun v => (normalCoordinateMap_hasFDerivAt _ hΓ v).fderiv] using hh
  have hsmooth : ContDiffAt ℝ ∞ (normalMetric G p) (0 : E) := by
    have hh := contDiffAt_normalMetric hG hinv
      (by simpa only [normalCoordinateMap_zero, add_zero] using hG :
        ContDiffAt ℝ ∞ G (p + normalCoordinateMap (chartChristoffel G p) 0))
    exact hh.comp 0 (contDiffAt_const.prodMk contDiffAt_id)
  have hdmetric := (hsmooth.differentiableAt (by simp)).hasFDerivAt
  convert hdmetric using 1
  ext w a b
  have ha := (hdmetric.clm_apply (hasFDerivAt_const a (0 : E))).clm_apply
    (hasFDerivAt_const b (0 : E))
  have heq := (hcoef a b).unique ha
  simpa using DFunLike.congr_fun heq w

/-- Quadratic normal coordinates have one metric error constant for all
centers in a compact subset of a smooth metric chart. -/
theorem exists_uniform_normalMetric_bound [CompleteSpace E] [ProperSpace E]
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} {U K : Set E}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hinv : ∀ p ∈ U, (G p).IsInvertible)
    (hsym : ∀ p ∈ U, ∀ a b, G p a b = G p b a)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ R C : ℝ, 0 < R ∧ 0 ≤ C ∧
      (∀ p ∈ K, ∀ v ∈ closedBall (0 : E) R,
        p + normalCoordinateMap (chartChristoffel G p) v ∈ U) ∧
      ∀ p ∈ K, ∀ v ∈ ball (0 : E) R,
        ‖normalMetric G p v - G p‖ ≤ C * ‖v‖ ^ 2 := by
  let W : Set (E × E) := interior
    {q | q.1 ∈ U ∧ q.1 + normalCoordinateMap (chartChristoffel G q.1) q.2 ∈ U}
  have hGa (p : E) (hp : p ∈ U) : ContDiffAt ℝ ∞ G p :=
    (hG p hp).contDiffAt (hU.mem_nhds hp)
  have hKW : K ×ˢ {(0 : E)} ⊆ W := by
    rintro ⟨p, v⟩ ⟨hp, hv⟩
    have hv0 : v = 0 := hv
    subst v
    have hΓ : ContDiffAt ℝ ∞ (fun q : E × E => chartChristoffel G q.1) (p, 0) :=
      (contDiffAt_chartChristoffel (hGa p (hKU hp)) (hinv p (hKU hp))).comp
        (p, 0) contDiffAt_fst
    have hΨ : ContinuousAt
        (fun q : E × E => q.1 + normalCoordinateMap (chartChristoffel G q.1) q.2) (p, 0) :=
      (contDiffAt_fst.add (contDiff_normalCoordinateMap_family.contDiffAt.comp
        (p, 0) (hΓ.prodMk contDiffAt_snd))).continuousAt
    apply mem_interior_iff_mem_nhds.mpr
    rw [Set.setOf_and]
    apply inter_mem
    · exact continuous_fst.continuousAt.preimage_mem_nhds (hU.mem_nhds (hKU hp))
    · exact hΨ.preimage_mem_nhds (by
        simpa only [normalCoordinateMap_zero, add_zero] using hU.mem_nhds (hKU hp))
  have hsmooth (q : E × E) (hq : q ∈ W) :
      ContDiffAt ℝ 2 (Function.uncurry (normalMetric G)) q := by
    have hh := interior_subset hq
    exact (contDiffAt_normalMetric (hGa q.1 hh.1) (hinv q.1 hh.1)
      (hGa _ hh.2)).of_le (by simp)
  have hzero (p : E) (hp : p ∈ K) : fderiv ℝ (normalMetric G p) 0 = 0 := by
    apply (normalMetric_hasFDerivAt_zero (hGa p (hKU hp)) (hinv p (hKU hp)) ?_).fderiv
    filter_upwards [hU.mem_nhds (hKU hp)] with q hq
    exact hsym q hq
  obtain ⟨R, C, hR, hC, hRW, hb⟩ :=
    exists_uniform_quadratic_bound_on hK isOpen_interior hKW hsmooth hzero
  refine ⟨R, C, hR, hC, ?_, ?_⟩
  · intro p hp v hv
    exact (interior_subset (hRW (show (p, v) ∈ K ×ˢ closedBall (0 : E) R from ⟨hp, hv⟩))).2
  · intro p hp v hv
    simpa only [normalMetric_zero] using hb p hp v hv

end Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
