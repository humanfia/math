-- Adapted from o012/x0027, Surgery__nonzeroClutchedTetrahedronIntegral/TypeIIPageSupport.lean, in this LOT tree.
-- Adapted from o005/x0066, commit c2a3d7c, Submission/Obl/Disk__framedTetrahedronPeriod/TypeIIPageSupport.lean.
import Submission.Obl.Surgery__movingMeridianMoment.TypeIIPageCoordinates

/-! # Localization of the actual type-II five-form on both pages -/

namespace Submission.Obl.Surgery__movingMeridianMoment.TypeIIPageSupport

open Set Metric Filter Topology TypeIISurface TypeIIPush TypeIIMeridians TypeIIFlux
open TypeIICap TypeIICollar TypeIIThirdMeridian TypeIIVertexChart TypeIIVolume TypeIIPageCoordinates
open scoped ContDiff unitInterval

noncomputable section

variable (K : FilledMotions)

def stationaryForm (q : PageChart) :=
  vertexForm (fun y : PageChart ↦ (stationary K.vertex y.2).1)
    (fun y : PageChart ↦ (stationary K.vertex y.2).2) (fun y ↦ stationaryDirection y.2) q

theorem stationary_zero {q : PageChart} (hq : q ∈ page K) : stationaryForm K q = 0 := by
  exact vertexForm_physical
    ((smooth_flatten K.vertex (away_mark K.vertex hq.2)).continuousAt.comp continuousAt_snd)
    (flatten_avoids K.vertex hq.2).2 _

private def flow (q : PageChart) := K.vertex.move q.1 (flatten K.vertex q.2)

private theorem physical_germ {q : PageChart} (hq : q ∈ page K)
    (he : (fun z : PageChart ↦ moving K.vertex z.1 z.2) =ᶠ[𝓝 q] physical ∘ flow K) :
    movingForm K q = 0 := by
  let s : I := ⟨q.1.1,hq.1.1⟩
  let t : I := ⟨q.1.2,hq.1.2⟩
  have hf := flatten_avoids K.vertex hq.2
  have hp : flow K q ≠ peg := (flow_avoids K.vertex s t hf.1 hf.2).2
  have hc : ContinuousAt (flow K) q :=
    K.vertex.smooth.continuous.continuousAt.comp (continuousAt_fst.prodMk
      ((smooth_flatten K.vertex (away_mark K.vertex hq.2)).continuousAt.comp continuousAt_snd))
  change vertexForm (movingPhase K) (movingPeg K) (movingMark K) q = _
  exact (vertexForm_germ (a := movingPhase K) (u := movingPeg K) (v := movingMark K)
    (he.fun_comp Prod.fst) (he.fun_comp Prod.snd) (Filter.EventuallyEq.refl _ _)).trans
      (vertexForm_physical hc hp _)

private def seamBand : Set PageChart :=
  {q | q.1.1 < 1/8 ∨ 7/8 < q.1.1 ∨ q.1.2 < 1/8 ∨ 7/8 < q.1.2}

private theorem seam_open : IsOpen seamBand := by
  have hs : Continuous (fun q : PageChart ↦ q.1.1) := continuous_fst.comp continuous_fst
  have ht : Continuous (fun q : PageChart ↦ q.1.2) := continuous_snd.comp continuous_fst
  change IsOpen ({q : PageChart | q.1.1 < 1/8} ∪
    ({q : PageChart | 7/8 < q.1.1} ∪ ({q : PageChart | q.1.2 < 1/8} ∪ {q : PageChart | 7/8 < q.1.2})))
  exact (isOpen_lt hs continuous_const).union ((isOpen_lt continuous_const hs).union
    ((isOpen_lt ht continuous_const).union (isOpen_lt continuous_const ht)))

private theorem seam_zero {q : PageChart} (hq : q ∈ page K) (hb : q ∈ seamBand) :
    movingForm K q = 0 := by
  apply physical_germ K hq
  filter_upwards [seam_open.mem_nhds hb] with z hz
  apply moving_on_collar
  rcases hz with h | h | h | h
  · exact Or.inl h.le
  · exact Or.inr (Or.inl h.le)
  · exact Or.inr (Or.inr (Or.inl h.le))
  · exact Or.inr (Or.inr (Or.inr h.le))

private theorem outside_zero {q : PageChart} (hq : q ∈ page K)
    (ho : 5*K.r/8 < radius q.2) : movingForm K q = 0 := by
  have h : Continuous (fun z : PageChart ↦ radius z.2) := (continuous_snd.sub continuous_const).norm
  apply physical_germ K hq
  filter_upwards [h.continuousAt.eventually (lt_mem_nhds ho)] with z hz
  exact moving_outer K.vertex _ _ hz.le

private def innerParam : Set PageChart := {q | q.1.1 ∈ Ioo (0:ℝ) 1 ∧ q.1.2 ∈ Ioo (0:ℝ) 1}

private theorem innerParam_open : IsOpen innerParam :=
  (isOpen_Ioo.preimage (continuous_fst.comp continuous_fst)).inter
    (isOpen_Ioo.preimage (continuous_snd.comp continuous_fst))

private theorem capRadius_lt {x : V} (ht : capRadius K.vertex x < 2) :
    radius x < 3*K.r/4 := by
  change 8*(radius x-K.r/2)/K.r < 2 at ht
  linarith [(div_lt_iff₀ K.positive).mp ht]

private theorem hole_zero {q : PageChart} (hp : q ∈ innerParam)
    (hr : capRadius K.vertex q.2 ≤ 0) : movingForm K q = 0 := by
  have hc : Continuous (fun z : PageChart ↦ capRadius K.vertex z.2) :=
    (continuous_const.mul ((continuous_snd.sub continuous_const).norm.sub continuous_const)).div_const _
  apply vertexForm_constant_phase (k := 1)
  filter_upwards [innerParam_open.mem_nhds hp,
    hc.continuousAt.eventually (gt_mem_nhds (show capRadius K.vertex q.2 < 1/2 by linarith))]
    with z hz hsmall
  let s : I := ⟨z.1.1,hz.1.1.le,hz.1.2.le⟩
  let t : I := ⟨z.1.2,hz.2.1.le,hz.2.2.le⟩
  have he := moving_inner K.vertex s t (capRadius_lt K (lt_trans hsmall (by norm_num))).le
  have h0 : ramp (capRadius K.vertex z.2) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by change 3*capRadius K.vertex z.2-2 ≤ 0; linarith)
  change (moving K.vertex ((s:ℝ),(t:ℝ)) z.2).1 = 1
  rw [he]
  simp [pair,capLift,h0,turns]

/-- Every nonzero value on the closed page has its preimage in the single
smooth spherical chart. The parameter seams and the excised-ball wall
are included in this pointwise assertion. -/
theorem nonzero_in_image {q : PageChart} (hq : q ∈ page K) (hn : movingForm K q ≠ 0) :
    q ∈ embed K '' domain := by
  have hp : q ∈ innerParam := by
    by_contra h
    apply hn (seam_zero K hq ?_)
    by_contra hb
    apply h
    change ¬(_ < _ ∨ _ < _ ∨ _ < _ ∨ _ < _) at hb
    push Not at hb
    exact ⟨⟨by linarith [hb.1],by linarith [hb.2.1]⟩,
      ⟨by linarith [hb.2.2.1],by linarith [hb.2.2.2]⟩⟩
  have h₀ : 0 < capRadius K.vertex q.2 :=
    lt_of_not_ge (fun h ↦ hn (hole_zero K hp h))
  have h₂ : capRadius K.vertex q.2 < 2 := by
    by_contra! h
    change 2 ≤ 8*(radius q.2-K.r/2)/K.r at h
    exact hn (outside_zero K hq (by linarith [(le_div_iff₀ K.positive).mp h, K.positive]))
  apply image_of_weight K hq hp ⟨h₀,h₂⟩
  intro hz
  let s : I := ⟨q.1.1,hq.1.1⟩
  let t : I := ⟨q.1.2,hq.1.2⟩
  have he : movingMark K q = stationaryDirection q.2 := direction_inner K s t
    (by linarith [capRadius_lt K h₂,K.positive])
  apply hn
  simp [movingForm,vertexForm,he,hz]

end
end Submission.Obl.Surgery__movingMeridianMoment.TypeIIPageSupport
