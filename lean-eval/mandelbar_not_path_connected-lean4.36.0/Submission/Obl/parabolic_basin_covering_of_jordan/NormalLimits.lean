import Submission.Port.RealIrreducible
import Mathlib
import Submission.LeanPool.RiemannMappingTheorem.Hurwitz
import Submission.LeanPool.RiemannMappingTheorem.Montel

open Set Filter Topology Function Metric

namespace Submission.Obl.parabolic_basin_covering_of_jordan

variable {ι : Type*} {l : Filter ι} [NeBot l]

/-- A nonconstant locally uniform holomorphic limit takes each of its values already
in every sufficiently late member of the sequence. -/
lemma eventually_mem_image_of_nonconstant_limit
    {D : Set ℂ} {g : ℂ → ℂ} {G : ι → ℂ → ℂ}
    (hDo : IsOpen D) (hDc : IsPreconnected D)
    (hG : ∀ n, DifferentiableOn ℂ (G n) D)
    (hlim : TendstoLocallyUniformlyOn G g l D)
    (hnc : ¬ ∃ v, ∀ w ∈ D, g w = v) {y : ℂ} (hy : y ∈ g '' D) :
    ∀ᶠ n in l, y ∈ G n '' D := by
  obtain ⟨w, hw, hwy⟩ := hy
  have hg : DifferentiableOn ℂ g D :=
    hlim.differentiableOn (Eventually.of_forall hG) hDo
  have hsub : TendstoLocallyUniformlyOn (fun n w => G n w - y)
      (fun w => g w - y) l D :=
    hurwitz4 hlim (uniformContinuous_id.sub uniformContinuous_const)
  have hne : ∀ w ∈ D, ∀ᶠ v in 𝓝[≠] w, g v - y ≠ 0 := by
    apply (hurwitz_1 hDo hDc (hg.sub_const y)).resolve_left
    intro hc
    apply hnc
    exact ⟨y, fun w hw => sub_eq_zero.mp (hc hw)⟩
  have hh := hurwitz3 hDo (Eventually.of_forall (fun n => (hG n).sub_const y))
    hsub hw (sub_eq_zero.mpr hwy) (hne w hw) (hDo.mem_nhds hw)
  filter_upwards [hh] with n hn
  obtain ⟨v, hv, hgv⟩ := hn
  exact ⟨v, hv, sub_eq_zero.mp hgv⟩

/-- Holomorphic limits whose approximants eventually omit every basin point are
constant if one limit value is on the basin boundary. -/
lemma limit_constant_of_eventually_omits_open
    {D U : Set ℂ} {a : ℂ} {g : ℂ → ℂ} {G : ι → ℂ → ℂ}
    (hDo : IsOpen D) (hDc : IsPreconnected D) (ha : a ∈ D)
    (hG : ∀ n, DifferentiableOn ℂ (G n) D)
    (hlim : TendstoLocallyUniformlyOn G g l D)
    (hboundary : g a ∈ closure U)
    (homit : ∀ w ∈ U, ∀ᶠ n in l, w ∉ G n '' D) :
    ∀ w ∈ D, g w = g a := by
  have hg : AnalyticOnNhd ℂ g D :=
    (hlim.differentiableOn (Eventually.of_forall hG) hDo).analyticOnNhd hDo
  rcases hg.is_constant_or_isOpen hDc with hc | ho
  · obtain ⟨v, hv⟩ := hc
    intro w hw
    exact (hv w hw).trans (hv a ha).symm
  · by_contra hnc
    have hnconst : ¬ ∃ v, ∀ w ∈ D, g w = v := by
      rintro ⟨v, hv⟩
      exact hnc (fun w hw => (hv w hw).trans (hv a ha).symm)
    have hopen : IsOpen (g '' D) := ho D Subset.rfl hDo
    obtain ⟨v, hvimage, hvU⟩ :=
      (mem_closure_iff_nhds.mp hboundary) _ (hopen.mem_nhds (mem_image_of_mem g ha))
    have hin := eventually_mem_image_of_nonconstant_limit hDo hDc hG hlim hnconst hvimage
    exact (hin.and (homit v hvU)).exists.elim (fun _ h => h.2 h.1)

/-- A limit of inverse branches over a domain separated from the attracting
point is constant when its base value is on the basin boundary. -/
lemma inverse_limit_constant
    {D U : Set ℂ} {F g : ℂ → ℂ} {G : ι → ℂ → ℂ} {k : ι → ℕ} {a z : ℂ}
    (hDo : IsOpen D) (hDc : IsPreconnected D) (ha : a ∈ D)
    (hG : ∀ n, DifferentiableOn ℂ (G n) D)
    (hlim : TendstoLocallyUniformlyOn G g l D)
    (hboundary : g a ∈ closure U)
    (hinv : ∀ n w, w ∈ D → F^[k n] (G n w) = w)
    (hk : Tendsto k l atTop)
    (hbasin : ∀ w ∈ U, Tendsto (fun n => F^[n] w) atTop (𝓝 z))
    (hz : z ∉ closure D) :
    ∀ w ∈ D, g w = g a := by
  apply limit_constant_of_eventually_omits_open hDo hDc ha hG hlim hboundary
  intro w hw
  have hout : ∀ᶠ n in l, F^[k n] w ∉ closure D :=
    ((hbasin w hw).comp hk).eventually (isClosed_closure.compl_mem_nhds hz)
  filter_upwards [hout] with n hn
  rintro ⟨v, hv, hvw⟩
  apply hn
  rw [← hvw, hinv n v hv]
  exact subset_closure hv

/-- A boundary fixed point with uniformly bounded inverse branches over one
neighborhood, separated from the attracting limit, is repelling. -/
lemma repelling_of_bounded_inverses
    {D U : Set ℂ} {F : ℂ → ℂ} {G : ℕ → ℂ → ℂ} {a z : ℂ} {M : ℝ}
    (hDo : IsOpen D) (hDc : IsPreconnected D) (ha : a ∈ D)
    (hF : Differentiable ℂ F) (hfix : F a = a)
    (hG : ∀ n, DifferentiableOn ℂ (G n) D)
    (hbase : ∀ n, G n a = a)
    (hinv : ∀ n w, w ∈ D → F^[n] (G n w) = w)
    (hbound : ∀ n w, w ∈ D → ‖G n w‖ ≤ M)
    (hboundary : a ∈ closure U)
    (hbasin : ∀ w ∈ U, Tendsto (fun n => F^[n] w) atTop (𝓝 z))
    (hz : z ∉ closure D) :
    1 < ‖deriv F a‖ := by
  classical
  by_contra hn
  have hle : ‖deriv F a‖ ≤ 1 := le_of_not_gt hn
  let B := 𝓑 D (fun _ => closedBall (0 : ℂ) M)
  let H : ℕ → 𝓒 D := G
  have hB : IsCompact B := isCompact_𝓑 hDo (fun _ _ => isCompact_closedBall _ _)
  have hmem (n : ℕ) : H n ∈ B := by
    refine ⟨hG n, ?_⟩
    intro K hK w hw
    simpa only [mem_closedBall, dist_zero_right] using hbound n w (hK.1 hw)
  obtain ⟨g, hg, hcluster⟩ := hB.exists_mapClusterPt (f := atTop) (u := H)
    (tendsto_principal.mpr (Eventually.of_forall hmem))
  obtain ⟨L, hLtop, hL⟩ := mapClusterPt_iff_ultrafilter.mp hcluster
  have hlim : TendstoLocallyUniformlyOn G g (L : Filter ℕ) D :=
    (tendsto_𝓒_iff hDo).mp hL
  have hga : g a = a := tendsto_nhds_unique (hlim.tendsto_at ha)
    (tendsto_const_nhds.congr fun n => (hbase n).symm)
  have hconst := inverse_limit_constant hDo hDc ha hG hlim
    (hga.symm ▸ hboundary) hinv (show Tendsto id (L : Filter ℕ) atTop from hLtop)
    hbasin hz
  have hderzero : deriv g a = 0 := by
    have he : g =ᶠ[𝓝 a] fun _ => g a :=
      (hDo.eventually_mem ha).mono fun w hw => hconst w hw
    simpa only [deriv_const] using he.deriv_eq
  have hdlim : Tendsto (fun n => ‖deriv (G n) a‖) (L : Filter ℕ) (𝓝 0) := by
    simpa only [hderzero, norm_zero, Function.comp_apply] using
      ((hlim.deriv (Eventually.of_forall hG) hDo).tendsto_at ha).norm
  have hderbound (n : ℕ) : 1 ≤ ‖deriv (G n) a‖ := by
    have hFn : HasDerivAt (F^[n]) ((deriv F a)^n) (G n a) := by
      rw [hbase n]
      exact (hF a).hasDerivAt.iterate a hfix n
    have hc := hFn.comp a ((hG n).differentiableAt (hDo.mem_nhds ha)).hasDerivAt
    have he : (F^[n] ∘ G n) =ᶠ[𝓝 a] id :=
      (hDo.eventually_mem ha).mono fun w hw => hinv n w hw
    have hmul : (deriv F a)^n * deriv (G n) a = 1 := by
      have hh := hc.deriv
      rw [he.deriv_eq, deriv_id] at hh
      exact hh.symm
    have hm := congrArg norm hmul
    rw [norm_mul, norm_pow, norm_one] at hm
    have hp : ‖deriv F a‖^n ≤ 1 := pow_le_one₀ (norm_nonneg _) hle
    nlinarith [norm_nonneg (deriv (G n) a)]
  have hcontra : (1 : ℝ) ≤ 0 := ge_of_tendsto hdlim (Eventually.of_forall hderbound)
  norm_num at hcontra

end Submission.Obl.parabolic_basin_covering_of_jordan
