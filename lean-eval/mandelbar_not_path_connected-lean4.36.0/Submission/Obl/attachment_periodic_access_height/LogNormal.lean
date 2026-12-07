import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.BlochDisk
import Submission.LeanPool.RiemannMappingTheorem.Montel

/-! Normality of normalized, locally injective, nonvanishing functions on a half-plane. -/

open Complex Set Filter Topology Function Metric

namespace Submission.Obl.attachment_periodic_access_height

lemma differentiableOn_of_exp_eq {U : Set ℂ} (hU : IsOpen U) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hg : ContinuousOn g U)
    (heq : EqOn (fun w => Complex.exp (g w)) f U) : DifferentiableOn ℂ g U := by
  intro z hz
  have hgc : ContinuousAt g z := hg.continuousAt (hU.mem_nhds hz)
  have hexp := Complex.hasStrictDerivAt_exp (g z)
  let L := hexp.localInverse Complex.exp (Complex.exp (g z)) (g z) (Complex.exp_ne_zero _)
  have hLd : DifferentiableAt ℂ L (f z) := by
    rw [← heq hz]
    exact (hexp.to_localInverse (Complex.exp_ne_zero _)).hasDerivAt.differentiableAt
  have hcomp : DifferentiableAt ℂ (fun w => L (f w)) z :=
    hLd.comp z (hf.differentiableAt (hU.mem_nhds hz))
  have hsame : (fun w => L (f w)) =ᶠ[𝓝 z] g := by
    filter_upwards [hgc (hexp.eventually_left_inverse (Complex.exp_ne_zero _)),
      hU.mem_nhds hz] with w hw hwU
    change L (Complex.exp (g w)) = g w at hw
    have he : Complex.exp (g w) = f w := heq hwU
    rwa [he] at hw
  exact (hcomp.congr_of_eventuallyEq hsame.symm).differentiableWithinAt

lemma exists_holomorphic_log_on_convex {U : Set ℂ} (hU : IsOpen U)
    (hconv : Convex ℝ U) {f : ℂ → ℂ} {a : ℂ} (ha : a ∈ U)
    (hf : DifferentiableOn ℂ f U) (hnz : ∀ w ∈ U, f w ≠ 0) (hfa : f a = 1) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ g a = 0 ∧
      EqOn (fun w => Complex.exp (g w)) f U := by
  haveI : ContractibleSpace U := hconv.contractibleSpace ⟨a, ha⟩
  have hsimply : IsSimplyConnected U := by
    change SimplyConnectedSpace U
    infer_instance
  obtain ⟨g, hg, heq⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsimply hU
    hf.continuousOn (by rintro ⟨w, hw, he⟩; exact hnz w hw he)
  have hgd : DifferentiableOn ℂ g U := differentiableOn_of_exp_eq hU hf hg heq
  refine ⟨fun w => g w - g a, hgd.sub_const _, by simp, fun w hw => ?_⟩
  change Complex.exp (g w - g a) = f w
  have hew : Complex.exp (g w) = f w := heq hw
  have hea : Complex.exp (g a) = f a := heq ha
  rw [Complex.exp_sub, hew, hea, hfa, div_one]

lemma halfPlane_log_bound {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g {w : ℂ | 0 < w.re}) (hg1 : g 1 = 0)
    (hinj : ∀ a : ℂ, InjOn (fun w => Complex.exp (g w))
      (ball a 1 ∩ {w : ℂ | 0 < w.re}))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {w : ℂ} (hw : δ ≤ w.re) :
    ‖g w‖ ≤ (256 * Real.pi / δ) * ‖w - 1‖ := by
  have hU : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const continuous_re
  have hd : ∀ v ∈ {v : ℂ | δ ≤ v.re}, DifferentiableAt ℂ g v := fun v hv =>
    hg.differentiableAt (hU.mem_nhds (lt_of_lt_of_le hδ hv))
  have hbound : ∀ v ∈ {v : ℂ | δ ≤ v.re}, ‖deriv g v‖ ≤ 256 * Real.pi / δ := by
    intro v hv
    have hb : ball v (δ / 2) ⊆ {w : ℂ | 0 < w.re} := by
      intro y hy
      have hh := Complex.re_le_norm (v - y)
      rw [Complex.sub_re, ← dist_eq_norm, dist_comm] at hh
      rw [mem_ball] at hy
      change 0 < y.re
      change δ ≤ v.re at hv
      linarith
    have hi : ball v (δ / 2) ⊆ ball v 1 ∩ {w : ℂ | 0 < w.re} := fun y hy =>
      ⟨(ball_subset_ball (by linarith)) hy, hb hy⟩
    have hh := norm_deriv_lt_of_exp_injOn (by positivity : 0 < δ / 2)
      (hg.mono hb) ((hinj v).mono hi)
    convert hh.le using 1 <;> ring
  have hh := (convex_halfSpace_re_ge δ).norm_image_sub_le_of_norm_deriv_le
    hd hbound (show (1 : ℂ) ∈ {v : ℂ | δ ≤ v.re} by simpa using hδ1) hw
  simpa only [hg1, sub_zero] using hh

lemma uniformlyBoundedOn_of_locally_injective {ι : Type*} (G : ι → ℂ → ℂ)
    (hG : ∀ i, DifferentiableOn ℂ (G i) {w : ℂ | 0 < w.re})
    (hG1 : ∀ i, G i 1 = 1)
    (hnz : ∀ i, ∀ w : ℂ, 0 < w.re → G i w ≠ 0)
    (hinj : ∀ i, ∀ a : ℂ, InjOn (G i) (ball a 1 ∩ {w : ℂ | 0 < w.re})) :
    UniformlyBoundedOn G {w : ℂ | 0 < w.re} := by
  have hU : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const continuous_re
  have hex : ∀ i, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g {w : ℂ | 0 < w.re} ∧
      g 1 = 0 ∧ EqOn (fun w => Complex.exp (g w)) (G i) {w : ℂ | 0 < w.re} := by
    intro i
    exact exists_holomorphic_log_on_convex hU (convex_halfSpace_re_gt 0)
      (by simp) (hG i) (hnz i) (hG1 i)
  choose g hgd hg1 hgeq using hex
  intro K hK
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · exact ⟨∅, isCompact_empty, by simp [hKe]⟩
  obtain ⟨a, ha, hmin⟩ := hK.2.exists_isMinOn hKne continuous_re.continuousOn
  let δ : ℝ := min a.re 1
  have hδ : 0 < δ := lt_min (hK.1 ha) (by norm_num)
  have hδ1 : δ ≤ 1 := min_le_right _ _
  obtain ⟨M, hM⟩ := hK.2.isBounded.subset_closedBall (1 : ℂ)
  refine ⟨closedBall 0 (Real.exp ((256 * Real.pi / δ) * M)),
    isCompact_closedBall _ _, ?_⟩
  intro i w hw
  rw [mem_closedBall_zero_iff, ← hgeq i (hK.1 hw), Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have hlog := halfPlane_log_bound (hgd i) (hg1 i)
    (fun b u hu v hv huv => (hinj i b) hu hv (by
      simpa only [hgeq i hu.2, hgeq i hv.2] using huv))
    hδ hδ1 ((min_le_left a.re 1).trans (isMinOn_iff.mp hmin w hw))
  have hwM := hM hw
  rw [mem_closedBall, dist_eq_norm] at hwM
  exact (Complex.re_le_norm _).trans
    (hlog.trans (mul_le_mul_of_nonneg_left hwM (by positivity)))

lemma exists_locallyUniform_limit_of_uniformlyBoundedOn {ι : Type*} {l : Filter ι}
    [l.NeBot] {U : Set ℂ} (hU : IsOpen U) {G : ι → ℂ → ℂ}
    (hG : ∀ i, DifferentiableOn ℂ (G i) U) (hbound : UniformlyBoundedOn G U) :
    ∃ (L : Ultrafilter ι) (g : ℂ → ℂ), (L : Filter ι) ≤ l ∧
      DifferentiableOn ℂ g U ∧ TendstoLocallyUniformlyOn G g L U := by
  classical
  choose! Q hQc hQ using hbound
  let F : ι → 𝓒 U := G
  have hFn : ∀ i, F i ∈ 𝓑 U Q := fun i => ⟨hG i, fun K hK => hQ K hK i⟩
  let L := Ultrafilter.of l
  obtain ⟨g, hg, hLg⟩ := (isCompact_𝓑 hU hQc).ultrafilter_le_nhds (Ultrafilter.map F L)
    (by
      apply le_principal_iff.mpr
      change ∀ᶠ i in (L : Filter ι), F i ∈ 𝓑 U Q
      exact Eventually.of_forall hFn)
  exact ⟨L, g, Ultrafilter.of_le l, hg.1, (tendsto_𝓒_iff hU).mp hLg⟩

end Submission.Obl.attachment_periodic_access_height
