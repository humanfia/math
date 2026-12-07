import Submission.Port.RealIrreducible
import Mathlib

/-!
# Continuity of inverse coordinates from a Green-function barrier

A bounded family of inverse images can only accumulate on its prescribed
Green level. If that level remains above the critical threshold, every limit
stays inside the coordinate domain. Joint continuity and injectivity then
identify the limit. This criterion applies to dynamic rays of nearby escaping
parameters as soon as their Green and Böttcher coordinates have been constructed.
-/

open Set Filter Topology Metric

namespace Submission.Obl.attachment_periodic_access_height

theorem mapClusterPt_pair_of_tendsto {ι A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] {l : Filter ι}
    {a : ι → A} {b : ι → B} {a₀ : A} {b₀ : B}
    (ha : Tendsto a l (𝓝 a₀)) (hb : MapClusterPt b₀ l b) :
    MapClusterPt (a₀, b₀) l (fun i => (a i, b i)) := by
  rw [((𝓝 a₀).basis_sets.prod_nhds (𝓝 b₀).basis_sets).mapClusterPt_iff_frequently]
  rintro ⟨U, V⟩ ⟨hU, hV⟩
  exact ((hb.frequently hV).and_eventually (ha hU)).mono fun _ h => ⟨h.2, h.1⟩

/-- Compactness and a strict Green-level margin turn forward-coordinate
continuity into convergence of the inverse coordinates. -/
theorem inverse_tendsto_of_green {ι : Type*} {l : Filter ι}
    {G : ℂ × ℂ → ℝ} {F : ℂ × ℂ → ℂ} {τ : ℂ → ℝ}
    (hG : Continuous G) (hτ : Continuous τ)
    (hF : ContinuousOn F {p : ℂ × ℂ | τ p.1 < G p})
    (hinj : ∀ c : ℂ, InjOn (fun z => F (c, z)) {z | τ c < G (c, z)})
    {c x w : ι → ℂ} {e : ι → ℝ} {c₀ x₀ w₀ : ℂ} {e₀ : ℝ}
    (hc : Tendsto c l (𝓝 c₀)) (hw : Tendsto w l (𝓝 w₀))
    (he : Tendsto e l (𝓝 e₀)) (hmargin : τ c₀ < e₀)
    (henergy : ∀ᶠ i in l, G (c i, x i) = e i)
    (hforward : ∀ᶠ i in l, F (c i, x i) = w i)
    (hbounded : ∃ C : ℝ, ∀ᶠ i in l, ‖x i‖ ≤ C)
    (hx₀ : τ c₀ < G (c₀, x₀)) (hfx₀ : F (c₀, x₀) = w₀) :
    Tendsto x l (𝓝 x₀) := by
  obtain ⟨C, hC⟩ := hbounded
  apply (isCompact_closedBall (0 : ℂ) C).tendsto_nhds_of_unique_mapClusterPt
    (hC.mono fun i hi => by simpa only [mem_closedBall, dist_zero_right] using hi)
  intro y _ hy
  have hpair := mapClusterPt_pair_of_tendsto hc hy
  have hGy := hpair.continuousAt_comp hG.continuousAt
  have hGlim : Tendsto (fun i => G (c i, x i)) l (𝓝 e₀) :=
    he.congr' (henergy.mono fun _ h => h.symm)
  have hGyEq : G (c₀, y) = e₀ := eq_of_nhds_neBot (hGy.clusterPt.mono hGlim)
  have hyU : τ c₀ < G (c₀, y) := hGyEq.symm ▸ hmargin
  have hopen : IsOpen {p : ℂ × ℂ | τ p.1 < G p} :=
    isOpen_lt (hτ.comp continuous_fst) hG
  have hFy := hpair.continuousAt_comp ((hF (c₀, y) hyU).continuousAt (hopen.mem_nhds hyU))
  have hFlim : Tendsto (fun i => F (c i, x i)) l (𝓝 w₀) :=
    hw.congr' (hforward.mono fun _ h => h.symm)
  have hFyEq : F (c₀, y) = w₀ := eq_of_nhds_neBot (hFy.clusterPt.mono hFlim)
  exact hinj c₀ hyU hx₀ (hFyEq.trans hfx₀.symm)

/-- A uniform exterior normalization bound gives a uniform bound on inverse
images of a bounded set, even as the parameter varies. -/
theorem family_symm_bounded {A : Type*} (b : A → OpenPartialHomeomorph ℂ ℂ)
    {V : Set A} {R X : ℝ}
    (hnorm : ∀ c ∈ V, ∀ z : ℂ, R < ‖z‖ → ‖b c z / z - 1‖ < 1 / 2) :
    ∀ c ∈ V, ∀ w ∈ (b c).target, ‖w‖ ≤ X →
      ‖(b c).symm w‖ ≤ max (max R (2 * X)) 1 := by
  intro c hc w hw hwX
  let z := (b c).symm w
  by_contra hbig
  push Not at hbig
  have hzR : R < ‖z‖ := (le_max_left R _).trans (le_max_left _ _) |>.trans_lt hbig
  have hzX : 2 * X < ‖z‖ := (le_max_right R _).trans (le_max_left _ _) |>.trans_lt hbig
  have hz1 : 1 < ‖z‖ := (le_max_right _ _).trans_lt hbig
  have hzpos : 0 < ‖z‖ := zero_lt_one.trans hz1
  have hrel := hnorm c hc z hzR
  have hright : b c z = w := (b c).right_inv hw
  rw [hright] at hrel
  have hbound : 1 / 2 < ‖w / z‖ := by
    have hh := norm_sub_norm_le (1 : ℂ) (1 - w / z)
    rw [sub_sub_cancel, norm_one, norm_sub_rev] at hh
    linarith
  rw [norm_div, lt_div_iff₀ hzpos] at hbound
  linarith

/-- Joint continuity of the forward coordinates and Green functions implies
joint continuity of the inverse family on its varying target domains. The
boundedness hypothesis is local in both the parameter and the target point. -/
theorem inverse_family_continuousOn (b : ℂ → OpenPartialHomeomorph ℂ ℂ)
    {G : ℂ × ℂ → ℝ} {τ : ℂ → ℝ}
    (hG : Continuous G) (hτ : Continuous τ)
    (hsource : ∀ c, (b c).source = {z | τ c < G (c, z)})
    (hF : ContinuousOn (fun p : ℂ × ℂ => b p.1 p.2) {p | τ p.1 < G p})
    (henergy : ∀ c, ∀ z ∈ (b c).source, G (c, z) = Real.log ‖b c z‖)
    (htarget0 : ∀ c, ∀ w ∈ (b c).target, w ≠ 0)
    (hbound : ∀ p : ℂ × ℂ, p.2 ∈ (b p.1).target →
      ∃ C : ℝ, ∀ᶠ q in 𝓝[{p : ℂ × ℂ | p.2 ∈ (b p.1).target}] p,
        ‖(b q.1).symm q.2‖ ≤ C) :
    ContinuousOn (fun p : ℂ × ℂ => (b p.1).symm p.2)
      {p | p.2 ∈ (b p.1).target} := by
  intro p hp
  have hxp : (b p.1).symm p.2 ∈ (b p.1).source := (b p.1).map_target hp
  have hGxp : G (p.1, (b p.1).symm p.2) = Real.log ‖p.2‖ := by
    rw [henergy _ _ hxp, (b p.1).right_inv hp]
  have hxp' : τ p.1 < G (p.1, (b p.1).symm p.2) := by
    simpa only [hsource, mem_ofPred_eq] using hxp
  apply inverse_tendsto_of_green hG hτ hF
    (fun c => (hsource c) ▸ (b c).injOn)
    (continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (e := fun q : ℂ × ℂ => Real.log ‖q.2‖)
    (e₀ := Real.log ‖p.2‖)
  · exact (continuous_snd.continuousAt.norm.log (norm_ne_zero_iff.mpr (htarget0 _ _ hp))).tendsto
      |>.mono_left nhdsWithin_le_nhds
  · rwa [← hGxp]
  · filter_upwards [self_mem_nhdsWithin] with q hq
    rw [henergy _ _ ((b q.1).map_target hq), (b q.1).right_inv hq]
  · filter_upwards [self_mem_nhdsWithin] with q hq
    exact (b q.1).right_inv hq
  · exact hbound p hp
  · exact hxp'
  · exact (b p.1).right_inv hp

/-- Locally uniform normalization at infinity supplies the boundedness
condition in `inverse_family_continuousOn`. -/
theorem inverse_family_continuousOn_of_normalization
    (b : ℂ → OpenPartialHomeomorph ℂ ℂ) {G : ℂ × ℂ → ℝ} {τ : ℂ → ℝ}
    (hG : Continuous G) (hτ : Continuous τ)
    (hsource : ∀ c, (b c).source = {z | τ c < G (c, z)})
    (hF : ContinuousOn (fun p : ℂ × ℂ => b p.1 p.2) {p | τ p.1 < G p})
    (henergy : ∀ c, ∀ z ∈ (b c).source, G (c, z) = Real.log ‖b c z‖)
    (htarget0 : ∀ c, ∀ w ∈ (b c).target, w ≠ 0)
    (hnorm : ∀ c₀ : ℂ, ∃ V ∈ 𝓝 c₀, ∃ R : ℝ,
      ∀ c ∈ V, ∀ z : ℂ, R < ‖z‖ → ‖b c z / z - 1‖ < 1 / 2) :
    ContinuousOn (fun p : ℂ × ℂ => (b p.1).symm p.2)
      {p | p.2 ∈ (b p.1).target} := by
  apply inverse_family_continuousOn b hG hτ hsource hF henergy htarget0
  intro p _
  obtain ⟨V, hV, R, hR⟩ := hnorm p.1
  refine ⟨max (max R (2 * (‖p.2‖ + 1))) 1, ?_⟩
  have hc : ∀ᶠ q : ℂ × ℂ in 𝓝 p, q.1 ∈ V := continuous_fst.continuousAt hV
  have hw : ∀ᶠ q : ℂ × ℂ in 𝓝 p, ‖q.2‖ < ‖p.2‖ + 1 :=
    continuous_snd.continuousAt.norm (gt_mem_nhds (by linarith : ‖p.2‖ < ‖p.2‖ + 1))
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hc, nhdsWithin_le_nhds hw]
    with q hq hcq hwq
  exact family_symm_bounded b hR q.1 hcq q.2 hq hwq.le

end Submission.Obl.attachment_periodic_access_height
