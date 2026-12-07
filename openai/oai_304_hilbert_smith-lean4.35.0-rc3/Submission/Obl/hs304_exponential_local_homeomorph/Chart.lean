import Submission.Obl.hs304_exponential_local_homeomorph.Lower

namespace Submission.Obl.hs304_exponential_local_homeomorph

open Filter Topology Metric Set

variable {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]

/-- An injective compact restriction with a neighborhood in its interior image gives a chart. -/
theorem chart_of_image_mem_nhds (f : E → G) (hf : Continuous f) (hfzero : f 0 = 1)
    {r : ℝ} (hr : 0 < r) (hinj : InjOn f (closedBall 0 r))
    (himage : f '' ball 0 r ∈ nhds (1 : G)) :
    ∃ e : OpenPartialHomeomorph E G,
      0 ∈ e.source ∧ ∀ v ∈ e.source, e v = f v := by
  classical
  obtain ⟨U, hUsub, hUopen, hUone⟩ := mem_nhds_iff.mp himage
  let S : Set E := ball 0 r ∩ f ⁻¹' U
  have hSopen : IsOpen S := isOpen_ball.inter (hUopen.preimage hf)
  have hSzero : (0 : E) ∈ S := ⟨by simpa using hr, by simpa [hfzero] using hUone⟩
  have hbij : BijOn f S U := by
    refine ⟨fun v hv => hv.2, hinj.mono (fun v hv => ball_subset_closedBall hv.1), ?_⟩
    intro y hy
    obtain ⟨v, hv, heq⟩ := hUsub hy
    exact ⟨v, ⟨hv, by change f v ∈ U; rwa [heq]⟩, heq⟩
  let p : PartialEquiv E G := hbij.toPartialEquiv f S U
  let K : Set E := closedBall 0 r
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 r)
  let F : K → G := fun v => f v
  have hF : Topology.IsEmbedding F :=
    ((hf.comp continuous_subtype_val).isClosedEmbedding
      (fun v w h => Subtype.ext (hinj v.property w.property h))).isEmbedding
  have hinv : ContinuousOn p.symm p.target := by
    rw [continuousOn_iff_continuous_domRestrict]
    let g : U → K := fun y =>
      ⟨p.symm y, ball_subset_closedBall (p.map_target y.property).1⟩
    have hfg : F ∘ g = (Subtype.val : U → G) := by
      funext y
      exact p.right_inv y.property
    have hg : Continuous g := hF.continuous_iff.mpr (hfg ▸ continuous_subtype_val)
    exact continuous_subtype_val.comp hg
  refine ⟨{
    toPartialEquiv := p
    continuousOn_toFun := hf.continuousOn
    continuousOn_invFun := hinv
    open_source := hSopen
    open_target := hUopen
  }, hSzero, fun _ _ => rfl⟩

variable [NormedSpace ℝ E]

/-- The topological conclusion follows once every small exponential image is a neighborhood. -/
theorem local_chart_of_surjectivity {l : GroupNorm G} {γ : E → ℝ → G}
    (hγ : CurveData γ) {a ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (hlower : ∀ v w : E, ‖v‖ < ρ → ‖w‖ < ρ →
      a * ‖v - w‖ ≤ l ((γ v 1)⁻¹ * γ w 1))
    (hsurj : (fun v => γ v 1) '' ball 0 (ρ / 2) ∈ nhds (1 : G)) :
    ∃ (e : OpenPartialHomeomorph E G) (r : ℝ),
      0 ∈ e.source ∧ (∀ v ∈ e.source, e v = γ v 1) ∧ 0 < r ∧
        ball 0 r ⊆ e.source ∧
          ∀ v w : E, ‖v‖ < r → ‖w‖ < r → a * ‖v - w‖ ≤ l ((γ v 1)⁻¹ * γ w 1) := by
  have hcont : Continuous (fun v : E => γ v 1) :=
    hγ.continuous.comp (continuous_id.prodMk continuous_const)
  have hinj : InjOn (fun v : E => γ v 1) (closedBall 0 (ρ / 2)) := by
    intro v hv w hw heq
    have hv' : ‖v‖ < ρ := lt_of_le_of_lt (by simpa using hv) (by linarith)
    have hw' : ‖w‖ < ρ := lt_of_le_of_lt (by simpa using hw) (by linarith)
    have hb := hlower v w hv' hw'
    change γ v 1 = γ w 1 at heq
    rw [heq, inv_mul_cancel, map_one_eq_zero] at hb
    have : ‖v - w‖ = 0 := by nlinarith [norm_nonneg (v - w)]
    exact sub_eq_zero.mp (norm_eq_zero.mp this)
  obtain ⟨e, hzero, heq⟩ := chart_of_image_mem_nhds (fun v : E => γ v 1)
    hcont (hγ.zero_curve 1) (half_pos hρ) hinj hsurj
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (e.open_source.mem_nhds hzero)
  refine ⟨e, min r ρ, hzero, heq, lt_min hr hρ, ?_, ?_⟩
  · exact (ball_subset_ball (min_le_left _ _)).trans hball
  · intro v w hv hw
    exact hlower v w (lt_of_lt_of_le hv (min_le_right _ _))
      (lt_of_lt_of_le hw (min_le_right _ _))

end Submission.Obl.hs304_exponential_local_homeomorph
