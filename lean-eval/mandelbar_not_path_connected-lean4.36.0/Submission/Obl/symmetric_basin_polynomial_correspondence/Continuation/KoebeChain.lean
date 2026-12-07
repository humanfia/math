import Submission.Port.RealIrreducible
import Mathlib
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.DiskGrowth
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.SurfaceMontel

-- v4.36 port: noncomputable section
noncomputable section


/-!
# Local uniform bounds for normalized univalent maps on a Riemann surface

On a connected Riemann surface with a marked point `a`, the maps which are holomorphic and
injective near a compact set `C`, vanish at `a` and have derivative `1` at `a` in the chart at
`a`, are uniformly bounded on any given compact set `K`, for a suitable compact `C`.

The bound is propagated over the surface by a clopen argument: near a point `y` where the family
is bounded, Cauchy's estimate bounds the derivative at `y`, and Koebe's growth estimate for
class `S` (`classS_growth_bound`) bounds the family on a chart disk around any nearby point.
-/

open Set Filter Topology Metric Rado

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

/-- **Koebe growth** for a univalent function on a disk. -/
theorem univalent_growth_bound {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (ball c R)) (hi : InjOn f (ball c R)) {r : ℝ} (hr : 0 ≤ r)
    (hr1 : r < 1) {z : ℂ} (hz : ‖z - c‖ ≤ r * R) :
    ‖f z - f c‖ ≤ R * ‖deriv f c‖ * (Real.exp (80 * r / (1 - r)) * r) := by
  have hS := diskNormalize_mem_classS hR hf hi
  have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  set w : ℂ := (z - c) / (R : ℂ) with hwdef
  have hw : ‖w‖ ≤ r := by
    rw [hwdef, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, div_le_iff₀ hR]
    exact hz
  have hb := classS_growth_bound hS hr hr1 hw
  have hz' : diskAffine c R w = z := by
    simp only [diskAffine, hwdef]
    field_simp
    ring
  have hfc : deriv f c ≠ 0 :=
    deriv_ne_zero_of_inj isOpen_ball hf.differentiableOn hi (mem_ball_self hR)
  have heq : f z - f c = ((R : ℂ) * deriv f c) * diskNormalize f c R w := by
    simp only [diskNormalize, hz']
    field_simp
  rw [heq, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X]

/-- `G` is holomorphic and injective near `C`, and normalized at `a`. -/
def IsNormUnivalentNear (a : X) (C : Set X) (G : X → ℂ) : Prop :=
  (∃ V, IsOpen V ∧ C ⊆ V ∧ HolomorphicOn G V ∧ InjOn G V) ∧ G a = 0 ∧
    deriv (G ∘ (chartAt ℂ a).symm) (chartAt ℂ a a) = 1

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem IsNormUnivalentNear.mono {a : X} {C C' : Set X} {G : X → ℂ}
    (h : IsNormUnivalentNear a C' G) (hC : C ⊆ C') : IsNormUnivalentNear a C G := by
  obtain ⟨⟨V, hVo, hCV, hGV, hGi⟩, h0, h1⟩ := h
  exact ⟨⟨V, hVo, hC.trans hCV, hGV, hGi⟩, h0, h1⟩

/-- The chart representative of a holomorphic injective map on a chart disk. -/
theorem chart_rep_univalent {G : X → ℂ} {V : Set X} (hG : HolomorphicOn G V) (hi : InjOn G V)
    {x : X} {c : ℂ} {R : ℝ} (hRt : ball c R ⊆ (chartAt ℂ x).target)
    (hRV : (chartAt ℂ x).symm '' ball c R ⊆ V) :
    AnalyticOnNhd ℂ (G ∘ (chartAt ℂ x).symm) (ball c R) ∧
      InjOn (G ∘ (chartAt ℂ x).symm) (ball c R) := by
  refine ⟨fun z hz ↦ ?_, fun z hz z' hz' h ↦ ?_⟩
  · have hzt := hRt hz
    have hmem : (chartAt ℂ x).symm z ∈ V ∩ (chartAt ℂ x).source :=
      ⟨hRV ⟨z, hz, rfl⟩, (chartAt ℂ x).map_target hzt⟩
    have := hG.analyticAt_comp_symm (chartAt_mem_riemannAtlas x) hmem
    rwa [(chartAt ℂ x).right_inv hzt] at this
  · have h1 := hi (hRV ⟨z, hz, rfl⟩) (hRV ⟨z', hz', rfl⟩) h
    rw [← (chartAt ℂ x).right_inv (hRt hz), ← (chartAt ℂ x).right_inv (hRt hz'), h1]

/-- **Local uniform bound** for normalized univalent maps. -/
theorem exists_bound_normUnivalent [ConnectedSpace X] (a : X) {K : Set X} (hK : IsCompact K) :
    ∃ C : Set X, IsCompact C ∧ ∃ M : ℝ, ∀ G, IsNormUnivalentNear a C G → ∀ x ∈ K, ‖G x‖ ≤ M := by
  set Q : X → Prop := fun x ↦ ∃ W ∈ 𝓝 x, ∃ C : Set X, IsCompact C ∧ ∃ M : ℝ,
    ∀ G, IsNormUnivalentNear a C G → ∀ y ∈ W, ‖G y‖ ≤ M with hQdef
  -- the bound near `a`
  have hQa : Q a := by
    set e := chartAt ℂ a with he
    have hae : a ∈ e.source := mem_chart_source ℂ a
    obtain ⟨R, hR, hRt⟩ := exists_chart_radius' e hae
    have hbt : ball (e a) R ⊆ e.target := ball_subset_closedBall.trans hRt
    refine ⟨e.symm '' ball (e a) (R / 2), ?_, e.symm '' closedBall (e a) R,
      (isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono hRt),
      R * Real.exp 80 / 2, ?_⟩
    · have hopen : IsOpen (e.symm '' ball (e a) (R / 2)) :=
        e.symm.isOpen_image_of_subset_source isOpen_ball
          ((ball_subset_ball (by linarith)).trans hbt)
      exact hopen.mem_nhds ⟨e a, mem_ball_self (by positivity), e.left_inv hae⟩
    · rintro G ⟨⟨V, hVo, hCV, hGV, hGi⟩, h0, h1⟩ _ ⟨z, hz, rfl⟩
      obtain ⟨hfa, hfi⟩ := chart_rep_univalent hGV hGi hbt
        ((image_mono ball_subset_closedBall).trans hCV)
      have hz' : ‖z - e a‖ ≤ (1 / 2) * R := by
        rw [mem_ball, dist_eq_norm] at hz; linarith
      have := univalent_growth_bound hR hfa hfi (by norm_num) (by norm_num) hz'
      rw [show deriv (G ∘ e.symm) (e a) = 1 from h1, norm_one, mul_one] at this
      change ‖G (e.symm z) - G (e.symm (e a))‖ ≤ _ at this
      rw [e.left_inv hae, show G a = 0 from h0, sub_zero] at this
      calc ‖G (e.symm z)‖ ≤ R * (Real.exp (80 * (1 / 2) / (1 - 1 / 2)) * (1 / 2)) := this
        _ = R * Real.exp 80 / 2 := by norm_num; ring
  -- openness
  have hopen : IsOpen {x | Q x} := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨W, hW, C, hC, M, hM⟩
    filter_upwards [eventually_mem_nhds_iff.mpr hW] with y hy
    exact ⟨W, hy, C, hC, M, hM⟩
  -- closedness
  have hclosed : IsClosed {x | Q x} := by
    rw [← closure_subset_iff_isClosed]
    intro x hx
    set e := chartAt ℂ x with he
    have hxe : x ∈ e.source := mem_chart_source ℂ x
    obtain ⟨R, hR, hRt⟩ := exists_chart_radius' e hxe
    have hbt : ball (e x) R ⊆ e.target := ball_subset_closedBall.trans hRt
    have hN : e.source ∩ e ⁻¹' ball (e x) (R / 4) ∈ 𝓝 x :=
      (e.continuousOn.isOpen_inter_preimage e.open_source isOpen_ball).mem_nhds
        ⟨hxe, mem_ball_self (by positivity)⟩
    obtain ⟨y, ⟨hys, hyb⟩, W, hW, C₀, hC₀, M₀, hM₀⟩ := mem_closure_iff_nhds.mp hx _ hN
    rw [mem_preimage, mem_ball, dist_eq_norm] at hyb
    -- a small circle around `e y` inside `W`
    have hW' : e.target ∩ e.symm ⁻¹' W ∈ 𝓝 (e y) := by
      have hc : ContinuousAt e.symm (e y) := e.continuousAt_symm (e.map_source hys)
      have : e.symm ⁻¹' W ∈ 𝓝 (e y) := hc.preimage_mem_nhds (by rwa [e.left_inv hys])
      exact Filter.inter_mem (e.open_target.mem_nhds (e.map_source hys)) this
    obtain ⟨ρ₀, hρ₀, hρball⟩ := Metric.mem_nhds_iff.mp hW'
    set ρ := min (ρ₀ / 2) (R / 4) with hρdef
    have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
    have hρR : ρ ≤ R / 4 := min_le_right _ _
    have hcbρ : closedBall (e y) ρ ⊆ ball (e y) ρ₀ :=
      closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (by linarith))
    have hyb' : ball (e y) (3 * R / 4) ⊆ ball (e x) R := by
      intro z hz
      rw [mem_ball, dist_eq_norm] at hz ⊢
      calc ‖z - e x‖ = ‖(z - e y) + (e y - e x)‖ := by ring_nf
        _ ≤ ‖z - e y‖ + ‖e y - e x‖ := norm_add_le _ _
        _ < R := by linarith
    have hyW : y ∈ W := mem_of_mem_nhds hW
    refine ⟨e.symm '' ball (e x) (R / 4), ?_, C₀ ∪ e.symm '' closedBall (e x) R,
      hC₀.union ((isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono hRt)),
      M₀ + 3 * R / 4 * (M₀ / ρ) * (Real.exp (80 * (2 / 3) / (1 - 2 / 3)) * (2 / 3)), ?_⟩
    · have hopen' : IsOpen (e.symm '' ball (e x) (R / 4)) :=
        e.symm.isOpen_image_of_subset_source isOpen_ball
          ((ball_subset_ball (by linarith)).trans hbt)
      exact hopen'.mem_nhds ⟨e x, mem_ball_self (by positivity), e.left_inv hxe⟩
    · rintro G hG _ ⟨z, hz, rfl⟩
      have hG₀ := hM₀ G (hG.mono subset_union_left)
      obtain ⟨⟨V, hVo, hCV, hGV, hGi⟩, -, -⟩ := hG
      obtain ⟨hfa, hfi⟩ := chart_rep_univalent hGV hGi hbt
        ((image_mono ball_subset_closedBall).trans (subset_union_right.trans hCV))
      -- Cauchy estimate at `e y`
      have hdiff : DifferentiableOn ℂ (G ∘ e.symm) (ball (e x) R) := hfa.differentiableOn
      have hcb : closedBall (e y) ρ ⊆ ball (e x) R := by
        intro w hw
        rw [mem_closedBall, dist_eq_norm] at hw
        rw [mem_ball, dist_eq_norm]
        calc ‖w - e x‖ = ‖(w - e y) + (e y - e x)‖ := by ring_nf
          _ ≤ ‖w - e y‖ + ‖e y - e x‖ := norm_add_le _ _
          _ < R := by linarith
      have hderiv : ‖deriv (G ∘ e.symm) (e y)‖ ≤ M₀ / ρ := by
        refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ
          (hdiff.diffContOnCl_ball hcb) fun w hw ↦ ?_
        have hw' := hρball (hcbρ (sphere_subset_closedBall hw))
        exact hG₀ _ hw'.2
      -- Koebe growth from `e y`
      have hfa' : AnalyticOnNhd ℂ (G ∘ e.symm) (ball (e y) (3 * R / 4)) := hfa.mono hyb'
      have hfi' : InjOn (G ∘ e.symm) (ball (e y) (3 * R / 4)) := hfi.mono hyb'
      have hz' : ‖z - e y‖ ≤ 2 / 3 * (3 * R / 4) := by
        rw [mem_ball, dist_eq_norm] at hz
        have : ‖z - e y‖ ≤ ‖z - e x‖ + ‖e y - e x‖ := by
          calc ‖z - e y‖ = ‖(z - e x) - (e y - e x)‖ := by ring_nf
            _ ≤ ‖z - e x‖ + ‖e y - e x‖ := norm_sub_le _ _
        linarith
      have hgrowth := univalent_growth_bound (by positivity) hfa' hfi' (by norm_num)
        (by norm_num) hz'
      have hGy : ‖(G ∘ e.symm) (e y)‖ ≤ M₀ := by
        simp only [Function.comp_apply, e.left_inv hys]; exact hG₀ y hyW
      have hexp : 0 ≤ Real.exp (80 * (2 / 3) / (1 - 2 / 3)) * (2 / 3) := by positivity
      calc ‖G (e.symm z)‖ = ‖(G ∘ e.symm) z‖ := rfl
        _ ≤ ‖(G ∘ e.symm) (e y)‖ + ‖(G ∘ e.symm) z - (G ∘ e.symm) (e y)‖ := by
          have := norm_add_le ((G ∘ e.symm) (e y)) ((G ∘ e.symm) z - (G ∘ e.symm) (e y))
          rwa [add_sub_cancel] at this
        _ ≤ M₀ + 3 * R / 4 * (M₀ / ρ) * (Real.exp (80 * (2 / 3) / (1 - 2 / 3)) * (2 / 3)) := by
          gcongr
          exact hgrowth.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hderiv (by positivity)) hexp)
  -- conclusion
  have huniv : {x | Q x} = univ :=
    (IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨a, hQa⟩)
  have hQ : ∀ x, Q x := fun x ↦ by
    have : x ∈ {x | Q x} := huniv ▸ mem_univ x
    exact this
  choose W hW C hC M hM using hQ
  obtain ⟨t, -, hKt⟩ := hK.elim_nhds_subcover W fun x _ ↦ hW x
  refine ⟨⋃ x ∈ t, C x, t.isCompact_biUnion fun x _ ↦ hC x, ∑ x ∈ t, max (M x) 0, ?_⟩
  intro G hG y hy
  obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.mp (hKt hy)
  have h1 := hM x G (hG.mono (subset_biUnion_of_mem hxt)) y hyx
  calc ‖G y‖ ≤ max (M x) 0 := h1.trans (le_max_left _ _)
    _ ≤ ∑ x ∈ t, max (M x) 0 :=
      Finset.single_le_sum (f := fun x ↦ max (M x) 0) (fun _ _ ↦ le_max_right _ _) hxt

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
