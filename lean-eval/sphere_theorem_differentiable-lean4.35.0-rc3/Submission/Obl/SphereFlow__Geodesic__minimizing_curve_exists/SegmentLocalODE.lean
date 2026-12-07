import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.NormalSegmentWindow
import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.NormalTangencyAt
import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.RealSegmentAux

open Set Filter
open scoped ContDiff Topology

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
namespace CoordinateSpray

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

/-- A continuous minimizing segment locally solves a smooth autonomous equation of unit
metric speed. The statement includes one-sided endpoint derivatives. -/
theorem segment_locally_solves_smooth_ode
    (g : E → E →L[ℝ] E →L[ℝ] ℝ) (Γ : E → E →L[ℝ] E →L[ℝ] E)
    {U : Set E} (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    (hΓ : ContDiffOn ℝ ∞ Γ U)
    (hsymm : ∀ z ∈ U, ∀ a b, g z a b = g z b a)
    (hpos : ∀ z ∈ U, ∀ v : E, v ≠ 0 → 0 < g z v v)
    (hΓsymm : ∀ z ∈ U, ∀ a b, Γ z a b = Γ z b a)
    (hcompat : ∀ z ∈ U, ∀ a b c,
      fderiv ℝ g z a b c = g z (Γ z a b) c + g z b (Γ z a c))
    {γ : ℝ → E} {L t₀ : ℝ} (H : CoordinateLength.IsSegment g U γ L)
    (hL : 0 < L) (ht₀ : t₀ ∈ Icc 0 L) :
    ∃ δ > 0, ∃ V : Set E, IsOpen V ∧ V ⊆ U ∧ γ t₀ ∈ V ∧
      ∃ f : E → E, ContDiffOn ℝ ∞ f V ∧
        ∀ t ∈ Icc 0 L, |t - t₀| < δ → γ t ∈ V ∧
          HasDerivWithinAt γ (f (γ t)) (Icc 0 L) t ∧ g (γ t) (f (γ t)) (f (γ t)) = 1 := by
  obtain ⟨ε, hε, hwindow⟩ :=
    exists_segment_normal_window g Γ hU hg hΓ hsymm hpos hΓsymm hcompat H ht₀
  obtain ⟨s, hs, hst, hsε⟩ := exists_nearby_interval_point hL ht₀ hε
  obtain ⟨Q, hQ⟩ := hwindow s hs hsε
  obtain ⟨η, hη, a, ha, hlinear⟩ := exists_signed_distance_neighborhood hst.symm
  let δ := min ε η
  have hδ : 0 < δ := lt_min hε hη
  let V := Q.chart.target \ {γ s}
  let f : E → E := fun z => a • Q.unitRadial z
  have hVopen : IsOpen V := Q.chart.open_target.sdiff isClosed_singleton
  have hVU : V ⊆ U := sdiff_subset.trans Q.target_subset
  have hmem (t : ℝ) (ht : t ∈ Icc 0 L) (htδ : |t - t₀| < δ) : γ t ∈ V := by
    refine ⟨(hQ t ht (htδ.trans_le (min_le_left _ _))).1, ?_⟩
    intro heq
    exact (hlinear t (htδ.trans_le (min_le_right _ _))).1 (H.injectiveOn ht hs heq)
  have hqU := H.mem_domain hs
  refine ⟨δ, hδ, V, hVopen, hVU, hmem t₀ ht₀ (by simpa using hδ), f,
    contDiffOn_const.smul (Q.unitRadial_smooth (hpos (γ s) hqU)), ?_⟩
  intro t ht htδ
  have htV := hmem t ht htδ
  have htε : |t - t₀| < ε := htδ.trans_le (min_le_left _ _)
  obtain ⟨P, hP⟩ := hwindow t ht htε
  have hgd (z : E) (hz : z ∈ U) : DifferentiableAt ℝ g z :=
    (hg.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hJopen : IsOpen {r : ℝ | |r - t₀| < δ} :=
    isOpen_lt (continuous_id.sub continuous_const).abs continuous_const
  have hJevent : ∀ᶠ r in 𝓝 t, |r - t₀| < δ := hJopen.mem_nhds htδ
  have hnear : ∀ᶠ r in 𝓝[Icc (0 : ℝ) L] t, r ∈ Icc 0 L ∧ |r - t₀| < δ :=
    (show ∀ᶠ r in 𝓝[Icc (0 : ℝ) L] t, r ∈ Icc 0 L from self_mem_nhdsWithin).and
      (hJevent.filter_mono nhdsWithin_le_nhds)
  refine ⟨htV, ?_, ?_⟩
  · apply hasDerivWithinAt_of_normal_radii_at hgd hcompat hsymm hpos
      (H.continuous t ht) P Q htV.1 htV.2 ha
    · filter_upwards [hnear] with r hr
      exact (hP r hr.1 (hr.2.trans_le (min_le_left _ _))).1
    · filter_upwards [hnear] with r hr
      exact (hP r hr.1 (hr.2.trans_le (min_le_left _ _))).2
    · filter_upwards [hnear] with r hr
      rw [(hQ r hr.1 (hr.2.trans_le (min_le_left _ _))).2, (hQ t ht htε).2,
        (hlinear r (hr.2.trans_le (min_le_right _ _))).2,
        (hlinear t (htδ.trans_le (min_le_right _ _))).2]
      ring
  · simp only [f, map_smul, smul_apply, smul_eq_mul]
    rw [Q.unitRadial_energy hgd hcompat (hpos (γ s) hqU) htV.1 htV.2]
    simpa only [mul_one, pow_two] using ha

end CoordinateSpray
end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
