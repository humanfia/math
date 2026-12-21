import Submission.Obl.k4_balanced_native_packet_transport.OriginalProjectedCaps
import Submission.Obl.k4_balanced_native_packet_transport.Availability

namespace Submission.Obl.k4_balanced_native_packet_transport

open MeasureTheory Set
open Submission.Obl.k4_finite_width_output_exclusion
noncomputable section

def positiveDepthGrid (s ε : ℝ) : Finset ℝ :=
  @Finset.filter ℝ (fun u => 0 < u) (fun _ => Classical.propDecidable _)
    (UWE.coarseDepthGrid s ε)

theorem mem_positiveDepthGrid (s ε u : ℝ) :
    u ∈ positiveDepthGrid s ε ↔ u ∈ UWE.coarseDepthGrid s ε ∧ 0 < u :=
  @Finset.mem_filter ℝ (fun u => 0 < u) (fun _ => Classical.propDecidable _)
    (UWE.coarseDepthGrid s ε) u

def densityGood (problem : UWE.Problem) (S s U ε τ : ℝ)
    (k : ℕ) (w : Fin (problem.W k)) : Set Inc :=
  (UWE.densityPreparationBad problem S (UWE.coarseDepthGrid s ε)
    (positiveDepthGrid U ε) τ k w)ᶜ

theorem measurableSet_densityGood
    {problem : UWE.Problem} {S η s U ε τ : ℝ} (hp : problem.Valid S η)
    (hs : 0 ≤ s) (hsL : s ≤ problem.L) (hU : 0 ≤ U) (hUη : U ≤ η * problem.L)
    (hε : 0 < ε) (k : ℕ) (w : Fin (problem.W k)) :
    MeasurableSet (densityGood problem S s U ε τ k w) := by
  apply (hp.measurableSet_densityPreparationBad (UWE.coarseDepthGrid s ε)
    (positiveDepthGrid U ε) ?_ ?_ τ k w).compl
  · intro r hr
    have hh := UWE.coarseDepthGrid_bounds hs hε hr
    exact ⟨hh.1, hh.2.trans hsL⟩
  · intro u hu
    have hh := (mem_positiveDepthGrid U ε u).mp hu
    exact ⟨hh.2, (UWE.coarseDepthGrid_bounds hU hε hh.1).2.trans hUη⟩

/-- A single common original density mask completes all analytical caps.
Its geometry, priors, original readers and window references stay fixed. -/
theorem prepared_packet_analysis
    {problem : UWE.Problem} {S η : ℝ} (hp : problem.Valid S η)
    (k : ℕ) (p : PacketData (problem.W k))
    {M D : ℕ} {loss h χ d s m U ξ ε τ : ℝ}
    (hg : p.Geometry (problem.N k) (problem.K k) (problem.ω k) (problem.ν k)
      (problem.E k) (problem.P k) (problem.B k) M D loss h)
    (ha : p.ProvisionalAnalysis (problem.N k) χ d s m (S / 2) U
      (problem.ω k) (problem.ν k) (problem.P k) (problem.B k))
    (hc : p.CappingGeometry (problem.N k) loss U (problem.f 0) ξ (problem.ν k))
    (hs : 0 ≤ s) (hsL : s ≤ problem.L) (hU : 0 ≤ U) (hUη : U ≤ η * problem.L)
    (hε : 0 < ε) (hτ : 0 ≤ τ) (hloss : 0 ≤ loss)
    (hlossχ : loss ≤ χ / 48) (hconstant : 25600 ≤ problem.N k ^ (χ / 8))
    (hslack : χ / 4 + (3 * τ + (S + 1) * ε) + 2 * ξ ≤ χ)
    (hprofile : ∀ r, 0 ≤ r → r ≤ s → |problem.f r - problem.f 0 - d * r| ≤ ξ) :
    (p.restrictOriginal (densityGood problem S s U ε τ k)).Analysis
      (problem.N k) χ d s m (S / 2) U
      (problem.ω k) (problem.ν k) (problem.P k) (problem.B k) := by
  classical
  let Good := densityGood problem S s U ε τ k
  have hGood : ∀ w, MeasurableSet (Good w) :=
    measurableSet_densityGood hp hs hsL hU hUη hε k
  let ρ : Fin p.C → Measure Inc := fun a =>
    ((problem.ν k (p.γ a)).prod volume).restrict (Good (p.γ a) ∩ p.F a)
  have hρ (a : Fin p.C) : ρ a ≤ ((problem.ν k (p.γ a)).prod volume).restrict (p.F a) :=
    Measure.restrict_mono inter_subset_right le_rfl
  have hgood (a : Fin p.C) : ∀ᵐ z ∂ρ a,
      z ∉ UWE.densityPreparationBad problem S (UWE.coarseDepthGrid s ε)
        (positiveDepthGrid U ε) τ k (p.γ a) := by
    filter_upwards [ae_restrict_mem ((hGood _).inter ((hg.charts a).2.2.2.2.2.2.2.1))] with z hz
    exact hz.1
  have hpure (a : Fin p.C) (r : ℝ) (hr : r ∈ UWE.coarseDepthGrid s ε) :
      ∀ᵐ z ∂ρ a,
        problem.g k (p.γ a) r (UWE.obs (problem.B k (p.γ a)) (UWE.δ (problem.N k) r) z) ≤
          ENNReal.ofReal (problem.N k ^ (-problem.f r + τ)) := by
    filter_upwards [hgood a] with z hz
    exact (problem.pure_density_band_of_not_bad S _ _ τ k (p.γ a) z hz
      (Finset.mem_insert_of_mem hr)).2
  have hN₀ : 0 < problem.N k := by linarith [PacketCapBounds.valid_two_le_N hp k]
  have hang (a : Fin p.C) (u : ℝ) (hu : u ∈ UWE.coarseDepthGrid U ε) (hu₀ : 0 < u) :
      ∀ᵐ z ∂ρ a,
        problem.G k (p.γ a) u
            (UWE.obs (problem.B k (p.γ a)) (UWE.δ (problem.N k) problem.L) z,
              UWE.nativeAngularBin (UWE.δ (problem.N k) u) z) ≤
          ENNReal.ofReal (problem.N k ^ (-S * u + 2 * τ)) *
            problem.g k (p.γ a) problem.L
              (UWE.obs (problem.B k (p.γ a)) (UWE.δ (problem.N k) problem.L) z) := by
    filter_upwards [hgood a] with z hz
    exact problem.angular_ratio_of_not_bad S _ _ τ k (p.γ a) hN₀ z hz
      ((mem_positiveDepthGrid U ε u).mpr ⟨hu, hu₀⟩)
  have hprob : prob problem.N problem.K problem.L problem.d S η problem.W problem.ω
      problem.ν problem.E problem.P problem.B problem.f problem.g problem.G := hp
  obtain ⟨_, _, _, _, _, hν, _, _⟩ :=
    Submission.Obl.k4_quadratic_finite_greedy_cover.prob_basic problem.N problem.K problem.L
      problem.d S η problem.W problem.ω problem.ν problem.E problem.P problem.B
      problem.f problem.g problem.G hprob
  have hAfin (a : Fin p.C) : problem.ν k (p.γ a) (p.A a) ≠ ⊤ := by
    letI := hν k (p.γ a)
    exact measure_ne_top _ _
  have hpure_slack : χ / 4 + (τ + ε) + 2 * ξ ≤ χ := by
    have hm := mul_nonneg (PacketCapBounds.valid_S_pos hp).le hε.le
    nlinarith
  refine (ha.restrictOriginal Good).cap hN₀
    (fun a => (PacketCapBounds.valid_world hp k (p.γ a)).2)
    (hc.prior_ne_zero hg hN₀) hAfin hc.tangent_time ρ
    (ha.restrictOriginal_domination Good hGood) ?_ ?_
  · intro a r j E hr hrs hE
    exact original_projected_pure_cap hp k p hg hc hs hsL hε hloss hlossχ hconstant
      hpure_slack hprofile a (ρ a) (hρ a) (hpure a) r hr hrs j E hE
  · intro a θ j kk E hθ hθU hE
    exact original_projected_angular_cap hp k p hg hc hs hsL hU hUη hε hτ hloss
      hlossχ hconstant hslack hprofile a (ρ a) (hρ a) (hpure a) (hang a)
      s θ hs le_rfl hθ hθU j kk E hE

end
end Submission.Obl.k4_balanced_native_packet_transport
