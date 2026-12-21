/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/NativePacketBaseCap.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/NativePacketBaseCap.lean.
   Concrete original-law construction; no completion end theorem is used. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.PreparedDensitySource
import Submission.Obl.k4_clean_cover_graph_atlas.CleanCaps
import Submission.Obl.k4_balanced_native_packet_transport.UWE.NativeBaseCeiling

/-! Original native packet caps at fixed density-mask depths. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set MvPolynomial
open Submission.Obl.k4_clean_cover_graph_atlas
open scoped ENNReal

noncomputable section

abbrev basePoint := Submission.Obl.k4_clean_cover_graph_atlas.obsBase

section Native

variable {d : ProblemData} {S η : ℝ} (hd : d.Valid S η) {k : ℕ}
    {m Mp Dp : ℕ} {p : OriginalPath (d.W k)} {κ₁ δ₀ σp : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σp)

include hd hp in
/-- A submeasure of the weighted ORIGINAL world law, supported in one
actual native packet, has this exact-base cap. Only a fixed COARSER pure
density depth is needed. No selected-group prior is introduced and no
curvature loss occurs when the depth is coarsened. -/
theorem original_packet_base_cap (b : Fin p.C) (c : ENNReal)
    (ρ : Measure Incidence) (hρ : ρ ≤ c • d.incidenceMeasure k (p.world b))
    (hsupp : ∀ᵐ z ∂ρ,z ∈ p.counted b) {r₀ τ : ℝ}
    (hr₀ : 0 ≤ r₀) (hr₀L : r₀ ≤ d.L) (hrb : r₀ ≤ p.r (p.lev b))
    (hgood : ∀ᵐ z ∂ρ,d.g k (p.world b) r₀
      (observation (d.B k (p.world b)) (delta (d.N k) r₀) z) ≤
        ENNReal.ofReal (d.N k ^ (-d.f r₀ + τ))) :
    ρ.map basePoint ≤
      (c * ENNReal.ofReal (d.N k ^ (-d.f r₀ + τ)) *
        ENNReal.ofReal (16 * (1 + p.κ ^ 2))) • volume := by
  have hN1 : 1 ≤ d.N k := le_trans (by norm_num) (hd.1 k)
  have hδ : 0 < delta (d.N k) r₀ := by
    unfold delta Submission.Obl.k4_quadratic_finite_greedy_cover.δ
    positivity
  have hδle : delta (d.N k) (p.r (p.lev b)) ≤ delta (d.N k) r₀ :=
    delta_antitone hN1 hrb
  have hκ : 0 < p.κ := zero_lt_one.trans_le hp.one_le_slack
  obtain ⟨M,D,hdata⟩ := hd.2.2.2.2.2.2.2.2.1
  have hB : 0 < d.B k (p.world b) := ((hdata k).2.2.2.1 _).2.1
  obtain ⟨hg,hlaw⟩ := hd.2.2.2.2.2.2.2.2.2.1 k (p.world b) r₀ hr₀ hr₀L
  let O := observation (d.B k (p.world b)) (delta (d.N k) r₀)
  have hO : Measurable O := measurable_obs _ _
  change (d.incidenceMeasure k (p.world b)).map O =
    (volume.prod Measure.count).withDensity (d.g k (p.world b) r₀) at hlaw
  have hweighted : (c • d.incidenceMeasure k (p.world b)).map O =
      (volume.prod Measure.count).withDensity (fun o => c * d.g k (p.world b) r₀ o) := by
    rw [Measure.map_smul _ hO.aemeasurable,hlaw]
    simpa only [Pi.smul_def,smul_eq_mul] using
      (withDensity_smul (μ := volume.prod Measure.count) c hg).symm
  let V := polynomialBinSupport (p.test b) (p.κ * delta (d.N k) r₀)
    (d.B k (p.world b) / p.κ) (delta (d.N k) r₀ / d.B k (p.world b))
  have hV : MeasurableSet V := measurableSet_polynomialBinSupport _ _ _ _
  have hcount := count_candidate_support (p.test b) (hp.chart b).2.2.2.2.1 hδ hB hκ
  have hsource : ∀ᵐ z ∂ρ,O z ∈ V ∧
      c * d.g k (p.world b) r₀ (O z) ≤ c * ENNReal.ofReal (d.N k ^ (-d.f r₀ + τ)) := by
    filter_upwards [hsupp,hgood] with z hz hgz
    have hzs := hp.counted_support b z hz
    have hwhole := ((hp.chart b).2.2.2.2.2.2.2.2.2.1 z.1 hzs.2.1).2.2 z.2 hzs.2.2.1
    refine ⟨original_obs_mem_candidate_support (p.test b) hδ hB z ?_ hzs.2.2.2,
      mul_le_mul' le_rfl hgz⟩
    exact hwhole.2.1.trans (mul_le_mul_of_nonneg_left hδle hκ.le)
  have hcap := Submission.Obl.k4_balanced_native_packet_transport.UWE.base_ceiling_of_counted_observation
    (c • d.incidenceMeasure k (p.world b)) ρ hρ volume O hO
    (fun o => c * d.g k (p.world b) r₀ o) (hg.const_mul c) hweighted V hV
    (c * ENNReal.ofReal (d.N k ^ (-d.f r₀ + τ)))
    (ENNReal.ofReal (16 * (1 + p.κ ^ 2))) hcount hsource
  exact hcap

end Native

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
