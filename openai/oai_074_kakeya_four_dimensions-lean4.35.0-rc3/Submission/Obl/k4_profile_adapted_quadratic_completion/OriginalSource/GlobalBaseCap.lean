import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.HiddenWindowCap
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.NativePacketBaseCap
import Submission.Obl.k4_uncapped_native_capping.UWE.NativeBaseCeiling

/-!
The actual WORLD polynomial supplies the depth-zero base cap, independently
of any class-window radius or native derivative amplitude. This closes the
large-window endpoint without asking for a negative profile depth.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open scoped ENNReal

noncomputable section

theorem actual_original_zero_depth_base_cap {d : ProblemData} {S η : ℝ}
    (hd : d.Valid S η) (k : ℕ) (w : Fin (d.W k)) (τ : ℝ)
    (ρ : Measure Incidence)
    (hρ : ρ ≤ ENNReal.ofReal (d.ω k w) • d.incidenceMeasure k w)
    (hgood : ∀ᵐ z ∂ρ, d.g k w 0 (observation (d.B k w) 1 z) ≤
      ENNReal.ofReal (d.N k ^ (-d.f 0 + τ))) :
    ρ.map basePoint ≤ ((ENNReal.ofReal (d.ω k w) *
      ENNReal.ofReal (d.N k ^ (-d.f 0 + τ))) * ENNReal.ofReal (64 * (d.K k) ^ 2)) • volume := by
  obtain ⟨M, D, hdata⟩ := hd.2.2.2.2.2.2.2.2.1
  rcases (hdata k).2.2.2.1 w with
    ⟨hnu, hB, _, _, hP, _, _, hE, hEI, _, _, hprior, hfloor⟩
  letI := hnu
  have hK : 1 ≤ d.K k := hd.2.2.1.1 k
  have hlines := (Measure.quasiMeasurePreserving_fst
    (μ := d.ν k w) (ν := (volume : Measure ℝ))).ae hprior
  have hlineInc : ∀ᵐ z ∂d.incidenceMeasure k w,
      ∀ t ∈ Icc (0 : ℝ) 1,
      ‖Submission.Obl.k4_balanced_native_packet_transport.UWE.y z.1 t‖ +
        ‖Submission.Obl.k4_balanced_native_packet_transport.UWE.v z.1‖ ≤ d.K k ∧
      |MvPolynomial.eval (Submission.Obl.k4_balanced_native_packet_transport.UWE.x z.1 t) (d.P k w)| ≤ d.K k ∧
      |MvPolynomial.eval (Submission.Obl.k4_balanced_native_packet_transport.UWE.x z.1 t)
        (MvPolynomial.pderiv (3 : Fin 4) (d.P k w))| ≤ d.K k * d.B k w ∧
      |MvPolynomial.eval (Submission.Obl.k4_balanced_native_packet_transport.UWE.x z.1 t)
        (MvPolynomial.pderiv (3 : Fin 4) (MvPolynomial.pderiv (3 : Fin 4) (d.P k w)))| ≤
          d.K k * d.B k w ^ 2 := ae_restrict_of_ae hlines
  have hac := Measure.absolutelyContinuous_of_le_smul hρ
  have hlineρ := hac.ae_le hlineInc
  have hfloorρ := hac.ae_le hfloor
  have hEρ := hac.ae_le (ae_restrict_mem hE)
  have hL : 0 ≤ d.L := hd.2.2.2.1.le
  have hg := hd.2.2.2.2.2.2.2.2.2.1 k w 0 le_rfl hL
  have hδ : delta (d.N k) 0 = 1 := by
    simp [delta, Submission.Obl.k4_quadratic_finite_greedy_cover.δ]
  let c := ENNReal.ofReal (d.ω k w)
  let O := observation (d.B k w) 1
  have hO : Measurable O := Submission.Lib.K4ChartLifting.measurable_obs _ _
  have hlaw : (c • d.incidenceMeasure k w).map O =
      (volume.prod Measure.count).withDensity (fun o => c * d.g k w 0 o) := by
    rw [Measure.map_smul c hO.aemeasurable]
    have hlaw0 : (d.incidenceMeasure k w).map O =
        (volume.prod Measure.count).withDensity (d.g k w 0) := by
      have hlaw0 := hg.2
      change (d.incidenceMeasure k w).map
        (observation (d.B k w) (delta (d.N k) 0)) =
          (volume.prod Measure.count).withDensity (d.g k w 0) at hlaw0
      rw [hδ] at hlaw0
      exact hlaw0
    rw [hlaw0]
    exact (withDensity_smul c hg.1).symm
  apply Submission.Obl.k4_uncapped_native_capping.UWE.native_zero_depth_base_ceiling
    (c • d.incidenceMeasure k w) ρ hρ hK hB (d.P k w) hP
    (fun o => c * d.g k w 0 o) (measurable_const.mul hg.1) hlaw
    (c * ENNReal.ofReal (d.N k ^ (-d.f 0 + τ)))
  filter_upwards [hlineρ, hfloorρ, hEρ, hgood] with z hline hfloor hz hgood
  have ht := (hEI hz).2
  have htests := hline z.2 ht
  refine ⟨ht, ?_, htests.2.1, htests.2.2.1, htests.2.2.2, hfloor,
    mul_le_mul' le_rfl hgood⟩
  change ‖planarPoint z.1 z.2‖ ≤ d.K k
  have hnorm : ‖planarPoint z.1 z.2‖ + ‖planarVelocity z.1‖ ≤ d.K k := htests.1
  linarith only [hnorm, norm_nonneg (planarVelocity z.1)]

theorem actual_original_zero_depth_mass_cap {d : ProblemData} {S η : ℝ}
    (hd : d.Valid S η) (k : ℕ) (w : Fin (d.W k)) (τ : ℝ)
    (ρ : Measure Incidence)
    (hρ : ρ ≤ ENNReal.ofReal (d.ω k w) • d.incidenceMeasure k w)
    (region : Set Base) (hregion : MeasurableSet region)
    (hgood : ∀ᵐ z ∂ρ, basePoint z ∈ region ∧
      d.g k w 0 (observation (d.B k w) 1 z) ≤
        ENNReal.ofReal (d.N k ^ (-d.f 0 + τ))) :
    ρ univ ≤ ((ENNReal.ofReal (d.ω k w) * ENNReal.ofReal (d.N k ^ (-d.f 0 + τ))) *
      ENNReal.ofReal (64 * (d.K k) ^ 2)) * volume region := by
  have hcap := actual_original_zero_depth_base_cap hd k w τ ρ hρ (hgood.mono (fun _ h => h.2))
  have hm : ρ univ = ρ.map basePoint region := by
    rw [Measure.map_apply Submission.Obl.k4_clean_cover_graph_atlas.measurable_obsBase hregion]
    apply measure_congr
    filter_upwards [hgood] with z hz
    simp only [mem_univ, mem_preimage, hz.1]
  rw [hm]
  exact hcap region

end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
