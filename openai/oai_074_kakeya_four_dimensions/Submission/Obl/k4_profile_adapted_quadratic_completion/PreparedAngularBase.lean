import Submission.Obl.k4_profile_adapted_quadratic_completion.PreparedSourceAngular
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.NativePacketBaseCap

/-! Original angular bins retain their gain in the actual packet base law.
The quadratic native test bounds the hidden fiber at the comparison depth;
the terminal hidden-label count is absent. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open Submission.Obl.k4_clean_cover_graph_atlas
open scoped ENNReal

noncomputable section

private theorem angular_bin_map_le {Omega Y I : Type*}
    [MeasurableSpace Omega] [MeasurableSpace Y] [MeasurableSpace I]
    [MeasurableSingletonClass I] [Countable I]
    (rho : Measure Omega) (nu : Measure Y) (O : Omega → Y) (hO : Measurable O)
    (A : Omega → I) (hA : Measurable A) (C : ENNReal)
    (hjoint : rho.map (fun z => (O z, A z)) ≤ C • nu.prod Measure.count) (i : I) :
    (rho.restrict (A ⁻¹' {i})).map O ≤ C • nu := by
  apply Measure.le_iff.mpr
  intro V hV
  rw [Measure.map_apply hO hV, Measure.restrict_apply (hV.preimage hO),
    Measure.smul_apply, smul_eq_mul]
  have heq : O ⁻¹' V ∩ A ⁻¹' {i} =
      (fun z => (O z, A z)) ⁻¹' (V ×ˢ {i}) := by
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_prod, mem_singleton_iff]
  rw [heq, ← Measure.map_apply (hO.prodMk hA) (hV.prod (measurableSet_singleton i))]
  exact (hjoint _).trans_eq (by
    simp only [Measure.smul_apply, smul_eq_mul, Measure.prod_prod,
      Measure.count_singleton, mul_one])

section Prepared

variable {d : ProblemData} {S eta : ℝ} (hd : d.Valid S eta) {k : ℕ}
    {m Mp Dp : ℕ} {p : OriginalPath (d.W k)} {kappa delta0 sigma : ℝ}
    {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k)
      d.f kappa m s delta0 Mp Dp sigma)
    {a : AtlasData p} {gain : ℝ} {Mf Df degree : ℕ} {alpha e : ℝ}
    {H : Fin (d.W k) → Set Incidence}
    (ha : a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k)
      m s gain Mf Df degree alpha e H)
    {tau : ℝ} {R U : Finset ℝ}

include hd hp ha in
/-- Every original angular bin of the prepared packet has a physical
base ceiling with the original gain. Its native support and density mask
are supplied by the actual packet, before any intercept selection. -/
theorem PreparedDensitySource.packetLaw_velocity_bin_base_cap
    (q : PreparedDensitySource d k p a H m alpha S tau R U)
    (b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := alpha))
    {u r0 : ℝ} (hu : 0 < u) (hueta : u ≤ eta * d.L) (huU : u ∈ U)
    (hr0 : 0 ≤ r0) (hr0L : r0 ≤ d.L) (hrb : r0 ≤ p.r (p.lev b.1))
    (hrR : r0 ∈ insert d.L R) (i : Fin 2 → ℤ) :
    ((q.packetLaw b.2 b.1).restrict
        (angularBin (delta (d.N k) u) ⁻¹' {i})).map basePoint ≤
      (ENNReal.ofReal (d.N k ^ (-S * u + 2 * tau)) *
        (ENNReal.ofReal (d.ω k (p.world b.1)) *
          ENNReal.ofReal (d.N k ^ (-d.f r0 + tau)) *
          ENNReal.ofReal (16 * (1 + p.κ ^ 2)))) • volume := by
  classical
  let w := p.world b.1
  let c := ENNReal.ofReal (d.ω k w)
  let ag := ENNReal.ofReal (d.N k ^ (-S * u + 2 * tau))
  let O := observation (d.B k w) (delta (d.N k) r0)
  let A := angularBin (delta (d.N k) u)
  let rho := (q.packetLaw b.2 b.1).restrict (A ⁻¹' {i})
  let mu := c • d.incidenceMeasure k w
  have hO : Measurable O := measurable_obs _ _
  have hA : Measurable A :=
    Submission.Obl.k4_balanced_native_packet_transport.UWE.measurable_nativeAngularBin _
  have hdom : rho.map O ≤ ag • mu.map O :=
    angular_bin_map_le _ _ O hO A hA ag
      (q.packetLaw_coarse_joint_ceiling hd ha b hu hueta huU hr0 hr0L) i
  have hg := Submission.Obl.k4_balanced_native_packet_transport.PacketCapBounds.valid_pure_law
    hd k w hr0 hr0L
  have hlaw0 : (d.incidenceMeasure k w).map O =
      (volume.prod Measure.count).withDensity (d.g k w r0) := hg.2
  have hlaw : (ag • mu.map O).map id =
      (volume.prod Measure.count).withDensity (fun z => (ag * c) * d.g k w r0 z) := by
    rw [Measure.map_id]
    dsimp only [mu]
    rw [Measure.map_smul c hO.aemeasurable, hlaw0, smul_smul]
    exact (withDensity_smul (ag * c) hg.1).symm
  have hN : 1 ≤ d.N k := by linarith only [hd.1 k]
  have hdelta : 0 < delta (d.N k) r0 := by
    unfold delta Submission.Obl.k4_quadratic_finite_greedy_cover.δ
    positivity
  have hwidth : delta (d.N k) (p.r (p.lev b.1)) ≤ delta (d.N k) r0 :=
    delta_antitone hN hrb
  have hk : 0 < p.κ := zero_lt_one.trans_le hp.one_le_slack
  obtain ⟨M, D, hdata⟩ := hd.2.2.2.2.2.2.2.2.1
  have hB : 0 < d.B k w := ((hdata k).2.2.2.1 w).2.1
  let V := polynomialBinSupport (p.test b.1) (p.κ * delta (d.N k) r0)
    (d.B k w / p.κ) (delta (d.N k) r0 / d.B k w)
  have hV : MeasurableSet V := measurableSet_polynomialBinSupport _ _ _ _
  have hcount := count_candidate_support (p.test b.1)
    (hp.chart b.1).2.2.2.2.1 hdelta hB hk
  have hw : p.world (a.original b.2) = w := (Finset.mem_filter.mp b.2.2).2.2.1
  have hgood : ∀ᵐ z ∂rho, O z ∈ V ∧
      (ag * c) * d.g k w r0 (O z) ≤
        (ag * c) * ENNReal.ofReal (d.N k ^ (-d.f r0 + tau)) := by
    filter_upwards [ae_restrict_of_ae (q.packetLaw_pure_band hd b.2 b.1 hr0 hr0L hrR),
      ae_restrict_of_ae (ae_restrict_mem (hp.counted_measurable b.1))] with z hz hzF
    have hzs := hp.counted_support b.1 z hzF
    have hwhole := ((hp.chart b.1).2.2.2.2.2.2.2.2.2.1 z.1 hzs.2.1).2.2 z.2 hzs.2.2.1
    refine ⟨original_obs_mem_candidate_support (p.test b.1) hdelta hB z ?_ hzs.2.2.2, ?_⟩
    · exact hwhole.2.1.trans (mul_le_mul_of_nonneg_left hwidth hk.le)
    · exact mul_le_mul' le_rfl (by simpa only [hw] using hz.2)
  have hgoodObs : ∀ᵐ z ∂rho.map O, z ∈ V ∧
      (ag * c) * d.g k w r0 z ≤
        (ag * c) * ENNReal.ofReal (d.N k ^ (-d.f r0 + tau)) := by
    exact (ae_map_iff hO.aemeasurable
      (hV.inter (measurableSet_le (measurable_const.mul hg.1) measurable_const))).mpr hgood
  have hcap := Submission.Obl.k4_balanced_native_packet_transport.UWE.base_ceiling_of_counted_observation
    (ag • mu.map O) (rho.map O) hdom volume id measurable_id
    (fun z => (ag * c) * d.g k w r0 z) (measurable_const.mul hg.1) hlaw V hV
    ((ag * c) * ENNReal.ofReal (d.N k ^ (-d.f r0 + tau)))
    (ENNReal.ofReal (16 * (1 + p.κ ^ 2))) hcount hgoodObs
  change (rho.map O).map Prod.fst ≤ _ at hcap
  rw [Measure.map_map measurable_fst hO] at hcap
  change rho.map basePoint ≤ _ at hcap
  simpa only [c, ag, w, mul_assoc, mul_comm, mul_left_comm] using hcap

end Prepared

end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
