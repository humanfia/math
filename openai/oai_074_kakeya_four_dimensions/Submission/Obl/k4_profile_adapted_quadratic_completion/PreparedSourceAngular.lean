import Submission.Obl.k4_profile_adapted_quadratic_completion.PreparedSourceOccupancy
import Submission.Obl.k4_balanced_native_packet_transport.PacketCapBounds
import Submission.Lib.K4Homogenization.AngularCoarsening

/-! Angular caps for the actual prepared pair, relative to the unchanged
original pure law. The terminal hidden labels are integrated by their exact
coarsening, so their number does not enter the estimate. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open scoped ENNReal
open Submission.Obl.k4_balanced_native_packet_transport

noncomputable section

abbrev angularBin :=
  Submission.Obl.k4_balanced_native_packet_transport.UWE.nativeAngularBin

section Prepared

variable {d : ProblemData} {S eta : ℝ} (hd : d.Valid S eta) {k : ℕ}
    {m : ℕ} {p : OriginalPath (d.W k)} {a : AtlasData p}
    {gain : ℝ} {Mf Df degree : ℕ} {alpha e : ℝ} {s : ℕ → ℝ}
    {H : Fin (d.W k) → Set Incidence}
    (ha : a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k)
      m s gain Mf Df degree alpha e H)
    {tau : ℝ} {R U : Finset ℝ}

include hd in
theorem PreparedDensitySource.packetLaw_angular_ratio
    (q : PreparedDensitySource d k p a H m alpha S tau R U)
    (v : Fin a.n) (b : Fin p.C) {u : ℝ}
    (hu : 0 < u) (hueta : u ≤ eta * d.L) (huU : u ∈ U) :
    ∀ᵐ z ∂q.packetLaw v b,
      d.G k (p.world (a.original v)) u
          (observation (d.B k (p.world (a.original v))) (delta (d.N k) d.L) z,
            angularBin (delta (d.N k) u) z) ≤
        ENNReal.ofReal (d.N k ^ (-S * u + 2 * tau)) *
          d.g k (p.world (a.original v)) d.L
            (observation (d.B k (p.world (a.original v))) (delta (d.N k) d.L) z) := by
  have hg := (PacketCapBounds.valid_pure_law hd k (p.world (a.original v))
    (PacketCapBounds.valid_L_pos hd).le le_rfl).1
  have hG := (PacketCapBounds.valid_angular_law hd k (p.world (a.original v)) hu hueta).1
  have hobs : Measurable (observation (d.B k (p.world (a.original v)))
      (delta (d.N k) d.L)) := Submission.Lib.K4ChartLifting.measurable_obs _ _
  have hang :=
    Submission.Obl.k4_balanced_native_packet_transport.UWE.measurable_nativeAngularBin
      (delta (d.N k) u)
  apply ae_restrict_of_ae
  apply sourceSlice_ae q.law v
    (measurableSet_le (hG.comp (hobs.prodMk hang))
      (measurable_const.mul (hg.comp hobs)))
  filter_upwards [q.angular] with z hz htag
  change d.G k (p.world (a.original v)) u
      (observation (d.B k (p.world (a.original v))) (delta (d.N k) d.L) z.2,
        fun j => ⌊planarVelocity z.2.1 j / delta (d.N k) u⌋) ≤
    ENNReal.ofReal (d.N k ^ (-S * u + 2 * tau)) *
      d.g k (p.world (a.original v)) d.L
        (observation (d.B k (p.world (a.original v))) (delta (d.N k) d.L) z.2)
  simpa only [htag] using hz u huU

include hd ha in
/-- The prepared pair has the original angular gain against the FULL
original world's pure observation law, with its original world weight.
No conditional packet or intercept-group prior is substituted. -/
theorem PreparedDensitySource.packetLaw_joint_ceiling
    (q : PreparedDensitySource d k p a H m alpha S tau R U)
    (b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := alpha))
    {u : ℝ} (hu : 0 < u) (hueta : u ≤ eta * d.L) (huU : u ∈ U) :
    (q.packetLaw b.2 b.1).map
        (fun z => (observation (d.B k (p.world b.1)) (delta (d.N k) d.L) z,
          angularBin (delta (d.N k) u) z)) ≤
      ENNReal.ofReal (d.N k ^ (-S * u + 2 * tau)) •
        ((ENNReal.ofReal (d.ω k (p.world b.1)) •
          d.incidenceMeasure k (p.world b.1)).map
            (observation (d.B k (p.world b.1)) (delta (d.N k) d.L))).prod Measure.count := by
  classical
  let w := p.world b.1
  let c := ENNReal.ofReal (d.ω k w)
  let O := observation (d.B k w) (delta (d.N k) d.L)
  let A := angularBin (delta (d.N k) u)
  have hO : Measurable O := Submission.Lib.K4ChartLifting.measurable_obs _ _
  have hA : Measurable A :=
    Submission.Obl.k4_balanced_native_packet_transport.UWE.measurable_nativeAngularBin _
  have hg := PacketCapBounds.valid_pure_law hd k w
    (PacketCapBounds.valid_L_pos hd).le le_rfl
  have hG := PacketCapBounds.valid_angular_law hd k w hu hueta
  have hw : p.world (a.original b.2) = w := (Finset.mem_filter.mp b.2.2).2.2.1
  have hdom : q.packetLaw b.2 b.1 ≤ c • d.incidenceMeasure k w := by
    have hh := (Measure.restrict_le_self :
        q.packetLaw b.2 b.1 ≤ sourceSlice q.law b.2).trans
      (ha.sourceSlice_domination q.law q.dominated b.2)
    simpa only [PreparedDensitySource.packetLaw, hw, c] using hh
  have hglaw : (d.incidenceMeasure k w).map O =
      (volume.prod Measure.count).withDensity (d.g k w d.L) := hg.2
  have hGlaw : (d.incidenceMeasure k w).map (fun z => (O z, A z)) =
      ((volume.prod Measure.count).prod Measure.count).withDensity (d.G k w u) := hG.2
  have hpure : (c • d.incidenceMeasure k w).map O =
      (volume.prod Measure.count).withDensity (fun z => c * d.g k w d.L z) := by
    rw [Measure.map_smul c hO.aemeasurable, hglaw]
    exact (withDensity_smul c hg.1).symm
  have hjoint : (c • d.incidenceMeasure k w).map (fun z => (O z, A z)) =
      ((volume.prod Measure.count).prod Measure.count).withDensity
        (fun z => c * d.G k w u z) := by
    rw [Measure.map_smul c (hO.prodMk hA).aemeasurable, hGlaw]
    exact (withDensity_smul c hG.1).symm
  apply Submission.Obl.k4_balanced_native_packet_transport.UWE.relative_joint_ceiling
    (c • d.incidenceMeasure k w) (q.packetLaw b.2 b.1) hdom
    (volume.prod Measure.count) O hO A hA
    (fun z => c * d.g k w d.L z) (measurable_const.mul hg.1)
    (fun z => c * d.G k w u z) (measurable_const.mul hG.1) hpure hjoint
  filter_upwards [q.packetLaw_angular_ratio hd b.2 b.1 hu hueta huU] with z hz
  have hh : d.G k w u (O z, A z) ≤
      ENNReal.ofReal (d.N k ^ (-S * u + 2 * tau)) * d.g k w d.L (O z) := by
    simpa only [hw] using hz
  change c * d.G k w u (O z, A z) ≤
    ENNReal.ofReal (d.N k ^ (-S * u + 2 * tau)) * (c * d.g k w d.L (O z))
  exact (mul_le_mul' le_rfl hh).trans_eq (by ac_rfl)

include hd ha in
/-- The SAME angular gain holds above every literal coarser original
hidden observation. The original terminal labels are integrated exactly;
their cardinality is never paid. -/
theorem PreparedDensitySource.packetLaw_coarse_joint_ceiling
    (q : PreparedDensitySource d k p a H m alpha S tau R U)
    (b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := alpha))
    {u r : ℝ} (hu : 0 < u) (hueta : u ≤ eta * d.L) (huU : u ∈ U)
    (_hr : 0 ≤ r) (hrL : r ≤ d.L) :
    (q.packetLaw b.2 b.1).map
        (fun z => (observation (d.B k (p.world b.1)) (delta (d.N k) r) z,
          angularBin (delta (d.N k) u) z)) ≤
      ENNReal.ofReal (d.N k ^ (-S * u + 2 * tau)) •
        ((ENNReal.ofReal (d.ω k (p.world b.1)) •
          d.incidenceMeasure k (p.world b.1)).map
            (observation (d.B k (p.world b.1)) (delta (d.N k) r))).prod Measure.count := by
  let w := p.world b.1
  obtain ⟨M, D, hdata⟩ := hd.2.2.2.2.2.2.2.2.1
  have : IsProbabilityMeasure (d.ν k w) := ((hdata k).2.2.2.1 w).1
  let mu := ENNReal.ofReal (d.ω k w) • d.incidenceMeasure k w
  have : SFinite mu := by
    dsimp [mu, Submission.Obl.k4_balanced_native_packet_transport.UWE.Problem.incidenceMeasure]
    infer_instance
  let O := observation (d.B k w) (delta (d.N k) d.L)
  let C : Observation → Observation :=
    Submission.Lib.K4Homogenization.coarsenObservation (d.N k) r d.L
  have hO : Measurable O := Submission.Lib.K4ChartLifting.measurable_obs _ _
  have hC : Measurable C :=
    Submission.Lib.K4Homogenization.measurable_coarsenObservation _ _ _
  have hcoarse : C ∘ O = observation (d.B k w) (delta (d.N k) r) := by
    funext z
    apply Prod.ext
    · rfl
    · have hh := Submission.Lib.K4Homogenization.observation_bin_coarsen
        (by linarith only [hd.1 k] : 1 ≤ d.N k) hrL
        (d.B k w * point z.1 z.2 3)
      simpa [C, O, observation, delta, Submission.Obl.k4_quadratic_finite_greedy_cover.obs,
        Submission.Obl.k4_quadratic_finite_greedy_cover.δ,
        Submission.Lib.K4Homogenization.coarsenObservation,
        Submission.Lib.K4Homogenization.observationWidth,
        Submission.Lib.K4Homogenization.observationDepth] using hh.symm
  have hh := Submission.Lib.K4Homogenization.coarsened_observation_measure_le
    mu (q.packetLaw b.2 b.1) (Measure.count : Measure (Fin 2 → ℤ)) O hO
    (angularBin (delta (d.N k) u))
    (Submission.Obl.k4_balanced_native_packet_transport.UWE.measurable_nativeAngularBin _)
    C hC _ (q.packetLaw_joint_ceiling hd ha b hu hueta huU)
  simp only [hcoarse] at hh
  have hcomp : (fun z => (C (O z), angularBin (delta (d.N k) u) z)) =
      (fun z => (observation (d.B k w) (delta (d.N k) r) z,
        angularBin (delta (d.N k) u) z)) := by
    funext z
    rw [← congrFun hcoarse z]
    rfl
  rw [hcomp] at hh
  exact hh

end Prepared

end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
