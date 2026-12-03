import Submission.Obl.k4_balanced_native_packet_transport.OriginalNativeBounds
import Submission.Obl.k4_balanced_native_packet_transport.UncappedPacket
import Submission.Obl.k4_balanced_native_packet_transport.ProfileCapNumerics
import Submission.Obl.k4_balanced_native_packet_transport.UWE.PacketCaps
import Submission.Obl.k4_balanced_native_packet_transport.PacketCapBounds

namespace Submission.Obl.k4_balanced_native_packet_transport

open MeasureTheory Set
open Submission.Obl.k4_finite_width_output_exclusion
noncomputable section

/-- The all-depth original pure cap, divided by the full original prior.
The original profile offset cancels exactly; only its relative error is used. -/
theorem original_projected_pure_cap
    {problem : UWE.Problem} {S η : ℝ} (hp : problem.Valid S η)
    (k : ℕ) (p : PacketData (problem.W k))
    {M D : ℕ} {loss h χ d s U ξ ε τ : ℝ}
    (hg : p.Geometry (problem.N k) (problem.K k) (problem.ω k) (problem.ν k)
      (problem.E k) (problem.P k) (problem.B k) M D loss h)
    (hc : p.CappingGeometry (problem.N k) loss U (problem.f 0) ξ (problem.ν k))
    (hs : 0 ≤ s) (hsL : s ≤ problem.L) (hε : 0 < ε) (hloss : 0 ≤ loss)
    (hlossχ : loss ≤ χ / 48) (hconstant : 25600 ≤ problem.N k ^ (χ / 8))
    (hslack : χ / 4 + (τ + ε) + 2 * ξ ≤ χ)
    (hprofile : ∀ r, 0 ≤ r → r ≤ s → |problem.f r - problem.f 0 - d * r| ≤ ξ)
    (a : Fin p.C) (ρ : Measure Inc)
    (hρ : ρ ≤ ((problem.ν k (p.γ a)).prod volume).restrict (p.F a))
    (hmask : ∀ r ∈ UWE.coarseDepthGrid s ε, ∀ᵐ z ∂ρ,
      problem.g k (p.γ a) r (UWE.obs (problem.B k (p.γ a)) (UWE.δ (problem.N k) r) z) ≤
        ENNReal.ofReal (problem.N k ^ (-problem.f r + τ)))
    (r : ℝ) (hr : 0 ≤ r) (hrs : r ≤ s) (j : ℤ)
    (E : Set (EuclideanSpace ℝ (Fin 2))) (hE : MeasurableSet E) :
    ρ {z | physicalProjection (packetAxis p.q (p.tangent a)) (p.t₀ a)
      (-p.q * p.offset a) p.q z ∈ E ∧
      ⌊MvPolynomial.eval (x z.1 z.2) (problem.P k (p.γ a)) / problem.N k ^ (-r)⌋ = j} ≤
        p.budget (problem.ν k) a *
          ENNReal.ofReal (problem.N k ^ χ * (problem.N k ^ (-r)) ^ d) * volume E := by
  have hprob : prob problem.N problem.K problem.L problem.d S η problem.W problem.ω
      problem.ν problem.E problem.P problem.B problem.f problem.g problem.G := hp
  obtain ⟨hN, hNt, hK, hL, hd, hd₁, hS, hη, hdata, hg₀, hG, hmono, htyp, hcap, hang⟩ := hp
  have hN₁ : 1 ≤ problem.N k := by linarith [hN k]
  have hN₀ : 0 < problem.N k := by linarith [hN k]
  have hκ : 1 ≤ problem.N k ^ loss := Real.one_le_rpow hN₁ hloss
  have hq : 0 < p.q := by unfold PacketData.q; positivity
  have hworld := prob_native_data hprob k (p.γ a)
  obtain ⟨axis, normal, β, haxis, haxis₁, hnormal₁, horth, hfull, hnormal⟩ := hc.physical a
  rw [haxis] at hfull
  have hraw := UWE.native_grid_projected_cap
    (((problem.ν k (p.γ a)).prod volume).restrict (problem.E k (p.γ a))) ρ
    (hg.submeasure_le_original a ρ hρ) hN₁ hε (hK.1 k)
    (by
      obtain ⟨M₀, D₀, hreg⟩ := hdata
      exact ((hreg k).2.2.2.1 (p.γ a)).2.1)
    problem.f (fun x y hx hxy hy => (hmono x y hx hxy (hy.trans hsL)).2)
    (problem.P k (p.γ a)) hworld.1 (problem.g k (p.γ a))
    (fun r hr => (hg₀ k (p.γ a) r
      (UWE.coarseDepthGrid_bounds hs hε hr).1
      ((UWE.coarseDepthGrid_bounds hs hε hr).2.trans hsL)).1)
    (fun r hr => (hg₀ k (p.γ a) r
      (UWE.coarseDepthGrid_bounds hs hε hr).1
      ((UWE.coarseDepthGrid_bounds hs hε hr).2.trans hsL)).2)
    hmask (ae_mono (hg.submeasure_le_original a ρ hρ) hworld.2.2)
    (p.Q a) (hg.charts a).1 (packetAxis p.q (p.tangent a)) (p.c a) (p.u a)
    (p.t₀ a) (-p.q * p.offset a) (by positivity : 0 < problem.N k ^ loss) hq hfull
    (hg.ae_native_frame a ρ hρ) r hr hrs j E hE
  have hrelative : d * r - ξ ≤ problem.f r - problem.f 0 := by
    have h := (abs_le.mp (hprofile r hr hrs)).1
    linarith
  have hcoefficient := original_prior_cap_coefficient hN₁ hq.le (abs_nonneg (p.Q a).det)
    hrelative
    (projected_cap_prefactors_rpow hN₁ (by linarith [hK.1 k]) hloss hlossχ
      hg.ambient hconstant).1 hslack (hc.prior_lower a)
  apply hraw.trans
  calc
    _ = ENNReal.ofReal
        ((64 * problem.K k ^ 2 * (4 * (problem.N k ^ loss) ^ 2)) *
          problem.N k ^ (-problem.f r + (τ + ε)) * p.q * |(p.Q a).det|) * volume E := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      rw [show -problem.f r + τ + ε = -problem.f r + (τ + ε) by ring]
      ring
    _ ≤ _ := mul_le_mul' hcoefficient le_rfl

/-- The angular projected estimate keeps half the original gain after
absorbing finite interpolation and geometric constants. -/
theorem original_projected_angular_cap
    {problem : UWE.Problem} {S η : ℝ} (hp : problem.Valid S η)
    (k : ℕ) (p : PacketData (problem.W k))
    {M D : ℕ} {loss h χ d s U ξ ε τ : ℝ}
    (hg : p.Geometry (problem.N k) (problem.K k) (problem.ω k) (problem.ν k)
      (problem.E k) (problem.P k) (problem.B k) M D loss h)
    (hc : p.CappingGeometry (problem.N k) loss U (problem.f 0) ξ (problem.ν k))
    (hs : 0 ≤ s) (hsL : s ≤ problem.L) (hU : 0 ≤ U) (hUη : U ≤ η * problem.L)
    (hε : 0 < ε) (hτ : 0 ≤ τ) (hloss : 0 ≤ loss)
    (hlossχ : loss ≤ χ / 48) (hconstant : 25600 ≤ problem.N k ^ (χ / 8))
    (hslack : χ / 4 + (3 * τ + (S + 1) * ε) + 2 * ξ ≤ χ)
    (hprofile : ∀ r, 0 ≤ r → r ≤ s → |problem.f r - problem.f 0 - d * r| ≤ ξ)
    (a : Fin p.C) (ρ : Measure Inc)
    (hρ : ρ ≤ ((problem.ν k (p.γ a)).prod volume).restrict (p.F a))
    (hmask : ∀ r ∈ UWE.coarseDepthGrid s ε, ∀ᵐ z ∂ρ,
      problem.g k (p.γ a) r (UWE.obs (problem.B k (p.γ a)) (UWE.δ (problem.N k) r) z) ≤
        ENNReal.ofReal (problem.N k ^ (-problem.f r + τ)))
    (hangular : ∀ u ∈ UWE.coarseDepthGrid U ε, 0 < u → ∀ᵐ z ∂ρ,
      problem.G k (p.γ a) u
          (UWE.obs (problem.B k (p.γ a)) (UWE.δ (problem.N k) problem.L) z,
            UWE.nativeAngularBin (UWE.δ (problem.N k) u) z) ≤
        ENNReal.ofReal (problem.N k ^ (-S * u + 2 * τ)) *
          problem.g k (p.γ a) problem.L
            (UWE.obs (problem.B k (p.γ a)) (UWE.δ (problem.N k) problem.L) z))
    (r θ : ℝ) (hr : 0 ≤ r) (hrs : r ≤ s) (hθ : 0 < θ) (hθU : θ ≤ U)
    (j kk : ℤ) (E : Set (EuclideanSpace ℝ (Fin 2))) (hE : MeasurableSet E) :
    ρ {z | physicalProjection (packetAxis p.q (p.tangent a)) (p.t₀ a)
      (-p.q * p.offset a) p.q z ∈ E ∧
      ⌊MvPolynomial.eval (x z.1 z.2) (problem.P k (p.γ a)) / problem.N k ^ (-r)⌋ = j ∧
      ⌊inner ℝ (packetAxis p.q (p.tangent a)) (v z.1) / problem.N k ^ (-θ)⌋ = kk} ≤
        p.budget (problem.ν k) a *
          ENNReal.ofReal (problem.N k ^ χ * (problem.N k ^ (-r)) ^ d *
            problem.N k ^ (-(S / 2) * θ)) * volume E := by
  have hprob : prob problem.N problem.K problem.L problem.d S η problem.W problem.ω
      problem.ν problem.E problem.P problem.B problem.f problem.g problem.G := hp
  have hN₂ := PacketCapBounds.valid_two_le_N hp k
  have hN₁ : 1 ≤ problem.N k := by linarith
  have hN₀ : 0 < problem.N k := by linarith
  have hκ : 1 ≤ problem.N k ^ loss := Real.one_le_rpow hN₁ hloss
  have hq : 0 < p.q := by unfold PacketData.q; positivity
  have hK : 1 ≤ problem.K k := hprob.2.2.1.1 k
  have hS : 0 < S := PacketCapBounds.valid_S_pos hp
  have hworld := prob_native_data hprob k (p.γ a)
  obtain ⟨axis, normal, β, haxis, haxis₁, hnormal₁, horth, hfull, hnormal⟩ := hc.physical a
  rw [haxis] at haxis₁ horth hfull
  have hnormal_raw : ∀ᵐ z ∂ρ,
      |inner ℝ normal (v z.1) - β| ≤ problem.N k ^ loss * problem.N k ^ (-U) := by
    have hm := ae_mono hρ (ae_restrict_mem ((hg.charts a).2.2.2.2.2.2.2.1))
    filter_upwards [hm] with z hz
    exact hnormal z.1 (((hg.charts a).2.2.2.2.2.2.2.2.2.2.1 z hz).2.1)
  have hraw := UWE.native_grid_projected_angular_cap
    (((problem.ν k (p.γ a)).prod volume).restrict (problem.E k (p.γ a))) ρ
    (hg.submeasure_le_original a ρ hρ) hN₁ hε hτ hsL hS.le hK
    (PacketCapBounds.valid_world hp k (p.γ a)).1 problem.f
    (fun x y hx hxy hy => PacketCapBounds.valid_profile_lipschitz hp hx hxy (hy.trans hsL))
    (problem.P k (p.γ a)) hworld.1 (problem.g k (p.γ a))
    (fun r hr => (PacketCapBounds.valid_pure_law hp k (p.γ a)
      (UWE.coarseDepthGrid_bounds hs hε hr).1
      ((UWE.coarseDepthGrid_bounds hs hε hr).2.trans hsL)).1)
    (fun r hr => (PacketCapBounds.valid_pure_law hp k (p.γ a)
      (UWE.coarseDepthGrid_bounds hs hε hr).1
      ((UWE.coarseDepthGrid_bounds hs hε hr).2.trans hsL)).2)
    hmask
    (fun u hu hu₀ => PacketCapBounds.angularSample hp k (p.γ a) hu₀
      ((UWE.coarseDepthGrid_bounds hU hε hu).2.trans hUη))
    hangular (ae_mono (hg.submeasure_le_original a ρ hρ) hworld.2.2)
    (p.Q a) (hg.charts a).1 (packetAxis p.q (p.tangent a)) (p.c a) (p.u a)
    (p.t₀ a) (-p.q * p.offset a) (by positivity : 0 < problem.N k ^ loss) hq hfull
    (hg.ae_native_frame a ρ hρ) normal haxis₁ hnormal₁ horth β hκ
    (Real.rpow_nonneg hN₀.le _) le_rfl hnormal_raw r θ hr hrs hθ hθU j kk E hE
  have hrelative : d * r - ξ ≤ problem.f r - problem.f 0 := by
    have h := (abs_le.mp (hprofile r hr hrs)).1
    linarith
  have hcoefficient := original_prior_angular_cap_coefficient hN₁ hq.le
    (abs_nonneg (p.Q a).det) (mul_nonneg hS.le hθ.le) hrelative
    (projected_cap_prefactors_rpow hN₁ (by linarith) hloss hlossχ hg.ambient hconstant).2
    hslack (hc.prior_lower a)
  have hpowers :
      problem.N k ^ (-S * θ + 2 * τ + S * ε) * problem.N k ^ (-problem.f r + τ + ε) =
        problem.N k ^ (-problem.f r + (3 * τ + (S + 1) * ε)) * problem.N k ^ (-S * θ) := by
    rw [← Real.rpow_add hN₀, ← Real.rpow_add hN₀]
    congr 1
    ring
  apply hraw.trans
  calc
    _ = (ENNReal.ofReal
        (((8 * problem.N k ^ loss + 2) ^ 2 * (64 * problem.K k ^ 2) *
          (4 * (problem.N k ^ loss) ^ 2)) *
          problem.N k ^ (-problem.f r + (3 * τ + (S + 1) * ε)) * p.q * |(p.Q a).det|) *
          ENNReal.ofReal (problem.N k ^ (-S * θ))) * volume E := by
      repeat' rw [← ENNReal.ofReal_mul (by positivity)]
      congr 2
      calc
        _ = ((8 * problem.N k ^ loss + 2) ^ 2 * (64 * problem.K k ^ 2) *
            (4 * (problem.N k ^ loss) ^ 2)) *
            (problem.N k ^ (-S * θ + 2 * τ + S * ε) *
              problem.N k ^ (-problem.f r + τ + ε)) * p.q * |(p.Q a).det| := by ring
        _ = _ := by rw [hpowers]; ring
    _ ≤ _ := mul_le_mul' hcoefficient le_rfl

end
end Submission.Obl.k4_balanced_native_packet_transport
