-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/PairingRescale.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o084, session x0308, branch x0308,
commit 162ca00bc3fea4eadfd3db04bc2998dc5f33a53a, file Submission/Obl/br3_gevrey_unit_population_moment/Packet/PairingRescale.lean.
Earlier source attributions are preserved below; the packet model is imported
from accepted o110 through aliases, without copying its structures.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.Rescaling
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.LocalInput

/-! Exact invariance of the normalized packet pairing under a localizer. -/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open MeasureTheory

/-- The actual normalized packet test at arbitrary velocity scale. -/
noncomputable def packetTest (lam : ℝ) (Φ : ℝ → E2 → E2 → ℝ) (c ρ : ℝ)
    (W Y : E2) (ψ f : E2 → ℂ) : ℂ :=
  ((ρ⁻¹ : ℝ) : ℂ) * ∫ v, Complex.exp (Complex.I * ((lam * Φ c Y v : ℝ) : ℂ)) *
    ψ (ρ⁻¹ • (v - W)) * f v

/-- The reference phase modulation and the Jacobian cancel both packet
normalizations exactly. This is an equality of the actual Bochner integrals. -/
theorem packetTest_rescale (Φ : ℝ → E2 → E2 → ℝ) (lam : ℝ)
    {sv sc ρ : ℝ} (hsv : 0 < sv) (hsc : 0 < sc) (hρ : 0 < ρ)
    (Cr : ℝ) (V X : E2) (c : ℝ) (W Y : E2) (ψ f : E2 → ℂ) :
    packetTest (lam * (sc * sv ^ 2)) (localPhase Φ sv sc Cr V X) c (ρ / sv) W Y ψ
      (normalizedLocalInput sv V (fun v => lam * Φ Cr X v) f) =
    packetTest lam Φ (localTime sc Cr c) ρ (localVelocity sv V W)
      (localPosition sv sc Cr V X c Y) ψ f := by
  let g : E2 → ℂ := fun v =>
    Complex.exp (Complex.I * ((lam * Φ (localTime sc Cr c)
      (localPosition sv sc Cr V X c Y) v : ℝ) : ℂ)) *
      ψ (ρ⁻¹ • (v - localVelocity sv V W)) * f v
  have hscale : (ρ / sv)⁻¹ = sv * ρ⁻¹ := by field_simp [hsv.ne', hρ.ne']
  have hcoord (v : E2) : (ρ / sv)⁻¹ • (v - W) =
      ρ⁻¹ • (localVelocity sv V v - localVelocity sv V W) := by
    rw [hscale]
    simp only [localVelocity]
    module
  have hphase (v : E2) :
      (lam * (sc * sv ^ 2)) * localPhase Φ sv sc Cr V X c Y v +
          lam * Φ Cr X (localVelocity sv V v) =
        lam * Φ (localTime sc Cr c) (localPosition sv sc Cr V X c Y)
          (localVelocity sv V v) := by
    dsimp [localPhase]
    field_simp [hsv.ne', hsc.ne']
    <;> ring
  have hexp (v : E2) :
      Complex.exp (Complex.I * (((lam * (sc * sv ^ 2)) *
        localPhase Φ sv sc Cr V X c Y v : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((lam * Φ Cr X (localVelocity sv V v) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((lam * Φ (localTime sc Cr c)
        (localPosition sv sc Cr V X c Y) (localVelocity sv V v) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    calc
      _ = Complex.I * ((((lam * (sc * sv ^ 2)) * localPhase Φ sv sc Cr V X c Y v +
          lam * Φ Cr X (localVelocity sv V v) : ℝ) : ℂ)) := by push_cast; ring
      _ = _ := by rw [hphase]
  have heq (v : E2) :
      Complex.exp (Complex.I * (((lam * (sc * sv ^ 2)) *
        localPhase Φ sv sc Cr V X c Y v : ℝ) : ℂ)) *
      ψ ((ρ / sv)⁻¹ • (v - W)) *
        normalizedLocalInput sv V (fun v => lam * Φ Cr X v) f v =
      (sv : ℂ) * g (V + sv • v) := by
    rw [hcoord]
    change _ * _ * ((sv : ℂ) *
      Complex.exp (Complex.I * ((lam * Φ Cr X (localVelocity sv V v) : ℝ) : ℂ)) *
        f (localVelocity sv V v)) = _
    calc
      _ = (sv : ℂ) *
          (Complex.exp (Complex.I * (((lam * (sc * sv ^ 2)) *
            localPhase Φ sv sc Cr V X c Y v : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((lam * Φ Cr X (localVelocity sv V v) : ℝ) : ℂ))) *
          ψ (ρ⁻¹ • (localVelocity sv V v - localVelocity sv V W)) *
          f (localVelocity sv V v) := by ring
      _ = _ := by rw [hexp]; simp only [g, localVelocity, mul_assoc]
  have hint :
      (∫ v, Complex.exp (Complex.I * (((lam * (sc * sv ^ 2)) *
          localPhase Φ sv sc Cr V X c Y v : ℝ) : ℂ)) *
        ψ ((ρ / sv)⁻¹ • (v - W)) *
        normalizedLocalInput sv V (fun v => lam * Φ Cr X v) f v) =
      (sv : ℂ) * ((sv⁻¹ ^ 2 : ℝ) : ℂ) * ∫ v, g v := by
    simp_rw [heq]
    rw [integral_const_mul, integral_comp_affine g hsv V]
    simp [Complex.real_smul, mul_assoc]
  have hnormal : (ρ / sv)⁻¹ * sv * sv⁻¹ ^ 2 = ρ⁻¹ := by
    field_simp [hsv.ne', hρ.ne']
  unfold packetTest
  rw [hint]
  calc
    _ = (((ρ / sv)⁻¹ * sv * sv⁻¹ ^ 2 : ℝ) : ℂ) * ∫ v, g v := by push_cast; ring
    _ = _ := by rw [hnormal]

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
