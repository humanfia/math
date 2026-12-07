-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/PhysicalAtoms.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o084, session x0308, branch x0308,
commit 162ca00bc3fea4eadfd3db04bc2998dc5f33a53a, file Submission/Obl/br3_gevrey_unit_population_moment/Packet/PhysicalAtoms.lean.
Earlier source attributions are preserved below; the packet model is imported
from accepted o110 through aliases, without copying its structures.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.Atoms
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.PairingRescale

/-!
Returning a normalized local decomposition to the physical earlier anchor:
exact atoms, canonical coefficient tests, source spacings, and transport
cutoffs. No decomposition theorem is assumed in these coordinate identities.
-/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped BigOperators

noncomputable def timeAtom (lam c s : ℝ) (Φ : ℝ → E2 → E2 → ℝ)
    (V X : E2) (η : E2 → ℂ) (v : E2) : ℂ :=
  ((s⁻¹ : ℝ) : ℂ) * η (s⁻¹ • (v - V)) *
    Complex.exp (-(Complex.I * ((lam * Φ c X v : ℝ) : ℂ)))

/-- The local atom is exactly the normalized transform of a physical atom
at the earlier time anchor. -/
theorem normalized_timeAtom (Φ : ℝ → E2 → E2 → ℝ) (lam : ℝ)
    {sv sc s : ℝ} (hsv : 0 < sv) (hsc : 0 < sc) (hs : 0 < s)
    (Cr : ℝ) (V X Vi Xi : E2) (η : E2 → ℂ) (v : E2) :
    normalizedLocalInput sv V (fun u => lam * Φ Cr X u)
      (timeAtom lam Cr (sv * s) Φ (localVelocity sv V Vi) (X + (sc * sv) • Xi) η) v =
    rootAtom (lam * (sc * sv ^ 2)) s (localPhase Φ sv sc Cr V X) Vi Xi η v := by
  have hscale : (sv * s)⁻¹ * sv = s⁻¹ := by field_simp
  have hcoord : (sv * s)⁻¹ • (localVelocity sv V v - localVelocity sv V Vi) =
      s⁻¹ • (v - Vi) := by
    rw [show localVelocity sv V v - localVelocity sv V Vi = sv • (v - Vi) by
      dsimp [localVelocity]; module, smul_smul, hscale]
  have hphase : (lam * (sc * sv ^ 2)) * localPhase Φ sv sc Cr V X (1 / 2) Xi v =
      lam * (Φ Cr (X + (sc * sv) • Xi) (localVelocity sv V v) -
        Φ Cr X (localVelocity sv V v)) := by
    simp only [localPhase, localTime, localPosition, sub_self, mul_zero, add_zero,
      zero_smul]
    field_simp [hsv.ne', hsc.ne']
  have hexp : Complex.exp (Complex.I * ((lam * Φ Cr X (localVelocity sv V v) : ℝ) : ℂ)) *
      Complex.exp (-(Complex.I * ((lam * Φ Cr (X + (sc * sv) • Xi)
        (localVelocity sv V v) : ℝ) : ℂ))) =
      Complex.exp (-(Complex.I * (((lam * (sc * sv ^ 2)) *
        localPhase Φ sv sc Cr V X (1 / 2) Xi v : ℝ) : ℂ))) := by
    rw [← Complex.exp_add, hphase]
    congr 1
    push_cast
    ring
  have hcoeff : sv * (sv * s)⁻¹ = s⁻¹ := by field_simp
  simp only [localVelocity] at hcoord hexp
  simp only [normalizedLocalInput, timeAtom, rootAtom, Submission.Obl.br3_mixed_packet_decay_and_tails.atom, localVelocity]
  rw [hcoord]
  calc
    _ = ((sv * (sv * s)⁻¹ : ℝ) : ℂ) * η (s⁻¹ • (v - Vi)) *
        (Complex.exp (Complex.I * ((lam * Φ Cr X (V + sv • v) : ℝ) : ℂ)) *
        Complex.exp (-(Complex.I * ((lam * Φ Cr (X + (sc * sv) • Xi)
          (V + sv • v) : ℝ) : ℂ)))) := by push_cast; ring
    _ = _ := by rw [hcoeff, hexp]

/-- Every finite subfamily has the exact same coefficient synthesis after
normalization. No integration or regularity assumption enters this identity. -/
theorem normalized_timeSynthesis {ι : Type*} (F : Finset ι)
    (Φ : ℝ → E2 → E2 → ℝ) (lam : ℝ)
    {sv sc s : ℝ} (hsv : 0 < sv) (hsc : 0 < sc) (hs : 0 < s)
    (Cr : ℝ) (V X : E2) (Vi Xi : ι → E2) (η : ι → E2 → ℂ) (co : ι → ℂ) :
    normalizedLocalInput sv V (fun u => lam * Φ Cr X u)
      (fun u => ∑ i ∈ F, co i * timeAtom lam Cr (sv * s) Φ
        (localVelocity sv V (Vi i)) (X + (sc * sv) • Xi i) (η i) u) =
      fun v => ∑ i ∈ F, co i *
        rootAtom (lam * (sc * sv ^ 2)) s (localPhase Φ sv sc Cr V X) (Vi i) (Xi i) (η i) v := by
  funext v
  calc
    _ = ∑ i ∈ F, co i * normalizedLocalInput sv V (fun u => lam * Φ Cr X u)
        (timeAtom lam Cr (sv * s) Φ
          (localVelocity sv V (Vi i)) (X + (sc * sv) • Xi i) (η i)) v := by
      simp only [normalizedLocalInput, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = _ := by simp_rw [normalized_timeAtom Φ lam hsv hsc hs]

/-- The physical approximation error is exactly the normalized finite-family
error, with the input modulation canceled. -/
theorem normalized_timeError {ι : Type*} (F : Finset ι)
    (Φ : ℝ → E2 → E2 → ℝ) (lam : ℝ)
    {sv sc s : ℝ} (hsv : 0 < sv) (hsc : 0 < sc) (hs : 0 < s)
    (Cr : ℝ) (V X : E2) (Vi Xi : ι → E2) (η : ι → E2 → ℂ) (co : ι → ℂ)
    (f : E2 → ℂ) :
    normalizedLocalInput sv V (fun u => lam * Φ Cr X u)
      (fun u => f u - ∑ i ∈ F, co i * timeAtom lam Cr (sv * s) Φ
        (localVelocity sv V (Vi i)) (X + (sc * sv) • Xi i) (η i) u) =
      fun v => normalizedLocalInput sv V (fun u => lam * Φ Cr X u) f v -
        ∑ i ∈ F, co i *
          rootAtom (lam * (sc * sv ^ 2)) s (localPhase Φ sv sc Cr V X) (Vi i) (Xi i) (η i) v := by
  funext v
  rw [← congrFun (normalized_timeSynthesis F Φ lam hsv hsc hs Cr V X Vi Xi η co) v]
  simp only [normalizedLocalInput]
  ring

/-- In particular canonical coefficient tests at the normalized root are
literal physical coefficient tests at `Cr`. -/
theorem packetTest_root_rescale (Φ : ℝ → E2 → E2 → ℝ) (lam : ℝ)
    {sv sc s : ℝ} (hsv : 0 < sv) (hsc : 0 < sc) (hs : 0 < s)
    (Cr : ℝ) (V X Vi Xi : E2) (ψ f : E2 → ℂ) :
    packetTest (lam * (sc * sv ^ 2)) (localPhase Φ sv sc Cr V X)
      (1 / 2) s Vi Xi ψ (normalizedLocalInput sv V (fun v => lam * Φ Cr X v) f) =
    packetTest lam Φ Cr (sv * s) (localVelocity sv V Vi) (X + (sc * sv) • Xi) ψ f := by
  have h := packetTest_rescale Φ lam hsv hsc (mul_pos hsv hs) Cr V X (1 / 2) Vi Xi ψ f
  have hratio : sv * s / sv = s := by field_simp
  simpa only [hratio, localTime, localPosition, sub_self, mul_zero, add_zero,
    sub_zero, zero_smul] using h

/-- Exact characteristic-line transport in physical and local coordinates. -/
theorem physical_transport_difference (sv sc Cr c : ℝ) (V X Vi Xi Y : E2) :
    localPosition sv sc Cr V X c Y - (X + (sc * sv) • Xi) -
        (localTime sc Cr c - Cr) • localVelocity sv V Vi =
      (sc * sv) • (Y - Xi - (c - 1 / 2) • Vi) := by
  simp only [localPosition, localTime, localVelocity]
  module

/-- The exact all-subset tail cutoff rescales to the physical earlier
position spacing, without enlarging its threshold. -/
theorem physical_transport_cutoff {sv sc : ℝ} (hsv : 0 < sv) (hsc : 0 < sc)
    (Cr c s T : ℝ) (V X Vi Xi Y : E2) :
    T * ((sc * sv) * s) ≤
      ‖localPosition sv sc Cr V X c Y - (X + (sc * sv) • Xi) -
        (localTime sc Cr c - Cr) • localVelocity sv V Vi‖ ↔
      T * s ≤ ‖Y - Xi - (c - 1 / 2) • Vi‖ := by
  rw [physical_transport_difference, norm_smul, Real.norm_eq_abs,
    abs_of_pos (mul_pos hsc hsv),
    show T * ((sc * sv) * s) = (sc * sv) * (T * s) by ring,
    mul_le_mul_iff_right₀ (mul_pos hsc hsv)]

/-- The normalized source separation becomes the two physical natural
spacings at the earlier anchor. -/
theorem physical_source_separation {n J : ℕ} (col : Fin n → Fin J)
    (Vi Xi : Fin n → E2) {s sv sc : ℝ} (hsv : 0 < sv) (hsc : 0 < sc)
    (V X : E2)
    (hsep : ∀ i j, i ≠ j → col i = col j →
      s ≤ ‖Vi i - Vi j‖ ∨ s ≤ ‖Xi i - Xi j‖) :
    ∀ i j, i ≠ j → col i = col j →
      sv * s ≤ ‖localVelocity sv V (Vi i) - localVelocity sv V (Vi j)‖ ∨
      (sc * sv) * s ≤ ‖(X + (sc * sv) • Xi i) - (X + (sc * sv) • Xi j)‖ := by
  intro i j hij hcol
  have hv : localVelocity sv V (Vi i) - localVelocity sv V (Vi j) = sv • (Vi i - Vi j) := by
    dsimp [localVelocity]
    module
  have hx : (X + (sc * sv) • Xi i) - (X + (sc * sv) • Xi j) =
      (sc * sv) • (Xi i - Xi j) := by module
  rw [hv, hx, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hsv, abs_of_pos (mul_pos hsc hsv)]
  rcases hsep i j hij hcol with h | h
  · exact Or.inl (mul_le_mul_of_nonneg_left h hsv.le)
  · exact Or.inr (mul_le_mul_of_nonneg_left h (mul_pos hsc hsv).le)

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
