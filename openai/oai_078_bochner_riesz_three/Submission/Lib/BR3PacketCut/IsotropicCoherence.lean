/-
Adapted from: here:o044

Finite packet-cut helpers developed by x0156 and x0225.
Source: Submission/Obl/br3_endpoint_packet_moment_of_positive_transport/IsotropicCoherence.lean,
o044 branch x0225 at 46e5a24 (with the inherited x0156 helpers).
-/

import Mathlib

/-!
The finite Cauchy--Schwarz part of isotropic coherence (d = 2 in Section 11).
Entry bounds and candidate/site counts are explicit hypotheses. In an analytic
application they come from packet L1 normalization and phase-space packing.
-/

namespace Submission.Lib.BR3PacketCut

open scoped BigOperators

/-- Independently chosen output tests obey the same isotropic coherence
bound whenever their atom/test entries and their counts have common bounds. -/
theorem finite_coherence_of_entry_bound
    {O T : Type*} (sites : Finset O) (atoms : Finset T)
    (A : O → T → ℂ) (c : T → ℂ)
    {alpha N G E : ℝ} (halpha : 0 ≤ alpha) (hN : 0 ≤ N) (hE : 0 ≤ E)
    (hentry : ∀ o ∈ sites, ∀ t ∈ atoms, ‖A o t‖ ≤ alpha)
    (hatoms : (atoms.card : ℝ) ≤ N) (hsites : (sites.card : ℝ) ≤ G)
    (henergy : (∑ t ∈ atoms, ‖c t‖ ^ 2) ≤ E) :
    (∑ o ∈ sites, ‖∑ t ∈ atoms, c t * A o t‖ ^ 2) ≤ G * N * alpha ^ 2 * E := by
  have hpoint (o : O) (ho : o ∈ sites) :
      ‖∑ t ∈ atoms, c t * A o t‖ ^ 2 ≤ N * alpha ^ 2 * E := by
    have hnorm : ‖∑ t ∈ atoms, c t * A o t‖ ≤
        ∑ t ∈ atoms, ‖c t‖ * ‖A o t‖ := by
      simpa only [norm_mul] using norm_sum_le atoms (fun t => c t * A o t)
    have hASq : (∑ t ∈ atoms, ‖A o t‖ ^ 2) ≤ (atoms.card : ℝ) * alpha ^ 2 := by
      calc
        _ ≤ ∑ t ∈ atoms, alpha ^ 2 := Finset.sum_le_sum fun t ht =>
          pow_le_pow_left₀ (norm_nonneg _) (hentry o ho t ht) 2
        _ = _ := by simp
    calc
      _ ≤ (∑ t ∈ atoms, ‖c t‖ * ‖A o t‖) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun t _ =>
          mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hnorm
      _ ≤ (∑ t ∈ atoms, ‖c t‖ ^ 2) * ∑ t ∈ atoms, ‖A o t‖ ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq atoms (fun t => ‖c t‖) (fun t => ‖A o t‖)
      _ ≤ E * ((atoms.card : ℝ) * alpha ^ 2) :=
        mul_le_mul henergy hASq (Finset.sum_nonneg fun t _ => sq_nonneg _) hE
      _ ≤ E * (N * alpha ^ 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hatoms (sq_nonneg _)) hE
      _ = _ := by ring
  calc
    _ ≤ ∑ _o ∈ sites, N * alpha ^ 2 * E := Finset.sum_le_sum hpoint
    _ = (sites.card : ℝ) * (N * alpha ^ 2 * E) := by simp
    _ ≤ G * (N * alpha ^ 2 * E) := mul_le_mul_of_nonneg_right hsites
      (mul_nonneg (mul_nonneg hN (sq_nonneg _)) hE)
    _ = _ := by ring

/-- In packet depth units the entry estimate, candidate count, coefficient
mass bin, and bounded output fiber give the exponent
`2*h - k - 2*theta - 2*xi` of isotropic coherence. -/
theorem isotropic_coherence_depth_bound
    {O T : Type*} (sites : Finset O) (atoms : Finset T)
    (A : O → T → ℂ) (c : T → ℂ)
    {e C0 C1 C2 h k theta xi m : ℝ}
    (he : 0 < e) (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1) (hm : 0 ≤ m)
    (hentry : ∀ o ∈ sites, ∀ t ∈ atoms, ‖A o t‖ ≤ C0 * e ^ h)
    (hatoms : (atoms.card : ℝ) ≤ C1 * e ^ (-k - 2 * theta - xi))
    (hsites : (sites.card : ℝ) ≤ C2)
    (henergy : (∑ t ∈ atoms, ‖c t‖ ^ 2) ≤ e ^ (-xi) * (atoms.card : ℝ) * m) :
    (∑ o ∈ sites, ‖∑ t ∈ atoms, c t * A o t‖ ^ 2) ≤
      C2 * C1 * C0 ^ 2 * e ^ (2 * h - k - 2 * theta - 2 * xi) *
        (atoms.card : ℝ) * m := by
  have hraw := finite_coherence_of_entry_bound sites atoms A c
    (mul_nonneg hC0 (Real.rpow_pos_of_pos he _).le)
    (mul_nonneg hC1 (Real.rpow_pos_of_pos he _).le)
    (mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos he _).le (Nat.cast_nonneg _)) hm)
    hentry hatoms hsites henergy
  have hpow : e ^ (-k - 2 * theta - xi) * (e ^ h) ^ 2 * e ^ (-xi) =
      e ^ (2 * h - k - 2 * theta - 2 * xi) := by
    rw [← Real.rpow_natCast (e ^ h) 2, ← Real.rpow_mul he.le,
      ← Real.rpow_add he, ← Real.rpow_add he]
    congr 1
    ring
  calc
    _ ≤ C2 * (C1 * e ^ (-k - 2 * theta - xi)) * (C0 * e ^ h) ^ 2 *
        (e ^ (-xi) * (atoms.card : ℝ) * m) := hraw
    _ = C2 * C1 * C0 ^ 2 *
        (e ^ (-k - 2 * theta - xi) * (e ^ h) ^ 2 * e ^ (-xi)) *
        (atoms.card : ℝ) * m := by ring
    _ = _ := by rw [hpow]

end Submission.Lib.BR3PacketCut
