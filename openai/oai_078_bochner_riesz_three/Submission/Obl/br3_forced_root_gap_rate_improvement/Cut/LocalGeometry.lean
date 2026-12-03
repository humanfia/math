-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/LocalGeometry.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o084, session x0308, branch x0308,
commit 162ca00bc3fea4eadfd3db04bc2998dc5f33a53a, file Submission/Obl/br3_gevrey_unit_population_moment/Packet/LocalGeometry.lean.
Earlier source attributions are preserved below; the packet model is imported
from accepted o110 through aliases, without copying its structures.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.Atoms
import Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.Packet

/-!
Actual finite root superpositions satisfy the support and square-integrability
inputs of the uniform local decomposition. The individual packet facts are
imported from the accepted o043 packet library.
-/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open MeasureTheory
open scoped BigOperators

/-- The local synthesis convention is the accepted packet convention with
conjugated analysis window. -/
theorem rootAtom_as_packet (lam s : ℝ) (Φ : ℝ → E2 → E2 → ℝ)
    (V X : E2) (η : E2 → ℂ) :
    rootAtom lam s Φ V X η =
      Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.Packet.packet
        Φ lam (1 / 2) s V X (fun v => star (η v)) := by
  funext v
  simp [rootAtom, Submission.Obl.br3_mixed_packet_decay_and_tails.atom,
    Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.Packet.packet, mul_assoc]

/-- Exact support of one physical synthesis atom. -/
theorem rootAtom_eq_zero {lam s R : ℝ} {Φ : ℝ → E2 → E2 → ℝ} {V X : E2}
    {η : E2 → ℂ} (hs : 0 < s) (hη : ∀ z, η z ≠ 0 → ‖z‖ ≤ R)
    {v : E2} (hv : R * s < ‖v - V‖) : rootAtom lam s Φ V X η v = 0 := by
  rw [rootAtom_as_packet]
  apply Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.Packet.packet_eq_zero hs
    (fun z hz => hη z (by simpa using hz)) hv

/-- A population with centers in a localizer velocity cell has bounded
physical support at that cell's scale, for every subset and coefficients. -/
theorem rootSynthesis_local_support {n : ℕ} (F : Finset (Fin n))
    (lam s : ℝ) (Φ : ℝ → E2 → E2 → ℝ) (V X : Fin n → E2)
    (η : Fin n → E2 → ℂ) (co : Fin n → ℂ)
    {sv R K : ℝ} (hs : 0 < s) (hsv : s ≤ sv) (hR : 0 ≤ R) (VJ : E2)
    (hcenters : ∀ i ∈ F, ‖V i - VJ‖ ≤ K * sv)
    (hwindow : ∀ i ∈ F, ∀ z, η i z ≠ 0 → ‖z‖ ≤ R) :
    ∀ v, (∑ i ∈ F, co i * rootAtom lam s Φ (V i) (X i) (η i) v) ≠ 0 →
      ‖v - VJ‖ ≤ (K + R) * sv := by
  intro v hv
  obtain ⟨i, hi, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
  have hdist : ‖v - V i‖ ≤ R * s := by
    by_contra! hfar
    have hz : rootAtom lam s Φ (V i) (X i) (η i) v = 0 :=
      rootAtom_eq_zero hs (hwindow i hi) hfar
    exact hterm (by rw [hz, mul_zero])
  calc
    _ = ‖(v - V i) + (V i - VJ)‖ := by congr 1; abel
    _ ≤ ‖v - V i‖ + ‖V i - VJ‖ := norm_add_le _ _
    _ ≤ R * s + K * sv := add_le_add hdist (hcenters i hi)
    _ ≤ (K + R) * sv := by nlinarith

/-- Square-integrability of one actual root atom follows from accepted
packet compact support and continuity, with no coefficient restrictions. -/
theorem memLp_rootAtom {ζ : E2 → E2 → E2} {Φ : ℝ → E2 → E2 → ℝ}
    (hgrad : ∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ x v,
      HasGradientAt (Φ c x) (ζ v (x - c • v)) v)
    (lam : ℝ) {s R : ℝ} (hs : 0 < s) (V X : E2) {η : E2 → ℂ}
    (hη : Continuous η) (hsupp : ∀ z, η z ≠ 0 → ‖z‖ ≤ R) :
    MemLp (rootAtom lam s Φ V X η) 2 volume := by
  rw [rootAtom_as_packet]
  exact Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.Packet.memLp_packet
    (by norm_num) hgrad lam hs V X (Complex.continuous_conj.comp hη)
    (fun z hz => hsupp z (by simpa using hz)) 2

/-- Every finite root superposition is a valid L2 input for the next cut. -/
theorem memLp_rootSynthesis {n : ℕ} (F : Finset (Fin n))
    {ζ : E2 → E2 → E2} {Φ : ℝ → E2 → E2 → ℝ}
    (hgrad : ∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ x v,
      HasGradientAt (Φ c x) (ζ v (x - c • v)) v)
    (lam : ℝ) {s R : ℝ} (hs : 0 < s) (V X : Fin n → E2)
    (η : Fin n → E2 → ℂ) (co : Fin n → ℂ)
    (hη : ∀ i ∈ F, Continuous (η i))
    (hsupp : ∀ i ∈ F, ∀ z, η i z ≠ 0 → ‖z‖ ≤ R) :
    MemLp (fun v => ∑ i ∈ F, co i * rootAtom lam s Φ (V i) (X i) (η i) v) 2 volume := by
  apply memLp_finsetSum
  intro i hi
  exact (memLp_rootAtom hgrad lam hs (V i) (X i) (hη i hi) (hsupp i hi)).const_mul (co i)

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
