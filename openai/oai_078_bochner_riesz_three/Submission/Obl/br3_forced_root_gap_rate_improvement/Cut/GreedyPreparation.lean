-- Adapted from this LOT tree, obligation o150, session x0544, commit efa73002897fdee513320b451e3705ffa95f814b
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/GreedyPreparation.lean
-- Earlier attributions retained; native o110 model unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CurrentIsotropic
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.GeometricClasses

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators

namespace FiniteCut.GreedyCoefficientClasses

noncomputable def encodedTag {n nm ng : ℕ} {V X : Fin n → E2} {co : Fin n → ℂ}
    {ε ℓ γ H ξ : ℝ}
    (M : GreedyCoefficientClasses V X co Finset.univ ε ℓ γ H ξ nm ng)
    (i : Fin n) : Fin (Fintype.card (Fin nm × Fin ng)) :=
  (Fintype.equivFin (Fin nm × Fin ng)) (M.tag i)

theorem encodedTag_fiber {n nm ng : ℕ} {V X : Fin n → E2} {co : Fin n → ℂ}
    {ε ℓ γ H ξ : ℝ}
    (M : GreedyCoefficientClasses V X co Finset.univ ε ℓ γ H ξ nm ng)
    (j : Fin (Fintype.card (Fin nm × Fin ng))) :
    Finset.univ.filter (fun i => M.encodedTag i = j) =
      M.whole ((Fintype.equivFin (Fin nm × Fin ng)).symm j) := by
  classical
  rw [M.whole_eq_filter]
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, encodedTag,
    Equiv.apply_eq_iff_eq_symm_apply]

end FiniteCut.GreedyCoefficientClasses

namespace Cut.GeometricCutFamily.CurrentWinnerData

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  {F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H}
  {k : ℕ} {D : Fin k → Aperture} {Ω : Type*} [Fintype Ω]
  {x : ExtendedLaw S D Ω} {R : F.CurrentRefinement x} {q : ℕ}
  {prep : ∀ j : GeometricIndex S r bstar, Fin (F.localSystem j).n → Fin q}
  (W : F.CurrentWinnerData x R prep) {γ ξ : ℝ} {nm ng : ℕ}
  (M : ∀ j : GeometricIndex S r bstar,
    FiniteCut.GreedyCoefficientClasses (F.localSystem j).V (F.localSystem j).X
      (F.localSystem j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ nm ng)
  (tag : (GeometricIndex S r bstar × Fin q) → Fin nm × Fin ng) (K : ℝ)

/-- The supplied root certificate differs from the actual cap comparison
by precisely its mesh and fixed-radius cost. -/
theorem composition_root_gap (hS : S.InClass B)
    (a : Fin (W.composition M tag K).nJ) :
    ((W.composition M tag K).loc a).rootBound - (W.composition M tag K).A a =
      ξ + (1 / 2 : ℝ) * Real.log ((⌈B'.R⌉₊ : ℝ) ^ 4) / S.ℓ := by
  have hell : 0 < S.ℓ := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.ell_pos hS
  let j := (Fintype.equivFin (GeometricIndex S r bstar × Fin q)).symm a
  change ((Real.log (W.retained j).card +
    (3 / 2 : ℝ) * Real.log ((M j.1).mass (tag j).1) +
    (1 / 2 : ℝ) * (((tag j).2.val : ℝ) * ξ + 2 * ξ) * S.ℓ +
    (1 / 2 : ℝ) * Real.log ((⌈B'.R⌉₊ : ℝ) ^ 4)) / S.ℓ) -
    (Real.log (W.retained j).card / S.ℓ +
    (3 / 2 : ℝ) * (Real.log ((M j.1).mass (tag j).1) / S.ℓ) +
    (((tag j).2.val : ℝ) * ξ) / 2) = _
  field_simp [hell.ne']
  <;> ring

theorem composition_root_lower (hS : S.InClass B) (hξ : 0 ≤ ξ) (hR : 1 ≤ B'.R)
    (a : Fin (W.composition M tag K).nJ) :
    (W.composition M tag K).A a ≤ ((W.composition M tag K).loc a).rootBound := by
  have hell : 0 < S.ℓ := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.ell_pos hS
  have hceil : (1 : ℝ) ≤ (⌈B'.R⌉₊ : ℝ) := hR.trans (Nat.le_ceil _)
  have hlog : 0 ≤ Real.log ((⌈B'.R⌉₊ : ℝ) ^ 4) :=
    Real.log_nonneg (one_le_pow₀ hceil)
  have hnonneg : 0 ≤ ξ + (1 / 2 : ℝ) * Real.log ((⌈B'.R⌉₊ : ℝ) ^ 4) / S.ℓ :=
    add_nonneg hξ (div_nonneg (mul_nonneg (by norm_num) hlog) hell.le)
  have hid := W.composition_root_gap M tag K hS a
  linarith

end Cut.GeometricCutFamily.CurrentWinnerData

end Submission.Obl.br3_forced_root_gap_rate_improvement
