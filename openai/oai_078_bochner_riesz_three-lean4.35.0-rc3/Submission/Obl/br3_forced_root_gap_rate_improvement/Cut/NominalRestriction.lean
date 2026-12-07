-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/NominalRestriction.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o084, session x0308, branch x0308,
commit 4aa12881fed00aaddda58f2018e8681590c62b22, file Submission/Obl/br3_gevrey_unit_population_moment/Packet/NominalRestriction.lean.
The packet model is imported from accepted o110 via aliases.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.Restriction
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.NominalGrid
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.UniformNominalCut

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

theorem PacketSystem.restrictObservations_input (S : PacketSystem) {m : ℕ} (obs : Fin m → Fin S.m) :
    ((PacketSystem.restrictObservations S) obs).input = S.input := rfl

theorem PacketSystem.restrictObservations_pairing (S : PacketSystem) {m : ℕ} (obs : Fin m → Fin S.m)
    (O : Fin m) (f : E2 → ℂ) :
    ((PacketSystem.restrictObservations S) obs).pairing O f = S.pairing (obs O) f := rfl

/-- Restricting the ACTUAL observations to one nominal grid cell supplies
ALL geometric inputs of the uniform cut factory. The original input and
physical tests are literally unchanged, including for later subfamilies. -/
theorem nominal_grid_restriction_geometry {S : PacketSystem} {B : ClassBounds}
    (hS : S.InClass B) {m : ℕ} (obs : Fin m → Fin S.m) (hobs : Function.Injective obs)
    (r bstar : ℝ) (hr : 0 ≤ r) (hb : 0 ≤ bstar) (j : LocalizerGridLabel)
    (hcell : ∀ O, nominalGridLocalizerLabel S.ε r (S.ε ^ bstar)
      (S.c (obs O)) (S.W (obs O)) (S.Y (obs O)) = j) :
    let T := (PacketSystem.restrictObservations S) obs
    let Cr := nominalGridAnchor S.ε r j.1
    let V := gridLocalizerVelocity (S.ε ^ bstar) j
    let X := nominalGridLocalizerPosition S.ε r (S.ε ^ bstar) j
    T.InClass B ∧ Cr ∈ Set.Icc (S.ε ^ r / 2) (1 - S.ε ^ r / 2) ∧
      (∀ O, nominalLocalTime (T.ε ^ r) Cr (T.c O) ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ O, ‖nominalLocalVelocity (T.ε ^ bstar) V (T.W O)‖ ≤ systemCutRadius B) ∧
      (∀ O, ‖nominalLocalPosition (T.ε ^ bstar) (T.ε ^ r) Cr V X (T.c O) (T.Y O)‖ ≤ systemCutRadius B) := by
  have hsv : 0 < S.ε ^ bstar := Real.rpow_pos_of_pos hS.1 _
  have hCr := NominalAnchor.containedAnchor_mem (Real.rpow_le_one hS.1.le hS.2.1.le hr)
    (TimeBoxes.center (TimeBoxes.exponent S.ε r) j.1)
  have hgeom (O : Fin m) := nominalGridLocalizer_site_bounds hS.1 hS.2.1.le hr hsv
    (hS.2.2.2.2.2.2.2.2.2.2.2.2.2 (obs O)).1 (S.W (obs O)) (S.Y (obs O))
  have hg (O : Fin m) :
      nominalLocalTime (S.ε ^ r) (nominalGridAnchor S.ε r j.1) (S.c (obs O)) ∈ Set.Icc (0 : ℝ) 1 ∧
      ‖nominalLocalVelocity (S.ε ^ bstar) (gridLocalizerVelocity (S.ε ^ bstar) j) (S.W (obs O))‖ ≤ 2 ∧
      ‖nominalLocalPosition (S.ε ^ bstar) (S.ε ^ r) (nominalGridAnchor S.ε r j.1)
        (gridLocalizerVelocity (S.ε ^ bstar) j) (nominalGridLocalizerPosition S.ε r (S.ε ^ bstar) j)
        (S.c (obs O)) (S.Y (obs O))‖ ≤ 3 := by
    have hh := (hgeom O).2
    simpa only [hcell O] using hh
  exact ⟨PacketSystem.restrictObservations_inClass hS obs hobs, hCr, fun O => (hg O).1,
    fun O => (hg O).2.1.trans ((by norm_num : (2 : ℝ) ≤ 3).trans (le_max_right _ _)),
    fun O => (hg O).2.2.trans (le_max_right _ _)⟩

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
