import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.GeometricClock
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.GeometricFamily
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.GeometricSamples

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.GeometricCutFamily

open scoped BigOperators Classical

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  (F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H)

set_option backward.isDefEq.respectTransparency false in
/-- Every occupied geometric localizer has positive actual root energy
when every physical observation has the original-energy floor. Numerical
classes need not be occupied for this conclusion. -/
theorem local_energy_pos_of_physical_floor (he : 0 < S.ε)
    (henergy : 0 < ∑ i, ‖S.co i‖ ^ 2)
    (hfloor : ∀ O, S.ε ^ floorPower * (∑ i, ‖S.co i‖ ^ 2) ≤ S.mass O)
    (geo : GeometricIndex S r bstar) :
    0 < ∑ i, ‖(F.localSystem geo).co i‖ ^ 2 := by
  obtain ⟨O, hO⟩ := geometricLabel_exists_site S r bstar geo
  have htag : geometricTag S r bstar O = geo :=
    geometricLabel_injective S r bstar ((geometricLabel_tag S r bstar O).trans hO.symm)
  let o := geometricSite S r bstar geo O
  have hrec : fiberObservation (geometricTag S r bstar) geo o = O :=
    geometricSite_recover S r bstar geo O htag
  have hf : S.ε ^ floorPower * (∑ i, ‖S.co i‖ ^ 2) ≤
      (PacketSystem.fiberSystem S (geometricTag S r bstar) geo).mass o := by
    change _ ≤ S.mass (fiberObservation (geometricTag S r bstar) geo o)
    rw [hrec]
    exact hfloor O
  have hm := F.mass_comparison geo o hf
  change S.mass (fiberObservation (geometricTag S r bstar) geo o) ≤
    4 * (F.localSystem geo).mass o at hm
  rw [hrec] at hm
  have hp : 0 < S.mass O := (mul_pos (Real.rpow_pos_of_pos he _) henergy).trans_le (hfloor O)
  have hlocal : 0 < (F.localSystem geo).mass o := by linarith only [hp, hm]
  exact Submission.Obl.br3_packet_preliminary_rate.PacketSystem.energy_pos_of_mass_pos hlocal

theorem local_source_nonempty_of_physical_floor (he : 0 < S.ε)
    (henergy : 0 < ∑ i, ‖S.co i‖ ^ 2)
    (hfloor : ∀ O, S.ε ^ floorPower * (∑ i, ‖S.co i‖ ^ 2) ≤ S.mass O)
    (geo : GeometricIndex S r bstar) : Nonempty (Fin (F.localSystem geo).n) := by
  have hp := F.local_energy_pos_of_physical_floor he henergy hfloor geo
  obtain ⟨i, _, _⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun i _ => sq_nonneg ‖(F.localSystem geo).co i‖)).mp hp
  exact ⟨i⟩

theorem local_site_nonempty (geo : GeometricIndex S r bstar) :
    Nonempty (Fin (F.localSystem geo).m) := by
  obtain ⟨O, _⟩ := geometricLabel_exists_site S r bstar geo
  exact ⟨geometricSite S r bstar geo O⟩

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.GeometricCutFamily
