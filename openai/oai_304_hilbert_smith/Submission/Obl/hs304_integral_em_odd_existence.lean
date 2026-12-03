import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_integral_em_odd_existence.Cells.Tower
import Submission.Obl.hs304_integral_em_odd_existence.Cells.Basepoint
import Submission.Obl.hs304_first_nonzero_hurewicz
import Submission.Obl.hs304_sphere_telescope_lower_connectivity
import Submission.Seed.HSPort.hs_newman.Degree
import Submission.Lib.HS304HomotopyMaps
set_option linter.unusedVariables false

/-!
# `Submission.hs304_integral_em_odd_existence`

An Eilenberg–MacLane space `K(ℤ, n)` for `n = 2j+3`: kill the homotopy groups of the sphere
`Sⁿ` above `n` by attaching cells (`Cells/Tower.lean`). The lower groups vanish because they
do for `Sⁿ` (o043), the degree-`n` group is `ℤ` by the first nonzero Hurewicz theorem (o045)
and `Hₙ(Sⁿ) ≅ ℤ` (seed degree API), and base points are moved along paths
(`Cells/Basepoint.lean`).
-/

namespace Submission.Obl.hs304_integral_em_odd_existence

open Submission.Lib.HS304LocalInterfaces

theorem em_odd_existence (j : ℕ) : ∃ Y : TopCat.{0}, SimplyConnectedSpace Y ∧
    (∀ y : Y, Nonempty (HomotopyGroup.Pi (2 * j + 3) Y y ≃* Multiplicative ℤ)) ∧
    (∀ (m : ℕ) (y : Y), m + 2 ≠ 2 * j + 3 → Subsingleton (HomotopyGroup.Pi (m + 2) Y y)) := by
  let S : TopCat.{0} := TopCat.of (Sphere (2 * j + 3))
  have hPC : PathConnectedSpace S :=
    Submission.Obl.hs304_sphere_telescope_lower_connectivity.spherePathConnectedSpace
      (2 * j + 3) (by omega)
  have hT1 : T1Space S := inferInstanceAs (T1Space (Sphere (2 * j + 3)))
  let x₀ : S := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨Y, f, hPCY, hbij, habove⟩ := exists_kill_above (2 * j + 3) S x₀
  have hSlow : ∀ (y : S) (m : ℕ), m < 2 * j + 3 → Subsingleton (HomotopyGroup.Pi m S y) :=
    fun y m hm =>
      Submission.Obl.hs304_sphere_telescope_lower_connectivity.sphere_lower_pi_subsingleton hm y
  have hlow : ∀ d, d < 2 * j + 3 → Subsingleton (HomotopyGroup.Pi d Y (f x₀)) := by
    intro d hd
    have := hSlow x₀ d hd
    exact (hbij d hd.le).2.subsingleton
  have hall : ∀ (d : ℕ) (y : Y), d ≠ 2 * j + 3 → Subsingleton (HomotopyGroup.Pi d Y y) := by
    intro d y hd
    apply pi_subsingleton_of_pathConnected (f x₀) _ y
    rcases lt_or_gt_of_ne hd with h | h
    · exact hlow d h
    · exact habove d h
  have hsc : SimplyConnectedSpace Y :=
    Submission.Obl.hs304_first_nonzero_hurewicz.simplyConnected_of_pi_one
      (fun y => hall 1 y (by omega))
  refine ⟨Y, hsc, ?_, fun m y hm => hall (m + 2) y hm⟩
  intro y
  have hπY : ∀ (y : Y) (m : ℕ), 0 < m → m < 2 * j + 1 + 2 →
      Subsingleton (HomotopyGroup.Pi m Y y) := fun y m _ hm => hall m y (by omega)
  have hπS : ∀ (y : S) (m : ℕ), 0 < m → m < 2 * j + 1 + 2 →
      Subsingleton (HomotopyGroup.Pi m S y) := fun y m _ hm => hSlow y m hm
  obtain ⟨e1⟩ := Submission.hs304_first_nonzero_hurewicz (2 * j + 1) Y
    hPCY hπY y
  obtain ⟨e2⟩ := Submission.hs304_first_nonzero_hurewicz (2 * j + 1) Y
    hPCY hπY (f x₀)
  obtain ⟨e4⟩ := Submission.hs304_first_nonzero_hurewicz (2 * j + 1) S
    hPC hπS x₀
  let e3 : HomotopyGroup.Pi (2 * j + 3) S x₀ ≃* HomotopyGroup.Pi (2 * j + 3) Y (f x₀) :=
    MulEquiv.ofBijective (Submission.Lib.HS304HomotopyMaps.inducedMapHom (2 * j + 2) x₀ f)
      (hbij (2 * j + 3) le_rfl)
  let e5 := Submission.Seed.HSPort.hs_newman.sphereHomologyCoordinate (2 * j + 2)
  exact ⟨e1.trans (e2.symm.trans (e3.symm.trans
    (e4.trans (AddEquiv.toMultiplicative e5.toAddEquiv))))⟩

end Submission.Obl.hs304_integral_em_odd_existence

theorem Submission.hs304_integral_em_odd_existence : ∀ j : ℕ, ∃ Y : TopCat.{0}, SimplyConnectedSpace Y ∧ (∀ y : Y, Nonempty (HomotopyGroup.Pi (2 * j + 3) Y y ≃* Multiplicative ℤ)) ∧ (∀ (m : ℕ) (y : Y), m + 2 ≠ 2 * j + 3 → Subsingleton (HomotopyGroup.Pi (m + 2) Y y)) := by
  intro j
  exact Submission.Obl.hs304_integral_em_odd_existence.em_odd_existence j
