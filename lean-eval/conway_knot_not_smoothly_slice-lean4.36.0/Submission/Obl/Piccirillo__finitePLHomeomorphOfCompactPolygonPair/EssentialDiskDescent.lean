import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O308.CrossingConnected
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MarkedDiskOperations
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.DescentPlaneInput
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SurgeryPlanarInput

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

open Set Function SmoothDisk
open SmoothDisk.Source.Obl.hs_double_cover_embedded_disk_descent
open scoped ContDiff

/-- An essential neat disk descends across a two-sheeted cover. When its
projected rim has self-intersections, surgery on a boundary arc selects a new
essential curve. Circles in the interior preserve every original boundary value. -/
theorem essential_disk_of_double_cover {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {p : X → Y} {q : Y → E} {ρ : E → ℝ} (hq : IsLocalHomeomorph q)
    (cover : IsCoveringMapOn p (range p)) (two : ∀ y ∈ range p, Nat.card ↥(p ⁻¹' {y}) = 2)
    (smooth : ContDiff ℝ ∞ ρ) (regular : ∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0)
    (up : LevelDisk (q ∘ p) ρ) : LevelDisk q ρ := by
  letI : PlaneOpenImage := descent_plane_open_image
  letI : CircleSurgery.PlaneGeometry.JordanTheorems := circle_surgery_jordan_theorems
  apply descent_of_normal_position_and_reduction hq cover two _ _ up
  · intro d hd
    exact SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position.exists_good_normalCrossings
      (requireEssential := true) hq smooth regular hd
  · intro d hd multi
    by_cases circle : ∃ zw : collisionPairs id d, ∀ v ∈ connectedComponent zw, ‖(v.val.1 : ℂ)‖ < 1
    · have gd : NeatImmersion q ρ d := ⟨hd.1.1,hd.1.2.1,hd.1.2.2.2⟩
      obtain ⟨e,geom,norm,fix,less⟩ := CircleSurgery.interior_circle_reduction hq smooth.continuous gd hd.2.1 circle
      have essential : Essential q ρ e := by
        rintro ⟨cap,edge⟩
        exact hd.1.2.2.1 ⟨cap,fun z hz => (edge z hz).trans (congrArg q (fix hz))⟩
      exact ⟨e,finiteDiagram_of_normalCrossings hq ⟨geom.1,geom.2.1,essential,geom.2.2⟩ norm,less⟩
    · obtain ⟨e,geom,norm,less⟩ :=
        ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.arc_reduction hq smooth hd.1 hd.2.1 circle multi
      exact ⟨e,finiteDiagram_of_normalCrossings hq geom norm,less⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
