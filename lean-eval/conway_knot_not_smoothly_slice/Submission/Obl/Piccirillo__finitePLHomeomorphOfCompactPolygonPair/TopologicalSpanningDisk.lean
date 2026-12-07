import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.FramedNeatDisk
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CompressionFrontiers
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.PolygonNeatDisk
import Submission.Obl.Piccirillo__existsZeroFraming

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

open Set Function Metric LeanEval.KnotTheory
open Submission.Lib.KnotMotion
open Submission.Lib.RoundTubeGeometry (squareAngle)
open Submission.Obl.Piccirillo__fillModelSolidTorusBoundary (Square Disk includeSquare)
open Submission.Obl.Piccirillo__projectVertexStep (range_polygon_parameter)

private theorem image_round_rim {Y : Type*} (f : Compression.RoundDisk → Y) :
    range (fun z : Circle => f (Compression.roundRim z)) = f '' {z | ‖z.val‖ = 1} := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨Compression.roundRim z,Circle.norm_coe z,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨⟨z.val,mem_sphere_zero_iff_norm.mpr hz⟩,rfl⟩

/-- A topological spanning disk of a simple polygon in an open three-dimensional
region gives a finite simplicial spanning disk in the same region, using descent
for essential neat disks. -/
theorem triangulated_disk_in_open_of_descent (descent : Compression.NeatDiskDescent)
    (P : PLKnot) (simple : P.IsSimple) {W : Set R3} (ow : IsOpen W)
    (d : C(Compression.RoundDisk,R3)) (di : Injective d) (dw : range d ⊆ W)
    (edge : d '' {z | ‖z.val‖ = 1} = P.image) : TriangulatedDiskIn P W := by
  have pw : P.image ⊆ W := edge ▸ (image_subset_range d _).trans dw
  obtain ⟨J,H,C,_,cw,off,move,_,transfer⟩ := polygon_neat_disk_in_open P simple ow pw
  have ch : Continuous (H.H 1) := H.continuous.comp (continuous_const.prodMk continuous_id)
  have ih : Injective (H.H 1) := (show LeftInverse (H.Hinv 1) (H.H 1) from H.inv_left 1).injective
  have stay : MapsTo (H.H 1) W W := by
    intro x hx
    by_contra out
    have same : H.H 1 x = x := ih (off (fun z => out (cw z)))
    exact out (same.symm ▸ hx)
  obtain ⟨e,_,rim⟩ := Compression.roundDisk_chart_of_rim squareAngle
  let v : C(Disk,R3) := ⟨H.H 1 ∘ d ∘ e,ch.comp (d.continuous.comp e.continuous)⟩
  have vrim : range (fun z : Square => v (includeSquare z)) = range J.curve := by
    have eq : (fun z : Square => v (includeSquare z)) =
        (fun z : Circle => (H.H 1 ∘ d) (Compression.roundRim z)) ∘ squareAngle :=
      funext fun z => congrArg (H.H 1 ∘ d) (rim z)
    rw [eq,squareAngle.surjective.range_comp,image_round_rim,image_comp,edge,
      ←range_polygon_parameter P,←range_comp]
    exact congrArg range (funext move)
  obtain ⟨t,ht⟩ := Submission.Piccirillo.existsZeroFraming J
  obtain ⟨ρ,sρ,_,reg,D,K,inside,mark,M,cont,der,first,last,swept⟩ :=
    Compression.neat_spanning_disk_in_open ht ow v (ih.comp (di.comp e.injective))
      (range_subset_iff.mpr (fun x => stay (dw (mem_range_self (e x))))) vrim
      terminal_spherical_frontiers descent
  exact transfer D.disk ρ D.disk.continuous D.injective sρ reg D.contact
    (neat_charts_on_physical_region id injective_id ρ D.disk D.chart) inside M cont der
    (first.trans (mark.symm.trans (image_round_rim D.disk))) last
    (fun t s => swept t (mem_range_self s))

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
