-- Adapted from this LOT tree, o154/x0408 at f8aa8bb, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/MarkedZeroFiber.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.RelativeCoordinates
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SmoothRelative

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set Metric Filter LeanEval.KnotTheory
open scoped Topology
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Lib.RelativeDiskApproximation (polyhedral_neighborhood)

/-- A normal coordinate pair can be made globally PL without creating zeros
in a given compact shell. Every original zero keeps its full coordinate germ. -/
theorem preserve_normal_zero_fiber (f : R3 → R3) (cf : Continuous f) (π : R3 →L[ℝ] ℂ)
    {S : Set R3} (cS : IsCompact S) (pl : ∀ x ∈ S, π (f x) = 0 → PLAt f x) :
    ∃ Q : R3 → ℂ, Continuous Q ∧ Formulas Q ∧ ∀ x ∈ S,
      (Q x = 0 ↔ π (f x) = 0) ∧ (π (f x) = 0 → Q =ᶠ[𝓝 x] π ∘ f) := by
  let u := π ∘ f
  have cu : Continuous u := π.continuous.comp cf
  let C := S ∩ u ⁻¹' {0}
  have cC : IsCompact C := cS.inter_right (isClosed_singleton.preimage cu)
  obtain ⟨D,cD,_,contains,good⟩ := polyhedral_neighborhood cC (isOpen_PLAt f)
    (fun x hx => pl x hx.1 hx.2)
  let R := S \ interior D
  have cR : IsCompact R := cS.inter_right isOpen_interior.isClosed_compl
  have away : (0:ℂ) ∉ u '' R := by
    rintro ⟨x,hx,zero⟩
    exact hx.2 (contains ⟨hx.1,zero⟩)
  obtain ⟨δ,hδ,sep⟩ := Metric.mem_nhds_iff.mp ((cR.image cu).isClosed.isOpen_compl.mem_nhds away)
  obtain ⟨η,hη,close⟩ := Metric.uniformContinuous_iff.mp π.uniformContinuous δ hδ
  obtain ⟨p,W,cp,Fp,oW,wide,eq,sm⟩ := relative_coordinate_approximation cS cD f cf good hη
  let Q := π ∘ p
  have retained {x : R3} (hx : x ∈ D) : Q =ᶠ[𝓝 x] u :=
    (eq.eventuallyEq_of_mem (oW.mem_nhds (wide hx))).fun_comp π
  refine ⟨Q,π.continuous.comp cp,(Formulas.affine π.toLinearMap.toAffineMap).comp Fp,fun x hx => ?_⟩
  have cap (zero : u x = 0) : x ∈ D := interior_subset (contains ⟨hx,zero⟩)
  refine ⟨⟨fun zero => ?_,fun zero => (retained (cap zero)).eq_of_nhds.trans zero⟩,
    fun zero => retained (cap zero)⟩
  by_cases marked : x ∈ interior D
  · exact (retained (interior_subset marked)).eq_of_nhds.symm.trans zero
  · have sm' : dist (Q x) (u x) < δ := close (sm x hx)
    rw [zero,dist_comm] at sm'
    exact (sep sm' (mem_image_of_mem u (show x ∈ R from ⟨hx,marked⟩))).elim

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
