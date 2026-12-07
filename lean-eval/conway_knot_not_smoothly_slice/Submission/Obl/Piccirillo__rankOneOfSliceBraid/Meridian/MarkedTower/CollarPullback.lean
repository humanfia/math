-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/CollarPullback.lean.
-- Adapted from o150/x0392 at 715ed45, CollarPullback.lean.
import Submission.Lib.LiftedPolyhedra

open Set Function Topology
open Submission.Lib.LiftedPolyhedra.MarkedWeights

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower

/-- Pull the collar, deformation, and interior homotopy equivalence back to
the parameter space of a marked patch. -/
theorem pullback_collared_neighborhood {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] (e : X ≃ₜ Y) {S U : Set Y} (N : CollaredNeighborhood S U) :
    ∃ P : CollaredNeighborhood (e ⁻¹' S) (e ⁻¹' U), P.carrier = e ⁻¹' N.carrier := by
  let B := e ⁻¹' N.carrier
  let g : B ≃ₜ N.carrier := e.subtype (fun _ => Iff.rfl)
  let d : (e ⁻¹' N.collarDomain) ≃ₜ N.collarDomain := e.subtype (fun _ => Iff.rfl)
  let fr : frontier B ≃ₜ frontier N.carrier :=
    e.subtype (fun x => (congrArg (x ∈ ·) (e.preimage_frontier N.carrier).symm).to_iff)
  let r : (e ⁻¹' S) ≃ₜ S := e.subtype (fun _ => Iff.rfl)
  let i : interior B ≃ₜ interior N.carrier :=
    e.subtype (fun x => (congrArg (x ∈ ·) (e.preimage_interior N.carrier).symm).to_iff)
  let level := ((fr.prodCongr (Homeomorph.refl (Ioo (0:ℝ) 1))).trans N.collar).trans d.symm
  obtain ⟨v,hv⟩ := N.interiorEquiv
  let P : CollaredNeighborhood (e ⁻¹' S) (e ⁻¹' U) := {
    carrier := B
    compact := e.isCompact_preimage.mpr N.compact
    contains := (e.preimage_interior N.carrier) ▸ preimage_mono N.contains
    within := preimage_mono N.within
    deform := fun z => g.symm (N.deform (z.1,g z.2))
    continuous_deform := g.symm.continuous.comp (N.continuous_deform.comp
      (continuous_fst.prodMk (g.continuous.comp continuous_snd)))
    at_zero := fun z => by rw [N.at_zero,g.symm_apply_apply]
    at_one := fun z => by
      change e (e.symm (N.deform (1,g z)).val) ∈ S
      rw [e.apply_symm_apply]
      exact N.at_one _
    fixed := fun t z hz => by rw [N.fixed t (g z) hz,g.symm_apply_apply]
    collarDomain := e ⁻¹' N.collarDomain
    collarOpen := N.collarOpen.preimage e.continuous
    collarWithin := preimage_mono N.collarWithin
    collar := level
    collarAt := fun z => (congrArg e.symm (N.collarAt (fr z))).trans (e.symm_apply_apply _)
    collarSide := fun z t => by
      change e (e.symm (N.collar (fr z,t)).val) ∈ N.carrier ↔ _
      rw [e.apply_symm_apply]
      exact N.collarSide _ _
    interiorEquiv := ⟨(r.toHomotopyEquiv.trans v).trans i.symm.toHomotopyEquiv,fun z => by
      change e.symm (v (r z)).val = z.val
      rw [hv]
      exact e.symm_apply_apply _⟩ }
  exact ⟨P,rfl⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower
