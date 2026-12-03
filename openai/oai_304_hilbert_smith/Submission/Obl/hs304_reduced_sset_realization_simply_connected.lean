import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_sset_realization_cw
import Submission.Obl.hs304_cw_compact_finite_subcomplex
import Submission.Obl.hs304_finite_cw_no_edges_loops

/-!
# Simply connected realizations with no nondegenerate edges

The realization CW structure, compact containment in a finite subcomplex,
and nullhomotopy of loops in a finite CW complex with no 1-cells are the
three inputs. All low-degree simplicial algebra and subtype transport
are proved here.
-/

namespace Submission.Obl.hs304_reduced_sset_realization_simply_connected

open CategoryTheory Opposite
open scoped Simplicial

/-- If there is at most one edge, each edge is a degeneracy of one of its faces. -/
theorem isEmpty_nondegenerate_one (X : SSet.{0})
    [Subsingleton (X.obj (op ⦋1⦌))] : IsEmpty (X.nonDegenerate 1) := by
  refine ⟨fun e => e.property ?_⟩
  have h := X.σ_mem_degenerate (0 : Fin 1) (X.δ (0 : Fin 2) e.val)
  have he : X.σ (0 : Fin 1) (X.δ (0 : Fin 2) e.val) = e.val :=
    Subsingleton.elim _ _
  exact he ▸ h

end Submission.Obl.hs304_reduced_sset_realization_simply_connected

theorem Submission.hs304_reduced_sset_realization_simply_connected : ∀ X : SSet.{0}, PathConnectedSpace (SSet.toTop.obj X) → Subsingleton (X.obj (Opposite.op (SimplexCategory.mk 0))) → Subsingleton (X.obj (Opposite.op (SimplexCategory.mk 1))) → SimplyConnectedSpace (SSet.toTop.obj X) := by
  intro X hpc h0 h1
  let := hpc
  let := h0
  let := h1
  obtain ⟨cw, hT2, hcell⟩ := Submission.hs304_sset_realization_cw X
  let := cw
  let := hT2
  have : Subsingleton (Topology.CWComplex.cell (Set.univ : Set (SSet.toTop.obj X)) 0) :=
    ⟨fun a b => (hcell 0).some.injective (Subsingleton.elim _ _)⟩
  let : IsEmpty (X.nonDegenerate 1) :=
    Submission.Obl.hs304_reduced_sset_realization_simply_connected.isEmpty_nondegenerate_one X
  let : IsEmpty (Topology.CWComplex.cell (Set.univ : Set (SSet.toTop.obj X)) 1) :=
    (hcell 1).some.isEmpty
  apply simply_connected_iff_loops_nullhomotopic.mpr
  refine ⟨hpc, fun y p => ?_⟩
  obtain ⟨E, hE, hfinite⟩ := Submission.hs304_cw_compact_finite_subcomplex
    (SSet.toTop.obj X) Set.univ (Set.range p) (isCompact_range p.continuous)
    (Set.subset_univ _)
  let := hfinite
  have : Subsingleton (Topology.CWComplex.cell (E : Set (SSet.toTop.obj X)) 0) := by
    change Subsingleton (E.I 0)
    infer_instance
  have : IsEmpty (Topology.CWComplex.cell (E : Set (SSet.toTop.obj X)) 1) := by
    change IsEmpty (E.I 1)
    infer_instance
  have hp (t : unitInterval) : p t ∈ (E : Set (SSet.toTop.obj X)) :=
    hE (Set.mem_range_self t)
  let yE : (E : Set (SSet.toTop.obj X)) := ⟨y, by simpa using hp 0⟩
  let pE : Path yE yE :=
    { toFun := fun t => ⟨p t, hp t⟩
      continuous_toFun := p.continuous.subtype_mk _
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }
  have h := Submission.hs304_finite_cw_no_edges_loops
    (SSet.toTop.obj X) (E : Set (SSet.toTop.obj X)) inferInstance inferInstance yE pE
  exact h.map ⟨Subtype.val, continuous_subtype_val⟩
