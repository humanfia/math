-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/TerminalModel/PureSurfaceFaces.lean.
-- Adapted from o150/x0392 at 715ed45, TerminalModel/PureSurfaceFaces.lean.
-- Adapted from this LOT tree, o022/x0272 f0d0cb5, Submission/Obl/Piccirillo__finitePLHomeomorphOfCompactPolygonPair/PureSurfaceFaces.lean.
import Submission.Lib.LiftedPolyhedra
open Set Function Topology
open Submission.Lib.LiftedPolyhedra.MarkedWeights
namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.MarkedWeights

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- On a face with at most two vertices, one coordinate determines the point. -/
private theorem coordinate_on_edge {s : Finset V} (card : s.card ≤ 2) {a : V} (ha : a ∈ s) :
    InjOn (fun w : V → ℝ => w a) (face s) := by
  have small : (s.erase a).card ≤ 1 := by rw [Finset.card_erase_of_mem ha]; omega
  intro w hw u hu eq
  ext j
  by_cases hj : j ∈ s
  · by_cases hja : j = a
    · exact hja.symm ▸ eq
    have sub : s ⊆ {a,j} := by
      intro k hk
      by_cases he : k = a
      · simp [he]
      · have kj := Finset.card_le_one.mp small _ (Finset.mem_erase.mpr ⟨he,hk⟩) _ (Finset.mem_erase.mpr ⟨hja,hj⟩)
        simp [kj]
    have h₁ := mass_of_face (face_mono sub hw)
    have h₂ := mass_of_face (face_mono sub hu)
    simp [mass,Ne.symm hja] at h₁ h₂
    change w a = u a at eq
    linarith
  · rw [hw.2 j hj,hu.2 j hj]

/-- A finite union of faces is covered by its triangles if none of its
nonempty open sets admits a single injective continuous coordinate. -/
theorem body_eq_triangles_of_no_coordinate (C : Finset (Finset V))
    (noCoord : ∀ (f : body C → ℝ), Continuous f → ∀ {U : Set (body C)},
      IsOpen U → U.Nonempty → ¬ InjOn f U)
    (bound : ∀ s ∈ C, s.card ≤ 3) : body C = body (C.filter (fun s => s.card = 3)) := by
  classical
  let D (s : Finset V) : Set (body C) := Subtype.val ⁻¹' face s
  have cl (s : Finset V) : IsClosed (D s) := (compact_face s).isClosed.preimage continuous_subtype_val
  let small := C.filter (fun s => s.card ≤ 2)
  have nowhere (s : small) : IsNowhereDense (D s.val) := by
    apply (cl s.val).isNowhereDense_iff.mpr
    apply not_nonempty_iff_eq_empty.mp
    intro ⟨p,hp⟩
    have hw : p.val ∈ face s.val := interior_subset (s := D s.val) hp
    obtain ⟨a,ha⟩ : s.val.Nonempty := by
      by_contra! empty
      have mass := mass_of_face hw
      rw [empty] at mass
      simp [Submission.Lib.LiftedPolyhedra.MarkedWeights.mass] at mass
    apply noCoord (fun w : body C => w.val a) ((continuous_apply a).comp continuous_subtype_val)
      isOpen_interior ⟨p,hp⟩
    intro x hx y hy he
    exact Subtype.ext (coordinate_on_edge (Finset.mem_filter.mp s.property).2 ha
      (show x.val ∈ face s.val from interior_subset (s := D s.val) hx) (show y.val ∈ face s.val from interior_subset (s := D s.val) hy) he)
  let big := C.filter (fun s => s.card = 3)
  let large := ⋃ s : big, D s.val
  have clL : IsClosed large := isClosed_iUnion_of_finite fun s => cl s.val
  have all : largeᶜ ⊆ ⋃ s : small, D s.val := by
    intro w hw
    obtain ⟨s,hs,hm⟩ := mem_iUnion₂.mp w.property
    by_cases he : s.card = 3
    · exact (hw (mem_iUnion.mpr ⟨⟨s,Finset.mem_filter.mpr ⟨hs,he⟩⟩,hm⟩)).elim
    · have le := bound _ hs
      exact mem_iUnion.mpr ⟨⟨s,Finset.mem_filter.mpr ⟨hs,by omega⟩⟩,hm⟩
  have n := IsNowhereDense.iUnion nowhere
  have none := n.mono all
  have empty : largeᶜ ⊆ ∅ := clL.isOpen_compl.interior_eq.symm.subset.trans ((interior_mono subset_closure).trans none.subset)
  apply Subset.antisymm
  · intro w hw
    have mem : (⟨w,hw⟩ : body C) ∈ large := by_contra fun h => empty h
    obtain ⟨s,hs⟩ := mem_iUnion.mp mem
    exact mem_iUnion₂.mpr ⟨s.val,s.property,hs⟩
  · intro w hw
    obtain ⟨s,hs,hm⟩ := mem_iUnion₂.mp hw
    exact mem_iUnion₂.mpr ⟨s,(Finset.mem_filter.mp hs).1,hm⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.MarkedWeights
