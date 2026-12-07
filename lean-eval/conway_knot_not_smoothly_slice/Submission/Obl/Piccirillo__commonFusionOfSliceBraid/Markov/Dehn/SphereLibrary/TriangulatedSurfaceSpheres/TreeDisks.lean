-- Adapted from this LOT tree, o022/x0272 at 891cb6e, Submission/Lib/TriangulatedSurfaceSpheres/TreeDisks.lean.
-- Adapted from: here:o022
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.PlaneFacts
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.DoubleDiskSphere
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.GrowingTree

open Submission.Lib.LiftedPolyhedra Submission.Lib.LiftedPolyhedra.MarkedWeights

open Set Function Topology

open Submission.Lib
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.DiskRegions

variable {V E X : Type} [DecidableEq V] [DecidableEq E]
  [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]

/-- A tree of embedded disks is a disk when its edges record exactly the
nonempty intersections between different disks, each a closed arc. -/
theorem union_along_tree [PlaneFacts] (D : V → Set X) {ends : E → Finset V} {A : Finset V} {F : Finset E}
    (tree : GrowingTree ends A F) (disk : ∀ v ∈ A, IsDiskRegion (D v))
    (meet : ∀ v ∈ A, ∀ w ∈ A, v ≠ w → (D v ∩ D w).Nonempty → ∃ e ∈ F, ends e = {v,w})
    (arcs : ∀ e ∈ F, ∀ v w, v ≠ w → ends e = {v,w} → Nonempty (unitInterval ≃ₜ ↑(D v ∩ D w))) :
    IsDiskRegion (⋃ v ∈ A, D v) := by
  classical
  induction tree with
  | start v => simpa using disk v (Finset.mem_singleton_self _)
  | @attach A F g e v w hv hw he ih =>
    have vw : v ≠ w := fun eq => hw (eq ▸ hv)
    have meet' (a : V) (ha : a ∈ A) (b : V) (hb : b ∈ A) (ne : a ≠ b)
        (hm : (D a ∩ D b).Nonempty) : ∃ k ∈ F, ends k = {a,b} := by
      obtain ⟨k,hk,h⟩ := meet a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) ne hm
      rcases Finset.mem_insert.mp hk with rfl | hk
      · have m : w ∈ ({a,b} : Finset V) := (he.symm.trans h) ▸ (by simp : w ∈ ({v,w} : Finset V))
        rcases Finset.mem_insert.mp m with rfl | m
        · exact (hw ha).elim
        · exact (hw ((Finset.mem_singleton.mp m).symm ▸ hb)).elim
      · exact ⟨k,hk,h⟩
    have d := ih (fun a ha => disk a (Finset.mem_insert_of_mem ha)) meet'
      (fun k hk => arcs k (Finset.mem_insert_of_mem hk))
    let U := ⋃ a ∈ A, D a
    have cross : U ∩ D w = D v ∩ D w := by
      ext x
      constructor
      · rintro ⟨hx,xw⟩
        obtain ⟨a,ha,xa⟩ := mem_iUnion₂.mp hx
        have aw : a ≠ w := fun eq => hw (eq ▸ ha)
        obtain ⟨k,hk,h⟩ := meet a (Finset.mem_insert_of_mem ha) w (Finset.mem_insert_self ..) aw ⟨x,xa,xw⟩
        rcases Finset.mem_insert.mp hk with rfl | hk
        · have m : a ∈ ({v,w} : Finset V) := (h.symm.trans he) ▸ (by simp : a ∈ ({a,w} : Finset V))
          have av := (Finset.mem_insert.mp m).resolve_right (fun ma => aw (Finset.mem_singleton.mp ma))
          exact ⟨av ▸ xa,xw⟩
        · exact (hw (g.ends_within hk (h.symm ▸ (by simp)))).elim
      · exact fun h => ⟨mem_iUnion₂.mpr ⟨v,hv,h.1⟩,h.2⟩
    obtain ⟨arc⟩ := arcs e (Finset.mem_insert_self ..) v w vw he
    have u := union_along_arc d (disk w (Finset.mem_insert_self ..))
      ⟨arc.trans (Homeomorph.setCongr cross.symm)⟩
    simpa only [Finset.set_biUnion_insert,union_comm (D w)] using u

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.DiskRegions
