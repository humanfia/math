import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.ClippedTerminal
import Submission.Lib.RelativeDiskApproximation
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.NonsingularRim

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower

open Set Filter Topology Geometry LeanEval.KnotTheory Metric
open Lib.PolyhedralRegions
open Piccirillo__collarTriangulatedRegion (Formulas)

/-- Choose one globally piecewise affine disk and a physical target with the
original ambient wall germ throughout its surrounding open set. The actual
rim has singleton fibers on an open collar. -/
theorem singular_disk_on_physical_side {D B U : Set R3} (hd : IsCompact D) (cb : IsCompact B)
    (cuts : HasCutPlanes B) (sub : D ⊆ B) (h : R3 ≃ₜ R3) (good : ∀ x ∈ D ∩ frontier B, AffineGerm h x)
    (op : IsOpen U) (allowed : h '' D ⊆ U) {ε : ℝ} (pos : 0 < ε) :
    ∃ (P V Z : Set R3) (f : C(R3,R3)), IsCompact P ∧ HasCutPlanes P ∧ P ⊆ (h '' B) ∩ U ∧
      IsOpen V ∧ h '' D ⊆ V ∧ (h '' B) ∩ V ⊆ P ∧ MapsTo f D (P ∩ V) ∧ Formulas f ∧
      IsOpen Z ∧ D ∩ frontier B ⊆ Z ∧ EqOn f h Z ∧
      (∀ x ∈ Z, ∀ y ∈ D, f x = f y → x = y) ∧ (∀ x ∈ D, f x ∈ frontier P ↔ x ∈ frontier B) ∧
      ∀ x ∈ D, dist (f x) (h x) < ε := by
  obtain ⟨P,V,cP,cut,small,vop,dV,same⟩ := Lib.RelativeDiskApproximation.polyhedral_target hd cb cuts sub h good op allowed
  let A := interior P ∩ V
  have hxV {x : R3} (hx : x ∈ D) := dV (mem_image_of_mem h hx)
  have hi {x : R3} (hx : x ∈ D) (off : x ∉ frontier B) : h x ∈ A := by
    have ib : x ∈ interior B := by
      by_contra no
      exact off ⟨subset_closure (sub hx),no⟩
    refine ⟨?_,hxV hx⟩
    have inP : h '' interior B ∩ V ⊆ P := (inter_subset_inter_left _ (image_mono interior_subset)).trans same
    exact interior_maximal inP ((h.isOpenMap _ isOpen_interior).inter vop) ⟨mem_image_of_mem h ib,hxV hx⟩
  have safe (x : R3) (hx : x ∈ D) (bad : h x ∈ Aᶜ) : x ∈ D ∩ frontier B :=
    ⟨hx,Classical.byContradiction (fun off => bad (hi hx off))⟩
  obtain ⟨f,k,Z,forms,lip,oz,rz,eq,one,avoid,near⟩ := approximate_with_nonsingular_rim h hd (hd.inter_right isClosed_frontier)
    (isOpen_interior.inter vop).isClosed_compl good safe pos
  let g : C(R3,R3) := ⟨f,lip.continuous⟩
  have wall {x : R3} (hx : x ∈ D) (w : x ∈ frontier B) : f x ∈ frontier P := by
    rw [eq (rz ⟨hx,w⟩)]
    refine ⟨subset_closure (same ⟨mem_image_of_mem h (sub hx),hxV hx⟩),?_⟩
    intro i
    have ib := interior_mono (small.trans inter_subset_left) i
    rw [← h.image_interior] at ib
    exact w.2 (h.injective.mem_set_image.mp ib)
  have core {x : R3} (hx : x ∈ D) (off : x ∉ frontier B) : f x ∈ A :=
    Classical.byContradiction (fun bad => (avoid x hx).mp bad (hi hx off))
  refine ⟨P,V,Z,g,cP,cut,small,vop,dV,same,?_,forms,oz,rz,eq,one,?_,near⟩
  · intro x hx
    by_cases w : x ∈ frontier B
    · exact ⟨cP.isClosed.frontier_subset (wall hx w),show f x ∈ V by rw [eq (rz ⟨hx,w⟩)]; exact hxV hx⟩
    · exact ⟨interior_subset (core hx w).1,(core hx w).2⟩
  · intro x hx
    exact ⟨fun fr => Classical.byContradiction (fun off => fr.2 (core hx off).1),wall hx⟩

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower
