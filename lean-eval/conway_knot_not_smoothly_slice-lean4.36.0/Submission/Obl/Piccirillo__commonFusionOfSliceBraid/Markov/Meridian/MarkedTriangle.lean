import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.DiskComparison
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Meridian.ThinSection

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.Meridian

open Set LeanEval.KnotTheory
open Piccirillo__mapTriangleMoveThroughFinitePL (Independent side disk disk_sides)
open Lib.PolyhedralPairs

theorem marked_triangle {a b c : R3} (ind : Independent a b c) :
    ∃ s : Finset R3, s.card = 3 ∧ AffineIndependent ℝ ((↑) : s → R3) ∧
      convexHull ℝ (s : Set R3) = disk a b c ∧
      (⋃ v ∈ s, convexHull ℝ (s.erase v : Set R3)) = diskBoundary a b c := by
  classical
  let s : Finset R3 := {a,b,c}
  have ab := ind.ne
  have bc := ind.rotate.ne
  have ca := ind.rotate.rotate.ne
  have coe : (s : Set R3) = {a,b,c} := by simp [s]
  obtain ⟨L,hA,hB,hC⟩ := ind 0 0 1
  let Z := (affineSpan ℝ ({(0:ℝ)} : Set ℝ)).comap L
  have mem {x : R3} : x ∈ Z ↔ L x = 0 := by
    change L x ∈ affineSpan ℝ ({(0:ℝ)} : Set ℝ) ↔ _
    simp
  have ind3 : AffineIndependent ℝ ![a,b,c] := affineIndependent_of_ne_of_mem_of_mem_of_notMem ab
    (mem.mpr hA) (mem.mpr hB) (fun hc => one_ne_zero (hC.symm.trans (mem.mp hc)))
  have range3 : range ![a,b,c] = (s : Set R3) := by
    rw [coe]
    ext x
    simp [Matrix.range_cons]
    tauto
  have setind := ind3.range
  rw [range3] at setind
  refine ⟨s,by simp [s,ab,bc,ca.symm],setind,congrArg (convexHull ℝ) coe,?_⟩
  have eraseA : s.erase a = {b,c} := by ext x; simp [s]; grind
  have eraseB : s.erase b = {a,c} := by ext x; simp [s]; grind
  have eraseC : s.erase c = {a,b} := by ext x; simp [s]; grind
  have union3 (V : R3 → Set R3) : (⋃ v ∈ s, V v) = V a ∪ (V b ∪ V c) := by simp [s]
  rw [union3,eraseA,eraseB,eraseC]
  ext x
  simp only [Finset.coe_insert,Finset.coe_singleton,convexHull_pair,diskBoundary,side,segment_symm ℝ b c,mem_union]
  tauto

/-- The original triangle outside a single internal tetrahedron lies in the
regular rim collar. The tetrahedron is disjoint from the entire obstacle. -/
theorem cut_marked_triangle (h : R3 ≃ₜ R3) {a b c : R3} {C : Set R3} (ind : Independent a b c)
    (closedC : IsClosed C) (reg : ∀ x ∈ diskBoundary a b c, AffineGerm h x)
    (safe : ∀ x ∈ disk a b c, h x ∈ C → x = a ∨ x = b) :
    ∃ t : Fin 4 → R3, AffineIndependent ℝ t ∧ solid t ⊆ h ⁻¹' Cᶜ ∧
      Disjoint (solid t) (diskBoundary a b c) ∧
      disk a b c ∩ solid t = convexHull ℝ ({midpoint ℝ (t 0) (t 1),t 2,t 3} : Set R3) ∧
      ∀ x ∈ disk a b c \ interior (solid t), AffineGerm h x := by
  obtain ⟨s,card,indep,area,rim⟩ := marked_triangle ind
  let V := {x | AffineGerm h x}
  have good : disk a b c \ diskBoundary a b c ⊆ h ⁻¹' Cᶜ := by
    intro x hx bad
    obtain rfl | rfl := safe x hx.1 bad
    · exact hx.2 (Or.inl (left_mem_segment ..))
    · exact hx.2 (Or.inl (right_mem_segment ..))
  have result := thin_section s (h ⁻¹' Cᶜ) V card indep (closedC.isOpen_compl.preimage h.continuous) (affineGerm_open h)
  rw [area,rim] at result
  exact result good reg

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.Meridian
