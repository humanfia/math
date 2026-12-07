import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.DiskDescent.Source.MarkedPolygons
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.PlacedSpan

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower

open Set Function Topology Geometry LeanEval.KnotTheory
open Submission.Obl.Piccirillo__commonFusionOfSliceBraid.DiskDescent.Source

namespace CurveNeighborhoods
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {D : Set DiskPlane} {f : DiskPlane → Y}
    (C : MarkedPolygons D f)

def core (i : C.Index) := f '' (C.circle i).carrier

omit [TopologicalSpace Y] [T2Space Y] in
theorem partner_core (i : C.Index) : core C i = core C (C.mate i) := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,(C.partner i ⟨x,hx⟩).property,(C.partner_value i ⟨x,hx⟩).symm⟩
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨a,eq⟩ := (C.partner i).surjective ⟨x,hx⟩
    exact ⟨_,a.property,(C.partner_value i a).trans (congrArg (fun z : (C.circle (C.mate i)).carrier => f z.val) eq)⟩

omit [TopologicalSpace Y] [T2Space Y] in
theorem disjoint_cores {i j : C.Index} (ne : i ≠ j) (nm : C.mate i ≠ j) : Disjoint (core C i) (core C j) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
  rcases C.exact_partner i ⟨x,hx⟩ (C.carrier_in j hy) eq.symm with h|h
  · exact Set.disjoint_left.mp (C.disjoint ne) hx ((show y = x from h) ▸ hy)
  · exact Set.disjoint_left.mp (C.disjoint nm) (C.partner i ⟨x,hx⟩).property (h ▸ hy)

/-- Choose all tube neighborhoods at once in the actual Hausdorff tower
space. Partners use the same neighborhood. Different image circles use
disjoint neighborhoods and all of them obey the given open constraint. -/
theorem neighborhoods (cf : ContinuousOn f D) {O : Set Y} (op : IsOpen O)
    (fits : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → f x = f y → f x ∈ O) :
    ∃ V : C.Index → Set Y, (∀ i, IsOpen (V i) ∧ core C i ⊆ V i ∧ V i ⊆ O) ∧
      (∀ i, V (C.mate i) = V i) ∧ ∀ i j, i ≠ j → C.mate i ≠ j → Disjoint (V i) (V j) := by
  classical
  let := C.finite
  let Core := range (core C)
  let := (finite_range (core C)).to_subtype
  have comp (T : Core) : IsCompact T.val := by
    obtain ⟨l,eq⟩ := T.property
    exact eq ▸ (C.circle l).isCompact_carrier.image_of_continuousOn (cf.mono (C.carrier_in l))
  have apart : Pairwise (fun s t : Core => Disjoint (𝓝ˢ s.val) (𝓝ˢ t.val)) := by
    rintro ⟨_,i,rfl⟩ ⟨_,j,rfl⟩ h
    have n : core C i ≠ core C j := fun eq => h (Subtype.ext eq)
    have ne : i ≠ j := fun eq => n (congrArg (core C) eq)
    have nm : C.mate i ≠ j := fun eq => n ((partner_core C i).trans (congrArg (core C) eq))
    exact (SeparatedNhds.of_isCompact_isCompact (comp ⟨_,mem_range_self i⟩) (comp ⟨_,mem_range_self j⟩)
      (disjoint_cores C ne nm)).disjoint_nhdsSet
  obtain ⟨N,each,dis⟩ := apart.exists_mem_filter_basis_of_disjoint (fun T => hasBasis_nhdsSet T.val)
  let name (i : C.Index) : Core := ⟨core C i,mem_range_self i⟩
  refine ⟨fun i => N (name i) ∩ O,fun i => ⟨(each _).1.inter op,?_,inter_subset_right⟩,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    let a : (C.circle i).carrier := ⟨x,hx⟩
    have ne : x ≠ (C.partner i a).val := fun e => Set.disjoint_left.mp (C.disjoint (C.distinct i).symm) hx (e.symm ▸ (C.partner i a).property)
    exact ⟨(each (name i)).2 (mem_image_of_mem f hx),fits x (C.carrier_in i hx) _ (C.carrier_in _ (C.partner i a).property) ne (C.partner_value i a)⟩
  · intro i
    exact congrArg (fun k => N k ∩ O) (show name (C.mate i) = name i from Subtype.ext (partner_core C i).symm)
  · intro i j ne nm
    have neq : name i ≠ name j := by
      intro e
      obtain ⟨x,hx⟩ := (C.circle i).carrier_nonempty
      have mem : f x ∈ core C i := mem_image_of_mem f hx
      exact Set.disjoint_left.mp (disjoint_cores C ne nm) mem ((congrArg Subtype.val e : core C i = core C j).subset mem)
    exact (dis neq).mono inter_subset_left inter_subset_left

end CurveNeighborhoods
end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower
