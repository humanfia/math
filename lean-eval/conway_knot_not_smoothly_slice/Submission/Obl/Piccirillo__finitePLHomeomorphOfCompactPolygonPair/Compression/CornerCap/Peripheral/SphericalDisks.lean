-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Peripheral/SphericalDisks.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Auxiliary.CollaredClosedBallSurgery
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Auxiliary.SeparatorCoreDiskBallSwap
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Auxiliary.SeparatorCoreDiskInnermostBall
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Auxiliary.SurfaceFillingGraphExtension
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Peripheral.Jordan
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Peripheral.Region
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.SphericalJordan

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Peripheral
section

open Set Metric Topology

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_spherical_corner_essential_peripheral_circle.Sphere, obligation o362, Submission/Obl/hs_spherical_corner_essential_peripheral_circle/SphericalDisks.lean:10-10, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_spherical_corner_essential_peripheral_circle | open Set Metric Topology
abbrev Sphere := sphere (0 : E) 1

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_spherical_corner_essential_peripheral_circle.complexPlaneDisk, obligation o362, Submission/Obl/hs_spherical_corner_essential_peripheral_circle/SphericalDisks.lean:12-15, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_spherical_corner_essential_peripheral_circle | open Set Metric Topology
def complexPlaneDisk : Disk ≃ₜ closedBall (0 : Plane) 1 :=
  Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype (fun z => by
    simp only [mem_closedBall_zero_iff]
    exact (Complex.orthonormalBasisOneI.repr.norm_map z).symm ▸ Iff.rfl)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_spherical_corner_essential_peripheral_circle.diskCircle, obligation o362, Submission/Obl/hs_spherical_corner_essential_peripheral_circle/SphericalDisks.lean:17-19, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_spherical_corner_essential_peripheral_circle | open Set Metric Topology
def diskCircle : C(Circle, Disk) :=
  ⟨fun z => ⟨(z : ℂ), sphere_subset_closedBall z.property⟩,
    continuous_subtype_val.subtype_mk _⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_spherical_corner_essential_peripheral_circle.diskCircle_injective, obligation o362, Submission/Obl/hs_spherical_corner_essential_peripheral_circle/SphericalDisks.lean:21-22, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_spherical_corner_essential_peripheral_circle | open Set Metric Topology
theorem diskCircle_injective : Function.Injective diskCircle :=
  fun _ _ h => Subtype.ext (congrArg (fun x : Disk => (x : ℂ)) h)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_spherical_corner_essential_peripheral_circle.range_diskCircle, obligation o362, Submission/Obl/hs_spherical_corner_essential_peripheral_circle/SphericalDisks.lean:24-30, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_spherical_corner_essential_peripheral_circle | open Set Metric Topology
theorem range_diskCircle : range diskCircle = {z : Disk | ‖(z : ℂ)‖ = 1} := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    exact mem_sphere_zero_iff_norm.mp w.property
  · intro hz
    exact ⟨⟨z.val, mem_sphere_zero_iff_norm.mpr hz⟩, rfl⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_spherical_corner_essential_peripheral_circle.disk_boundary_range, obligation o362, Submission/Obl/hs_spherical_corner_essential_peripheral_circle/SphericalDisks.lean:32-37, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_spherical_corner_essential_peripheral_circle | open Set Metric Topology
theorem disk_boundary_range {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace Plane X] (d : C(Disk, X)) (hd : Function.Injective d) :
    range (d.comp diskCircle) = frontier (range d) := by
  change range (d ∘ diskCircle) = _
  rw [range_comp, range_diskCircle]
  exact Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfaceFillingGraphExtension.embedded_disk_boundary_eq_frontier d hd

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_spherical_corner_essential_peripheral_circle.isConnected_disk_interior, obligation o362, Submission/Obl/hs_spherical_corner_essential_peripheral_circle/SphericalDisks.lean:39-44, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_spherical_corner_essential_peripheral_circle | open Set Metric Topology
theorem isConnected_disk_interior {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace Plane X] (d : C(Disk, X)) (hd : Function.Injective d) :
    IsConnected (interior (range d)) := by
  rw [← Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SeparatorCoreDiskBallSwap.embedded_complex_disk_interior d hd]
  exact ⟨⟨d ⟨0, by simp⟩, ⟨⟨0, by simp⟩, by simp, rfl⟩⟩,
    (Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SeparatorCoreDiskInnermostBall.disk_open_image_properties d).1⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_spherical_corner_essential_peripheral_circle.exists_complementary_complex_disk, obligation o362, Submission/Obl/hs_spherical_corner_essential_peripheral_circle/SphericalDisks.lean:46-59, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_spherical_corner_essential_peripheral_circle | open Set Metric Topology
theorem exists_complementary_complex_disk {X : Type} [TopologicalSpace X] [T2Space X]
    (e : X ≃ₜ Sphere) (d : C(Disk, X)) (hd : Function.Injective d) :
    ∃ f : C(Disk, X), Function.Injective f ∧ range f = closure (range d)ᶜ := by
  let d' : C(closedBall (0 : Plane) 1, X) :=
    d.comp (complexPlaneDisk.symm : C(closedBall (0 : Plane) 1, Disk))
  have hr : range d' = range d := by
    change range (d ∘ complexPlaneDisk.symm) = _
    rw [range_comp, complexPlaneDisk.symm.surjective.range_eq, image_univ]
  obtain ⟨f, hf, hrange, -, -⟩ :=
    Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.CollaredClosedBallSurgery.exists_complementary_disk_parameterization
      e d' (hd.comp complexPlaneDisk.symm.injective)
  refine ⟨f.comp (complexPlaneDisk : C(_, _)), hf.comp complexPlaneDisk.injective, ?_⟩
  change range (f ∘ complexPlaneDisk) = _
  rw [range_comp, complexPlaneDisk.surjective.range_eq, image_univ, hrange, hr]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_spherical_corner_essential_peripheral_circle.spherical_circle_disk_pair, obligation o362, Submission/Obl/hs_spherical_corner_essential_peripheral_circle/SphericalDisks.lean:61-88, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_spherical_corner_essential_peripheral_circle | open Set Metric Topology
/-- Both sides of a spherical Jordan curve are parametrized closed disks. -/
theorem spherical_circle_disk_pair {X : Type} [TopologicalSpace X] [T2Space X]
    (e : X ≃ₜ Sphere) (c : C(Circle, X)) (hc : Function.Injective c) :
    ∃ d : Bool → C(Disk, X), (∀ s, Function.Injective (d s)) ∧
      (∀ s, frontier (range (d s)) = range c) ∧
      range (d false) ∪ range (d true) = univ ∧
      range (d false) ∩ range (d true) = range c := by
  letI : ChartedSpace Plane X := e.symm.chartedSpace
  obtain ⟨d, hd, hdc⟩ := Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.SphericalTopology.exists_spherical_jordan_disk e c hc
  have hbd : frontier (range d) = range c := by
    rw [← disk_boundary_range d hd]
    have he : d.comp diskCircle = c := by ext z; exact hdc z
    rw [he]
  obtain ⟨f, hf, hfr⟩ := exists_complementary_complex_disk e d hd
  have hclosed := (isCompact_range d.continuous).isClosed
  have hreg := Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SeparatorCoreDiskBallSwap.embedded_complex_disk_regular d hd
  have hbf : frontier (range f) = range c := by
    rw [hfr, closure_compl, frontier_compl, frontier, hreg, interior_interior,
      ← hclosed.frontier_eq, hbd]
  refine ⟨fun s => if s then f else d, ?_, ?_, ?_, ?_⟩
  · intro s; cases s <;> assumption
  · intro s; cases s <;> assumption
  · change range d ∪ range f = univ
    rw [hfr, closure_compl]
    exact eq_univ_of_forall fun x => (em (x ∈ interior (range d))).elim
      (fun hx => Or.inl (interior_subset hx)) Or.inr
  · change range d ∩ range f = _
    rw [hfr, closure_compl, ← Set.sdiff_eq, ← hclosed.frontier_eq, hbd]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_spherical_corner_essential_peripheral_circle.open_eq_disk_interior_of_frontier_subset, obligation o362, Submission/Obl/hs_spherical_corner_essential_peripheral_circle/SphericalDisks.lean:90-125, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_spherical_corner_essential_peripheral_circle | open Set Metric Topology
/-- A connected open set whose frontier is on the shared boundary of two disks
is exactly one of their open interiors. -/
theorem open_eq_disk_interior_of_frontier_subset
    {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace Plane X]
    (d : Bool → C(Disk, X)) (hd : ∀ s, Function.Injective (d s)) (C : Set X)
    (hbd : ∀ s, frontier (range (d s)) = C)
    (hcover : range (d false) ∪ range (d true) = univ)
    (hinter : range (d false) ∩ range (d true) = C)
    {U : Set X} (hUo : IsOpen U) (hUc : IsConnected U) (hUC : Disjoint U C)
    (hfront : frontier U ⊆ C) : ∃ s, U = interior (range (d s)) := by
  have hsplit : U ⊆ interior (range (d false)) ∪ interior (range (d true)) := by
    intro x hx
    have hxC : x ∉ C := fun h => disjoint_left.mp hUC hx h
    have hi (s : Bool) (hs : x ∈ range (d s)) : x ∈ interior (range (d s)) := by
      by_contra hn
      exact hxC ((hbd s).subset ⟨subset_closure hs, hn⟩)
    have hxc : x ∈ range (d false) ∪ range (d true) := hcover ▸ mem_univ x
    exact hxc.elim (fun h => Or.inl (hi false h)) (fun h => Or.inr (hi true h))
  have hdis : Disjoint (interior (range (d false))) (interior (range (d true))) := by
    apply disjoint_left.mpr
    intro x hx hy
    have hxC := hinter.subset ⟨interior_subset hx, interior_subset hy⟩
    exact ((hbd false).symm.subset hxC).2 hx
  have hs : ∃ s, U ⊆ interior (range (d s)) := by
    rcases hUc.isPreconnected.subset_or_subset isOpen_interior isOpen_interior hdis hsplit with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  obtain ⟨s, hs⟩ := hs
  refine ⟨s, hs.antisymm ?_⟩
  apply (isConnected_disk_interior (d s) (hd s)).isPreconnected.subset_of_closure_inter_subset hUo
  · obtain ⟨x, hx⟩ := hUc.nonempty
    exact ⟨x, hs hx, hx⟩
  · intro x hx
    by_contra hxU
    have hxC := hfront (show x ∈ frontier U by rw [hUo.frontier_eq]; exact ⟨hx.1, hxU⟩)
    exact ((hbd s).symm.subset hxC).2 hx.2

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Peripheral
