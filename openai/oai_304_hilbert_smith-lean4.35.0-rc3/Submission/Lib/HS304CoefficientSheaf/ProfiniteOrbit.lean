import Mathlib

/-!
# Compact zero-dimensional orbits

An open continuous image of a compact zero-dimensional space is totally
separated when its target is Hausdorff. This applies to compact group orbits.
-/

namespace Submission.Lib.HS304CoefficientSheaf

open Set Topology

/-- Open images of compact zero-dimensional spaces remain zero-dimensional
in a Hausdorff target. -/
theorem totallySeparated_of_profinite_open_surjection {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
    [TopologicalSpace Y] [T2Space Y] (q : C(X, Y))
    (hqo : IsOpenMap q) (hqs : Function.Surjective q) : TotallySeparatedSpace Y := by
  apply totallySeparatedSpace_iff_exists_isClopen.mpr
  intro y z hyz
  obtain ⟨x, rfl⟩ := hqs y
  have hU : IsOpen (q ⁻¹' ({z}ᶜ : Set Y)) := isClosed_singleton.isOpen_compl.preimage q.continuous
  obtain ⟨V, hV, hxV, hVU⟩ := compact_exists_isClopen_in_isOpen hU hyz
  refine ⟨q '' V, ⟨(hV.1.isCompact.image q.continuous).isClosed, hqo _ hV.2⟩,
    ⟨x, hxV, rfl⟩, ?_⟩
  rintro ⟨w, hw, hwz⟩
  exact hVU hw hwz

/-- Every orbit of a continuous action of a compact profinite group on a
Hausdorff space is compact. -/
theorem compact_addOrbit {G X : Type*} [AddGroup G] [TopologicalSpace G]
    [CompactSpace G] [TopologicalSpace X] [AddAction G X] [ContinuousVAdd G X] (x : X) :
    IsCompact (AddAction.orbit G x) := by
  change IsCompact (Set.range (fun a : G => a +ᵥ x))
  exact isCompact_range (by fun_prop)

/-- Every orbit of a continuous action of a compact profinite group on a
Hausdorff space is totally separated. -/
theorem totallySeparated_addOrbit {G X : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [TopologicalSpace X] [T2Space X] [AddAction G X] [ContinuousVAdd G X] (x : X) :
    TotallySeparatedSpace (AddAction.orbit G x) := by
  letI : CompactSpace (AddAction.orbit G x) :=
    isCompact_iff_compactSpace.mp (compact_addOrbit x)
  letI : ContinuousVAdd G (AddAction.orbit G x) := ⟨
    (continuous_fst.vadd (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  let ox : AddAction.orbit G x := ⟨x, AddAction.mem_orbit_self x⟩
  let q : C(G, AddAction.orbit G x) := ⟨fun a => a +ᵥ ox, by fun_prop⟩
  apply totallySeparated_of_profinite_open_surjection q
  · exact isOpenMap_vadd_of_sigmaCompact ox
  · intro z
    exact AddAction.exists_vadd_eq G ox z

theorem quotient_fiber_eq_addOrbit {G X : Type*} [AddGroup G] [AddAction G X] (x : X) :
    (Quotient.mk'' : X → Quotient (AddAction.orbitRel G X)) ⁻¹' {Quotient.mk'' x} =
      AddAction.orbit G x := by
  ext z
  change Quotient.mk'' z = Quotient.mk'' x ↔ z ∈ AddAction.orbit G x
  exact Quotient.eq

/-- Every fiber of a compact group orbit map is compact. -/
theorem compact_addOrbitQuotient_fiber {G X : Type*} [AddGroup G] [TopologicalSpace G]
    [CompactSpace G] [TopologicalSpace X] [AddAction G X] [ContinuousVAdd G X]
    (y : Quotient (AddAction.orbitRel G X)) :
    IsCompact ((Quotient.mk'' : X → Quotient (AddAction.orbitRel G X)) ⁻¹' {y}) := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep y
  rw [quotient_fiber_eq_addOrbit]
  exact compact_addOrbit x

/-- Fibers of compact profinite group orbit maps are zero-dimensional,
without any dimension hypothesis on the orbit space. -/
theorem zeroDimensional_addOrbitQuotient_fiber {G X : Type*} [AddGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] [TopologicalSpace X] [T2Space X]
    [AddAction G X] [ContinuousVAdd G X] (y : Quotient (AddAction.orbitRel G X)) :
    TotallyDisconnectedSpace
      ((Quotient.mk'' : X → Quotient (AddAction.orbitRel G X)) ⁻¹' {y}) := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep y
  rw [quotient_fiber_eq_addOrbit]
  have := totallySeparated_addOrbit (G := G) x
  infer_instance

end Submission.Lib.HS304CoefficientSheaf
