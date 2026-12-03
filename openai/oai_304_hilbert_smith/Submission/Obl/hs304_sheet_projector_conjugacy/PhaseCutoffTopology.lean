import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Sets.Opens

set_option autoImplicit false

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open TopologicalSpace Set

variable {X : Type*} [TopologicalSpace X] {ι : Type*}

/-- A phase-label fiber as an actual open subset of the original source. -/
def labelOpen (U : Opens X) (β : LocallyConstant U ι) (i : ι) : Opens X :=
  ⟨Subtype.val '' {x : U | β x = i},
    U.isOpen.isOpenMap_subtype_val _ (β.isLocallyConstant.isOpen_fiber i)⟩

theorem labelOpen_le (U : Opens X) (β : LocallyConstant U ι) (i : ι) :
    labelOpen U β i ≤ U := by
  rintro x ⟨y, hy, rfl⟩
  exact y.2

theorem mem_labelOpen (U : Opens X) (β : LocallyConstant U ι) (i : ι) (x : U) :
    (x : X) ∈ labelOpen U β i ↔ β x = i := by
  constructor
  · rintro ⟨y, hy, he⟩
    exact (congrArg β (Subtype.ext he)).symm.trans hy
  · intro h
    exact ⟨x, h, rfl⟩

/-- Different labels give disjoint open source pieces, even if their circle
phases happen to coincide. -/
theorem labelOpen_disjoint (U : Opens X) (β : LocallyConstant U ι)
    {i j : ι} (hij : i ≠ j) : Disjoint (labelOpen U β i) (labelOpen U β j) := by
  apply Opens.coe_disjoint.mp
  apply Set.disjoint_left.mpr
  rintro x ⟨y, hy, he⟩ ⟨z, hz, he'⟩
  apply hij
  exact hy.symm.trans ((congrArg β (Subtype.ext (he.trans he'.symm))).trans hz)

theorem iSup_labelOpen (U : Opens X) (β : LocallyConstant U ι) :
    (⨆ i : ι, labelOpen U β i) = U := by
  apply le_antisymm
  · exact iSup_le (labelOpen_le U β)
  · intro x hx
    exact Opens.mem_iSup.mpr ⟨β ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl, rfl⟩⟩

/-- Every label piece of a compact fiber lying in the source open is
compact in the original source, so it admits a compact-source cutoff. -/
theorem isCompact_inter_labelOpen (U : Opens X) (β : LocallyConstant U ι)
    {K : Set X} (hK : IsCompact K) (hKU : K ⊆ U) (i : ι) :
    IsCompact (K ∩ (labelOpen U β i : Set X)) := by
  have hK' : IsCompact ((Subtype.val : U → X) ⁻¹' K) :=
    Topology.IsEmbedding.subtypeVal.isCompact_preimage' hK
      (by intro x hx; exact ⟨⟨x, hKU hx⟩, rfl⟩)
  have h := (hK'.inter_right (β.isLocallyConstant.isClosed_fiber i)).image
    continuous_subtype_val
  convert h using 1
  ext x
  constructor
  · rintro ⟨hx, y, hy, he⟩
    refine ⟨y, ⟨?_, hy⟩, he⟩
    change (y : X) ∈ K
    rw [he]
    exact hx
  · rintro ⟨y, ⟨hK, hy⟩, rfl⟩
    exact ⟨hK, y, hy, rfl⟩

/-- Any source open containing an entire fiber of a closed map contains the
preimage of a target neighborhood of that point. -/
theorem exists_open_target_of_fiber_subset {Y : Type*} [TopologicalSpace Y]
    (f : X → Y) (hf : IsClosedMap f) (y : Y) (N : Opens X)
    (hN : f ⁻¹' {y} ⊆ N) :
    ∃ W : Opens Y, y ∈ W ∧ f ⁻¹' (W : Set Y) ⊆ N := by
  let W : Opens Y := ⟨(f '' (N : Set X)ᶜ)ᶜ,
    (hf _ N.isOpen.isClosed_compl).isOpen_compl⟩
  refine ⟨W, ?_, ?_⟩
  · rintro ⟨x, hx, he⟩
    exact hx (hN (by exact he))
  · intro x hx
    by_contra h
    exact hx ⟨x, h, rfl⟩

end Submission.Obl.hs304_sheet_projector_conjugacy
