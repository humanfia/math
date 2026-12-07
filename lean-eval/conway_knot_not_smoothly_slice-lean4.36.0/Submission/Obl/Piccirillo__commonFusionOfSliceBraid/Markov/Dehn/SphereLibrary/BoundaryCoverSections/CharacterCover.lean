-- Adapted from this LOT tree, o022/x0272 at 891cb6e, Submission/Lib/BoundaryCoverSections/CharacterCover.lean.
-- Adapted from: here:o022
module
public import Mathlib

noncomputable section
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections.BoundaryHomology

section
namespace CoverCriterion
open Set Function Topology

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_sections_iff_mod_two_homology_zero.EveryDoubleCoverHasSection, obligation o360, Submission/Obl/hs_double_cover_sections_iff_mod_two_homology_zero/DoubleCoverSection.lean:10-14, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o234/x0570, DoubleCoverSection.lean.
/-- The no-double-cover hypothesis used at the top of the covering tower. -/
def EveryDoubleCoverHasSection (X : Type) [TopologicalSpace X] : Prop :=
  ∀ (W : Type) [TopologicalSpace W] (p : W → X), IsCoveringMap p →
    (∀ x : X, Nat.card (p ⁻¹' {x}) = 2) →
    ∃ s : X → W, Continuous s ∧ ∀ x, p (s x) = x

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_sections_iff_mod_two_homology_zero.covering_injective_of_section, obligation o360, Submission/Obl/hs_double_cover_sections_iff_mod_two_homology_zero/DoubleCoverSection.lean:16-24, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o234/x0570, DoubleCoverSection.lean.
/-- A section of a covering with connected total space is its inverse.
Uniqueness of lifts avoids any separation hypothesis on the spaces. -/
theorem covering_injective_of_section
    {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] [PreconnectedSpace E]
    {p : E → X} (hp : IsCoveringMap p) {s : X → E} (hs : Continuous s)
    (hps : ∀ x, p (s x) = x) (x₀ : X) : Injective p := by
  have hinv : s ∘ p = id := hp.eq_of_comp_eq (hs.comp hp.continuous)
    continuous_id (funext fun x => hps (p x)) (s x₀) (congrArg s (hps x₀))
  exact (show LeftInverse s p from congr_fun hinv).injective

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_sections_iff_mod_two_homology_zero.not_preconnected_double_cover, obligation o360, Submission/Obl/hs_double_cover_sections_iff_mod_two_homology_zero/DoubleCoverSection.lean:26-38, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o234/x0570, DoubleCoverSection.lean.
/-- Under the tower's section hypothesis, a double cover cannot have a
preconnected total space. -/
theorem not_preconnected_double_cover
    {X W : Type} [TopologicalSpace X] [TopologicalSpace W]
    (hX : EveryDoubleCoverHasSection X) {p : W → X} (hp : IsCoveringMap p)
    (hcard : ∀ x, Nat.card (p ⁻¹' {x}) = 2) (x₀ : X) :
    ¬ PreconnectedSpace W := by
  intro hW
  let := hW
  obtain ⟨s, hs, hps⟩ := hX W p hp hcard
  have hinj := covering_injective_of_section hp hs hps x₀
  obtain ⟨a, b, hab, _⟩ := Nat.card_eq_two_iff.mp (hcard x₀)
  exact hab (Subtype.ext (hinj (a.property.trans b.property.symm)))

end CoverCriterion
end

section
namespace LoopCovers
open Set Topology TopologicalSpace
variable {X : Type*} [TopologicalSpace X]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_pi2_vanishing.PathCover, obligation o052, Submission/Obl/hs_surface_pi2_vanishing/PathCover.lean:22-25, lib 73afa41051ce.
/-- A point of the path-class covering, before equipping it with its topology. -/
structure PathCover (x₀ : X) where
  point : X
  pathClass : Path.Homotopic.Quotient x₀ point

end LoopCovers
end

section
namespace LoopCovers
open Set Topology TopologicalSpace
variable {X : Type*} [TopologicalSpace X]
namespace PathCover
variable {x₀ : X}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_pi2_vanishing.PathCover.ext, obligation o052, Submission/Obl/hs_surface_pi2_vanishing/PathCover.lean:31-37, lib 73afa41051ce.
theorem ext {a b : PathCover x₀} (h : a.point = b.point)
    (hc : a.pathClass = b.pathClass.cast rfl h) : a = b := by
  cases a
  cases b
  cases h
  congr
  simpa using hc

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_pi2_vanishing.PathCover.sheet, obligation o052, Submission/Obl/hs_surface_pi2_vanishing/PathCover.lean:39-42, lib 73afa41051ce.
/-- The sheet obtained by extending a path class inside `U`. -/
def sheet (U : Set X) (a : PathCover x₀) : Set (PathCover x₀) :=
  {b | ∃ p : Path a.point b.point,
    (∀ t, p t ∈ U) ∧ a.pathClass.trans (Path.Homotopic.Quotient.mk p) = b.pathClass}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_pi2_vanishing.PathCover.mem_sheet_self, obligation o052, Submission/Obl/hs_surface_pi2_vanishing/PathCover.lean:44-46, lib 73afa41051ce.
theorem mem_sheet_self {U : Set X} {a : PathCover x₀} (ha : a.point ∈ U) :
    a ∈ sheet U a := by
  exact ⟨Path.refl a.point, fun _ => ha, by simp⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_pi2_vanishing.PathCover.point_mem_of_mem_sheet, obligation o052, Submission/Obl/hs_surface_pi2_vanishing/PathCover.lean:48-51, lib 73afa41051ce.
theorem point_mem_of_mem_sheet {U : Set X} {a b : PathCover x₀}
    (hb : b ∈ sheet U a) : b.point ∈ U := by
  obtain ⟨p, hp, _⟩ := hb
  simpa using hp 1

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_pi2_vanishing.PathCover.sheet_subset, obligation o052, Submission/Obl/hs_surface_pi2_vanishing/PathCover.lean:53-66, lib 73afa41051ce.
theorem sheet_subset {U V : Set X} {a b : PathCover x₀}
    (hb : b ∈ sheet U a) (hVU : V ⊆ U) : sheet V b ⊆ sheet U a := by
  obtain ⟨p, hp, hpclass⟩ := hb
  rintro c ⟨q, hq, hqclass⟩
  refine ⟨p.trans q, ?_, ?_⟩
  · intro t
    have ht : p.trans q t ∈ range p ∪ range q := by
      rw [← Path.trans_range]
      exact mem_range_self t
    rcases ht with ⟨s, hs⟩ | ⟨s, hs⟩
    · exact hs ▸ hp s
    · exact hs ▸ hVU (hq s)
  · rw [Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.trans_assoc,
      hpclass, hqclass]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_pi2_vanishing.PathCover.sheets, obligation o052, Submission/Obl/hs_surface_pi2_vanishing/PathCover.lean:68-70, lib 73afa41051ce.
/-- The family of open sheets used to define the covering topology. -/
def sheets (x₀ : X) : Set (Set (PathCover x₀)) :=
  {s | ∃ U : Set X, IsOpen U ∧ ∃ a : PathCover x₀, s = sheet U a}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_pi2_vanishing.PathCover.topology, obligation o052, Submission/Obl/hs_surface_pi2_vanishing/PathCover.lean:72-73, lib 73afa41051ce.
scoped instance topology (x₀ : X) : TopologicalSpace (PathCover x₀) :=
  .generateFrom (sheets x₀)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_pi2_vanishing.PathCover.sheets_basis, obligation o052, Submission/Obl/hs_surface_pi2_vanishing/PathCover.lean:75-83, lib 73afa41051ce.
theorem sheets_basis (x₀ : X) : IsTopologicalBasis (sheets x₀) := by
  refine ⟨?_, ?_, rfl⟩
  · rintro _ ⟨U, hU, a, rfl⟩ _ ⟨V, hV, b, rfl⟩ c ⟨hcU, hcV⟩
    refine ⟨sheet (U ∩ V) c, ⟨U ∩ V, hU.inter hV, c, rfl⟩,
      mem_sheet_self ⟨point_mem_of_mem_sheet hcU, point_mem_of_mem_sheet hcV⟩, ?_⟩
    exact subset_inter (sheet_subset hcU inter_subset_left) (sheet_subset hcV inter_subset_right)
  · apply eq_univ_of_forall
    intro a
    exact ⟨sheet univ a, ⟨univ, isOpen_univ, a, rfl⟩, mem_sheet_self (mem_univ _)⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_pi2_vanishing.PathCover.isOpen_sheet, obligation o052, Submission/Obl/hs_surface_pi2_vanishing/PathCover.lean:85-87, lib 73afa41051ce.
theorem isOpen_sheet {U : Set X} (hU : IsOpen U) (a : PathCover x₀) :
    IsOpen (sheet U a) :=
  (sheets_basis x₀).isOpen ⟨U, hU, a, rfl⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_pi2_vanishing.PathCover.continuous_point, obligation o052, Submission/Obl/hs_surface_pi2_vanishing/PathCover.lean:89-95, lib 73afa41051ce.
@[local fun_prop] theorem continuous_point : Continuous (point : PathCover x₀ → X) := by
  apply continuous_def.mpr
  intro U hU
  apply (sheets_basis x₀).isOpen_iff.mpr
  intro a ha
  exact ⟨sheet U a, ⟨U, hU, a, rfl⟩, mem_sheet_self ha,
    fun _ hb => point_mem_of_mem_sheet hb⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_pi2_vanishing.PathCover.image_point_sheet, obligation o052, Submission/Obl/hs_surface_pi2_vanishing/PathCover.lean:97-104, lib 73afa41051ce.
theorem image_point_sheet (U : Set X) (a : PathCover x₀) :
    point '' sheet U a = pathComponentIn U a.point := by
  ext y
  constructor
  · rintro ⟨b, ⟨p, hp, _⟩, rfl⟩
    exact ⟨p, hp⟩
  · rintro ⟨p, hp⟩
    exact ⟨⟨y, a.pathClass.trans (Path.Homotopic.Quotient.mk p)⟩, ⟨p, hp, rfl⟩, rfl⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_pi2_vanishing.PathCover.isOpenMap_point, obligation o052, Submission/Obl/hs_surface_pi2_vanishing/PathCover.lean:106-111, lib 73afa41051ce.
theorem isOpenMap_point [LocallyPathConnectedSpace X] :
    IsOpenMap (point : PathCover x₀ → X) := by
  apply (sheets_basis x₀).isOpenMap_iff.mpr
  rintro _ ⟨U, hU, a, rfl⟩
  rw [image_point_sheet]
  exact hU.pathComponentIn _

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_pi2_vanishing.PathCover.pathClass_eq_of_simplyConnected, obligation o052, Submission/Obl/hs_surface_pi2_vanishing/PathCover.lean:113-125, lib 73afa41051ce.
/-- Paths lying in a simply connected open set have the same ambient homotopy class. -/
theorem pathClass_eq_of_simplyConnected {U : Set X} [SimplyConnectedSpace U]
    {x y : X} (p q : Path x y) (hp : ∀ t, p t ∈ U) (hq : ∀ t, q t ∈ U) :
    Path.Homotopic.Quotient.mk p = Path.Homotopic.Quotient.mk q := by
  let p' : Path (⟨x, by simpa using hp 0⟩ : U) ⟨y, by simpa using hp 1⟩ :=
    ⟨⟨fun t => ⟨p t, hp t⟩, p.continuous.subtype_mk _⟩,
      Subtype.ext p.source, Subtype.ext p.target⟩
  let q' : Path (⟨x, by simpa using hp 0⟩ : U) ⟨y, by simpa using hp 1⟩ :=
    ⟨⟨fun t => ⟨q t, hq t⟩, q.continuous.subtype_mk _⟩,
      Subtype.ext q.source, Subtype.ext q.target⟩
  have h := (SimplyConnectedSpace.paths_homotopic p' q').map
    (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X))
  exact Quotient.sound h

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_pi2_vanishing.PathCover.point_injOn_sheet, obligation o052, Submission/Obl/hs_surface_pi2_vanishing/PathCover.lean:127-134, lib 73afa41051ce.
theorem point_injOn_sheet {U : Set X} [SimplyConnectedSpace U] (a : PathCover x₀) :
    InjOn point (sheet U a) := by
  rintro ⟨y, β⟩ ⟨p, hp, hpβ⟩ ⟨z, γ⟩ ⟨q, hq, hqγ⟩ h
  dsimp only at h
  subst z
  congr 1
  exact hpβ.symm.trans ((congrArg a.pathClass.trans
    (pathClass_eq_of_simplyConnected p q hp hq)).trans hqγ)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_pi2_vanishing.PathCover.sheetProjection, obligation o052, Submission/Obl/hs_surface_pi2_vanishing/PathCover.lean:136-138, lib 73afa41051ce.
/-- Restrict the endpoint projection to one sheet. -/
def sheetProjection {U : Set X} (a : PathCover x₀) : sheet U a → U :=
  fun b => ⟨b.1.point, point_mem_of_mem_sheet b.2⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_pi2_vanishing.PathCover.sheet_index_unique, obligation o052, Submission/Obl/hs_surface_pi2_vanishing/PathCover.lean:176-186, lib 73afa41051ce.
theorem sheet_index_unique {U : Set X} [SimplyConnectedSpace U] {u : X}
    {α β : Path.Homotopic.Quotient x₀ u} {b : PathCover x₀}
    (hα : b ∈ sheet U ⟨u, α⟩) (hβ : b ∈ sheet U ⟨u, β⟩) : α = β := by
  obtain ⟨p, hp, hpα⟩ := hα
  obtain ⟨q, hq, hqβ⟩ := hβ
  have hpq := pathClass_eq_of_simplyConnected p q hp hq
  have h : α.trans (Path.Homotopic.Quotient.mk p) =
      β.trans (Path.Homotopic.Quotient.mk p) := by
    exact hpα.trans ((congrArg β.trans hpq).trans hqβ).symm
  have h' := congrArg (fun r => r.trans (Path.Homotopic.Quotient.mk p).symm) h
  simpa using h'

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_pi2_vanishing.PathCover.extend, obligation o052, Submission/Obl/hs_surface_pi2_vanishing/PathCover.lean:276-280, lib 73afa41051ce.
/-- Extend a path class by the initial segments of a path in the base. -/
def extend (a : PathCover x₀) {y : X} (γ : Path a.point y) (t : unitInterval) :
    PathCover x₀ :=
  ⟨γ t, (a.pathClass.cast rfl γ.source).trans
    (Path.Homotopic.Quotient.mk (γ.subpath 0 t))⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_pi2_vanishing.PathCover.extend_mem_sheet, obligation o052, Submission/Obl/hs_surface_pi2_vanishing/PathCover.lean:282-287, lib 73afa41051ce.
theorem extend_mem_sheet (a : PathCover x₀) {y : X} (γ : Path a.point y)
    (s t : unitInterval) {U : Set X} (hγ : ∀ v, γ.subpath s t v ∈ U) :
    extend a γ t ∈ sheet U (extend a γ s) := by
  refine ⟨γ.subpath s t, hγ, ?_⟩
  simp only [extend, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.mk_subpath_trans_mk_subpath]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_pi2_vanishing.PathCover.continuous_extend, obligation o052, Submission/Obl/hs_surface_pi2_vanishing/PathCover.lean:289-314, lib 73afa41051ce.
@[local fun_prop] theorem continuous_extend (a : PathCover x₀) {y : X} (γ : Path a.point y) :
    Continuous (extend a γ) := by
  let : LocallyPathConnectedSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  apply (sheets_basis x₀).continuous_iff.mpr
  rintro _ ⟨U, hU, b, rfl⟩
  apply isOpen_iff_mem_nhds.mpr
  intro t ht
  have htU : γ t ∈ U := point_mem_of_mem_sheet ht
  let V := pathComponentIn (γ ⁻¹' U) t
  have hV : IsOpen V := (hU.preimage γ.continuous).pathComponentIn t
  have htV : t ∈ V := mem_pathComponentIn_self htU
  have hconn : IsPathConnected V :=
    isPathConnected_pathComponentIn (show t ∈ γ ⁻¹' U from htU)
  have hord : OrdConnected V := hconn.isConnected.isPreconnected.ordConnected
  apply Filter.mem_of_superset (hV.mem_nhds htV)
  intro s hs
  apply sheet_subset ht (Subset.rfl (s := U))
  apply extend_mem_sheet
  intro v
  have hv : γ.subpath t s v ∈ γ '' uIcc t s := by
    rw [← Path.range_subpath]
    exact mem_range_self v
  obtain ⟨r, hr, hrγ⟩ := hv
  have hrV : r ∈ γ ⁻¹' U := pathComponentIn_subset (hord.uIcc_subset htV hs hr)
  exact hrγ ▸ hrV

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_pi2_vanishing.PathCover.extend_zero, obligation o052, Submission/Obl/hs_surface_pi2_vanishing/PathCover.lean:316-319, lib 73afa41051ce.
@[local simp] theorem extend_zero (a : PathCover x₀) {y : X} (γ : Path a.point y) :
    extend a γ 0 = a := by
  apply ext γ.source
  simp [extend]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_pi2_vanishing.PathCover.quotient_cast_trans, obligation o052, Submission/Obl/hs_surface_pi2_vanishing/PathCover.lean:321-328, lib 73afa41051ce.
theorem quotient_cast_trans {x y z x' y' z' : X}
    (α : Path.Homotopic.Quotient x y) (β : Path.Homotopic.Quotient y z)
    (hx : x' = x) (hy : y' = y) (hz : z' = z) :
    (α.cast hx hy).trans (β.cast hy hz) = (α.trans β).cast hx hz := by
  cases hx
  cases hy
  cases hz
  simp

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_pi2_vanishing.PathCover.extend_one, obligation o052, Submission/Obl/hs_surface_pi2_vanishing/PathCover.lean:330-334, lib 73afa41051ce.
@[local simp] theorem extend_one (a : PathCover x₀) {y : X} (γ : Path a.point y) :
    extend a γ 1 = ⟨y, a.pathClass.trans (Path.Homotopic.Quotient.mk γ)⟩ := by
  apply ext γ.target
  simp only [extend, Path.subpath_zero_one, Path.Homotopic.Quotient.mk_cast,
    quotient_cast_trans]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_pi2_vanishing.PathCover.liftPath, obligation o052, Submission/Obl/hs_surface_pi2_vanishing/PathCover.lean:336-339, lib 73afa41051ce.
/-- The canonical lift of a path, obtained by extending its initial path class. -/
def liftPath (a : PathCover x₀) {y : X} (γ : Path a.point y) :
    Path a ⟨y, a.pathClass.trans (Path.Homotopic.Quotient.mk γ)⟩ :=
  ⟨⟨extend a γ, continuous_extend a γ⟩, extend_zero a γ, extend_one a γ⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_pi2_vanishing.PathCover.basePoint, obligation o052, Submission/Obl/hs_surface_pi2_vanishing/PathCover.lean:341-342, lib 73afa41051ce.
/-- The distinguished point represented by the constant path. -/
def basePoint (x₀ : X) : PathCover x₀ := ⟨x₀, .refl x₀⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_pi2_vanishing.PathCover.joined_basePoint, obligation o052, Submission/Obl/hs_surface_pi2_vanishing/PathCover.lean:344-351, lib 73afa41051ce.
theorem joined_basePoint (a : PathCover x₀) : Joined (basePoint x₀) a := by
  rcases a with ⟨y, α⟩
  induction α using Path.Homotopic.Quotient.ind with
  | mk γ =>
    have h : Joined (basePoint x₀)
        ⟨y, (basePoint x₀).pathClass.trans (Path.Homotopic.Quotient.mk γ)⟩ :=
      ⟨liftPath (basePoint x₀) γ⟩
    simpa only [basePoint, Path.Homotopic.Quotient.refl_trans] using h

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_pi2_vanishing.PathCover.pathConnectedSpace, obligation o052, Submission/Obl/hs_surface_pi2_vanishing/PathCover.lean:353-355, lib 73afa41051ce.
scoped instance pathConnectedSpace (x₀ : X) : PathConnectedSpace (PathCover x₀) where
  nonempty := ⟨basePoint x₀⟩
  joined a b := (joined_basePoint a).symm.trans (joined_basePoint b)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_pi2_vanishing.PathCover.point_surjective, obligation o052, Submission/Obl/hs_surface_pi2_vanishing/PathCover.lean:357-359, lib 73afa41051ce.
theorem point_surjective [PathConnectedSpace X] :
    Function.Surjective (point : PathCover x₀ → X) :=
  fun y => ⟨⟨y, Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ y)⟩, rfl⟩

end PathCover
end LoopCovers
end

section
namespace SurfacePrimeOuterAction
open CategoryTheory unitInterval
variable {X : Type*} [TopologicalSpace X]
variable {Y : Type*} [TopologicalSpace Y]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_prime_outer_action.pq_symm_symm, obligation o083, Submission/Obl/hs_surface_prime_outer_action/InducedHom.lean:30-32, lib 73afa41051ce.
theorem pq_symm_symm {x y : X} (a : Path.Homotopic.Quotient x y) : a.symm.symm = a := by
  induction a using Path.Homotopic.Quotient.ind with | mk a => ?_
  rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_symm, Path.symm_symm]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_prime_outer_action.pq_trans_symm, obligation o083, Submission/Obl/hs_surface_prime_outer_action/InducedHom.lean:34-40, lib 73afa41051ce.
theorem pq_trans_symm {x y z : X} (a : Path.Homotopic.Quotient x y) (b : Path.Homotopic.Quotient y z) :
    (a.trans b).symm = b.symm.trans a.symm := by
  induction a using Path.Homotopic.Quotient.ind with | mk a => ?_
  induction b using Path.Homotopic.Quotient.ind with | mk b => ?_
  rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
    ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_symm,
    ← Path.Homotopic.Quotient.mk_trans, Path.trans_symm]

end SurfacePrimeOuterAction
end

section
namespace SubgroupCovers
open Set Topology
open LoopCovers
open SurfacePrimeOuterAction
open scoped LoopCovers.PathCover
variable {X : Type*} [TopologicalSpace X] {x₀ : X}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_image_subgroup_cover.pathCoverTranslate, obligation o149, Submission/Obl/hs_surface_image_subgroup_cover/PathCoverAction.lean:22-25, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o082/x0221 work, commit
--     `17b52df646e953f78f30dd16a0672a9f8e2e3b06`, `Submission/Obl/hs_invariant_surface_model/PathCoverAction.lean`.
/-- Prepending the inverse loop agrees with Mathlib's fundamental-group
multiplication convention and defines a left deck action. -/
def pathCoverTranslate (g : FundamentalGroup X x₀) (a : PathCover x₀) : PathCover x₀ :=
  ⟨a.point, (FundamentalGroup.toPath g).symm.trans a.pathClass⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_image_subgroup_cover.pathCoverTranslate_point, obligation o149, Submission/Obl/hs_surface_image_subgroup_cover/PathCoverAction.lean:27-28, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o082/x0221 work, commit
--     `17b52df646e953f78f30dd16a0672a9f8e2e3b06`, `Submission/Obl/hs_invariant_surface_model/PathCoverAction.lean`.
@[local simp] theorem pathCoverTranslate_point (g : FundamentalGroup X x₀) (a : PathCover x₀) :
    (pathCoverTranslate g a).point = a.point := rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_image_subgroup_cover.pathCoverTranslate_one, obligation o149, Submission/Obl/hs_surface_image_subgroup_cover/PathCoverAction.lean:30-37, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o082/x0221 work, commit
--     `17b52df646e953f78f30dd16a0672a9f8e2e3b06`, `Submission/Obl/hs_invariant_surface_model/PathCoverAction.lean`.
theorem pathCoverTranslate_one (a : PathCover x₀) : pathCoverTranslate 1 a = a := by
  change PathCover.mk a.point ((Path.Homotopic.Quotient.refl x₀).symm.trans a.pathClass) =
    PathCover.mk a.point a.pathClass
  apply congrArg (PathCover.mk a.point)
  have hunit : (Path.Homotopic.Quotient.refl x₀).symm = Path.Homotopic.Quotient.refl x₀ := by
    rw [← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_symm]
    rfl
  rw [hunit, Path.Homotopic.Quotient.refl_trans]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_image_subgroup_cover.pathCoverTranslate_mul, obligation o149, Submission/Obl/hs_surface_image_subgroup_cover/PathCoverAction.lean:39-46, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o082/x0221 work, commit
--     `17b52df646e953f78f30dd16a0672a9f8e2e3b06`, `Submission/Obl/hs_invariant_surface_model/PathCoverAction.lean`.
theorem pathCoverTranslate_mul (g h : FundamentalGroup X x₀) (a : PathCover x₀) :
    pathCoverTranslate (g * h) a = pathCoverTranslate g (pathCoverTranslate h a) := by
  change PathCover.mk a.point (((FundamentalGroup.toPath h).trans
    (FundamentalGroup.toPath g)).symm.trans a.pathClass) =
    PathCover.mk a.point ((FundamentalGroup.toPath g).symm.trans
      ((FundamentalGroup.toPath h).symm.trans a.pathClass))
  apply congrArg (PathCover.mk a.point)
  simp only [pq_trans_symm, Path.Homotopic.Quotient.trans_assoc]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_image_subgroup_cover.pathCoverAction, obligation o149, Submission/Obl/hs_surface_image_subgroup_cover/PathCoverAction.lean:48-51, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o082/x0221 work, commit
--     `17b52df646e953f78f30dd16a0672a9f8e2e3b06`, `Submission/Obl/hs_invariant_surface_model/PathCoverAction.lean`.
scoped instance pathCoverAction (x₀ : X) : MulAction (FundamentalGroup X x₀) (PathCover x₀) where
  smul := pathCoverTranslate
  one_smul := pathCoverTranslate_one
  mul_smul := pathCoverTranslate_mul

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_image_subgroup_cover.pathCoverTranslate_sheet, obligation o149, Submission/Obl/hs_surface_image_subgroup_cover/PathCoverAction.lean:53-60, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o082/x0221 work, commit
--     `17b52df646e953f78f30dd16a0672a9f8e2e3b06`, `Submission/Obl/hs_invariant_surface_model/PathCoverAction.lean`.
theorem pathCoverTranslate_sheet {U : Set X} (g : FundamentalGroup X x₀)
    {a b : PathCover x₀} (hb : b ∈ PathCover.sheet U a) :
    pathCoverTranslate g b ∈ PathCover.sheet U (pathCoverTranslate g a) := by
  obtain ⟨p, hp, he⟩ := hb
  refine ⟨p, hp, ?_⟩
  change ((FundamentalGroup.toPath g).symm.trans a.pathClass).trans
    (Path.Homotopic.Quotient.mk p) = (FundamentalGroup.toPath g).symm.trans b.pathClass
  rw [Path.Homotopic.Quotient.trans_assoc, he]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_image_subgroup_cover.continuous_pathCoverTranslate, obligation o149, Submission/Obl/hs_surface_image_subgroup_cover/PathCoverAction.lean:62-72, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o082/x0221 work, commit
--     `17b52df646e953f78f30dd16a0672a9f8e2e3b06`, `Submission/Obl/hs_invariant_surface_model/PathCoverAction.lean`.
theorem continuous_pathCoverTranslate (g : FundamentalGroup X x₀) :
    Continuous (pathCoverTranslate g) := by
  apply (PathCover.sheets_basis x₀).continuous_iff.mpr
  rintro _ ⟨U, hU, a, rfl⟩
  apply (PathCover.sheets_basis x₀).isOpen_iff.mpr
  intro b hb
  change pathCoverTranslate g b ∈ PathCover.sheet U a at hb
  refine ⟨PathCover.sheet U b, ⟨U, hU, b, rfl⟩,
    PathCover.mem_sheet_self (PathCover.point_mem_of_mem_sheet (b := pathCoverTranslate g b) hb), ?_⟩
  intro c hc
  exact PathCover.sheet_subset hb (Subset.refl U) (pathCoverTranslate_sheet g hc)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_image_subgroup_cover.pathCoverTranslate_free, obligation o149, Submission/Obl/hs_surface_image_subgroup_cover/PathCoverAction.lean:78-93, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o082/x0221 work, commit
--     `17b52df646e953f78f30dd16a0672a9f8e2e3b06`, `Submission/Obl/hs_invariant_surface_model/PathCoverAction.lean`.
theorem pathCoverTranslate_free (g : FundamentalGroup X x₀) (a : PathCover x₀)
    (h : pathCoverTranslate g a = a) : g = 1 := by
  have he : (FundamentalGroup.toPath g).symm.trans a.pathClass = a.pathClass := by
    cases a
    simpa only [pathCoverTranslate, PathCover.mk.injEq, true_and,
      heq_eq_eq] using h
  have h' := congrArg (fun q => q.trans a.pathClass.symm) he
  rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl] at h'
  have h'' := congrArg Path.Homotopic.Quotient.symm h'
  have hunit : (Path.Homotopic.Quotient.refl x₀).symm = Path.Homotopic.Quotient.refl x₀ := by
    rw [← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_symm]
    rfl
  have h''' : FundamentalGroup.toPath g = Path.Homotopic.Quotient.refl x₀ := by
    simpa only [pq_symm_symm, hunit] using h''
  exact congrArg FundamentalGroup.fromPath h'''

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_image_subgroup_cover.pathCover_point_eq_iff_orbit, obligation o149, Submission/Obl/hs_surface_image_subgroup_cover/PathCoverAction.lean:95-111, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o082/x0221 work, commit
--     `17b52df646e953f78f30dd16a0672a9f8e2e3b06`, `Submission/Obl/hs_invariant_surface_model/PathCoverAction.lean`.
/-- Two points of the universal path cover have the same endpoint precisely
when one is a deck translate of the other. -/
theorem pathCover_point_eq_iff_orbit (a b : PathCover x₀) :
    a.point = b.point ↔ a ∈ MulAction.orbit (FundamentalGroup X x₀) b := by
  constructor
  · intro h
    rcases a with ⟨y, α⟩
    rcases b with ⟨z, β⟩
    dsimp only at h
    subst z
    refine ⟨FundamentalGroup.fromPath (β.trans α.symm), ?_⟩
    change PathCover.mk y ((β.trans α.symm).symm.trans β) = PathCover.mk y α
    apply congrArg (PathCover.mk y)
    simp only [pq_trans_symm, pq_symm_symm, Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]
  · rintro ⟨g, rfl⟩
    rfl

end SubgroupCovers
end

section
namespace SubgroupCovers
open Set Topology
open LoopCovers
open scoped LoopCovers.PathCover
open scoped SubgroupCovers
variable {X : Type*} [TopologicalSpace X] {x₀ : X}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_image_subgroup_cover.SubgroupPathCover, obligation o149, Submission/Obl/hs_surface_image_subgroup_cover/SubgroupPathCover.lean:21-23, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o082/x0221 work, commit
--     `17b52df646e953f78f30dd16a0672a9f8e2e3b06`, `Submission/Obl/hs_invariant_surface_model/SubgroupPathCover.lean`.
/-- The quotient of the universal path cover by a subgroup of deck transformations. -/
abbrev SubgroupPathCover (H : Subgroup (FundamentalGroup X x₀)) :=
  Quotient (MulAction.orbitRel H (PathCover x₀))

end SubgroupCovers
end

section
namespace SubgroupCovers
open Set Topology
open LoopCovers
open scoped LoopCovers.PathCover
open scoped SubgroupCovers
variable {X : Type*} [TopologicalSpace X] {x₀ : X}
namespace SubgroupPathCover
variable (H : Subgroup (FundamentalGroup X x₀))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_image_subgroup_cover.SubgroupPathCover.mk, obligation o149, Submission/Obl/hs_surface_image_subgroup_cover/SubgroupPathCover.lean:29-29, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o082/x0221 work, commit
--     `17b52df646e953f78f30dd16a0672a9f8e2e3b06`, `Submission/Obl/hs_invariant_surface_model/SubgroupPathCover.lean`.
def mk : PathCover x₀ → SubgroupPathCover H := Quotient.mk _

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_image_subgroup_cover.SubgroupPathCover.mk_eq_iff, obligation o149, Submission/Obl/hs_surface_image_subgroup_cover/SubgroupPathCover.lean:31-32, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o082/x0221 work, commit
--     `17b52df646e953f78f30dd16a0672a9f8e2e3b06`, `Submission/Obl/hs_invariant_surface_model/SubgroupPathCover.lean`.
theorem mk_eq_iff {a b : PathCover x₀} :
    mk H a = mk H b ↔ ∃ g : H, pathCoverTranslate g.val b = a := Quotient.eq''

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_image_subgroup_cover.SubgroupPathCover.point, obligation o149, Submission/Obl/hs_surface_image_subgroup_cover/SubgroupPathCover.lean:34-37, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o082/x0221 work, commit
--     `17b52df646e953f78f30dd16a0672a9f8e2e3b06`, `Submission/Obl/hs_invariant_surface_model/SubgroupPathCover.lean`.
def point : SubgroupPathCover H → X :=
  Quotient.lift PathCover.point fun _ _ h => by
    obtain ⟨g, rfl⟩ := h
    rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_image_subgroup_cover.SubgroupPathCover.point_mk, obligation o149, Submission/Obl/hs_surface_image_subgroup_cover/SubgroupPathCover.lean:39-39, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o082/x0221 work, commit
--     `17b52df646e953f78f30dd16a0672a9f8e2e3b06`, `Submission/Obl/hs_invariant_surface_model/SubgroupPathCover.lean`.
@[local simp] theorem point_mk (a : PathCover x₀) : point H (mk H a) = a.point := rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_image_subgroup_cover.SubgroupPathCover.continuous_mk, obligation o149, Submission/Obl/hs_surface_image_subgroup_cover/SubgroupPathCover.lean:41-41, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o082/x0221 work, commit
--     `17b52df646e953f78f30dd16a0672a9f8e2e3b06`, `Submission/Obl/hs_invariant_surface_model/SubgroupPathCover.lean`.
theorem continuous_mk : Continuous (mk H) := continuous_quotient_mk'

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_image_subgroup_cover.SubgroupPathCover.isOpenMap_mk, obligation o149, Submission/Obl/hs_surface_image_subgroup_cover/SubgroupPathCover.lean:43-45, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o082/x0221 work, commit
--     `17b52df646e953f78f30dd16a0672a9f8e2e3b06`, `Submission/Obl/hs_invariant_surface_model/SubgroupPathCover.lean`.
theorem isOpenMap_mk : IsOpenMap (mk H) := by
  let : ContinuousConstSMul H (PathCover x₀) := ⟨fun g => continuous_pathCoverTranslate g.val⟩
  exact isOpenMap_quotient_mk'_mul

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_image_subgroup_cover.SubgroupPathCover.continuous_point, obligation o149, Submission/Obl/hs_surface_image_subgroup_cover/SubgroupPathCover.lean:47-48, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o082/x0221 work, commit
--     `17b52df646e953f78f30dd16a0672a9f8e2e3b06`, `Submission/Obl/hs_invariant_surface_model/SubgroupPathCover.lean`.
theorem continuous_point : Continuous (point H) :=
  PathCover.continuous_point.quotient_lift _

end SubgroupPathCover
end SubgroupCovers
end

section
namespace SubgroupCovers
open Set Topology
open LoopCovers
open scoped LoopCovers.PathCover
open scoped SubgroupCovers
variable {X : Type*} [TopologicalSpace X] {x₀ : X}
namespace SubgroupPathCover
variable (H : Subgroup (FundamentalGroup X x₀))
variable [LocallyPathConnectedSpace X]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_image_subgroup_cover.SubgroupPathCover.exists_fiber_representative, obligation o149, Submission/Obl/hs_surface_image_subgroup_cover/SubgroupPathCover.lean:83-95, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o082/x0221 work, commit
--     `17b52df646e953f78f30dd16a0672a9f8e2e3b06`, `Submission/Obl/hs_invariant_surface_model/SubgroupPathCover.lean`.
omit [LocallyPathConnectedSpace X] in
/-- Each point of a fiber has a path-class representative with that exact endpoint. -/
theorem exists_fiber_representative (u : X) (a : (point H) ⁻¹' {u}) :
    ∃ α : Path.Homotopic.Quotient x₀ u, mk H ⟨u, α⟩ = a.val := by
  obtain ⟨b, hb⟩ := Quotient.mk_surjective a.val
  change mk H b = a.val at hb
  have he : b.point = u := by
    have hp := a.property
    change point H a.val = u at hp
    simpa only [← hb, point_mk] using hp
  rcases b with ⟨z, β⟩
  dsimp only at he
  subst z
  exact ⟨β, hb⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_image_subgroup_cover.SubgroupPathCover.fiberRepresentative, obligation o149, Submission/Obl/hs_surface_image_subgroup_cover/SubgroupPathCover.lean:97-98, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o082/x0221 work, commit
--     `17b52df646e953f78f30dd16a0672a9f8e2e3b06`, `Submission/Obl/hs_invariant_surface_model/SubgroupPathCover.lean`.
def fiberRepresentative (u : X) (a : (point H) ⁻¹' {u}) :
    Path.Homotopic.Quotient x₀ u := (exists_fiber_representative H u a).choose

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_image_subgroup_cover.SubgroupPathCover.fiberRepresentative_spec, obligation o149, Submission/Obl/hs_surface_image_subgroup_cover/SubgroupPathCover.lean:100-102, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o082/x0221 work, commit
--     `17b52df646e953f78f30dd16a0672a9f8e2e3b06`, `Submission/Obl/hs_invariant_surface_model/SubgroupPathCover.lean`.
theorem fiberRepresentative_spec (u : X) (a : (point H) ⁻¹' {u}) :
    mk H ⟨u, fiberRepresentative H u a⟩ = a.val :=
  (exists_fiber_representative H u a).choose_spec

end SubgroupPathCover
end SubgroupCovers
end

section
namespace CoverCriterion
open Set Topology
open LoopCovers
open SubgroupCovers
open scoped LoopCovers.PathCover
open scoped SubgroupCovers
namespace SmallSheets
variable {X : Type*} [TopologicalSpace X] {x₀ : X}
variable {U V : Set X} [SimplyConnectedSpace V] (hUV : U ⊆ V)
include hUV

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_sections_iff_mod_two_homology_zero.SmallSheets.sheet_mono, obligation o360, Submission/Obl/hs_double_cover_sections_iff_mod_two_homology_zero/SmallSheets.lean:23-25, lib 73afa41051ce.
omit [SimplyConnectedSpace V] in
theorem sheet_mono (a : PathCover x₀) : PathCover.sheet U a ⊆ PathCover.sheet V a := by
  rintro b ⟨p, hp, he⟩
  exact ⟨p, fun t => hUV (hp t), he⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_sections_iff_mod_two_homology_zero.SmallSheets.point_injOn, obligation o360, Submission/Obl/hs_double_cover_sections_iff_mod_two_homology_zero/SmallSheets.lean:27-28, lib 73afa41051ce.
theorem point_injOn (a : PathCover x₀) : Set.InjOn PathCover.point (PathCover.sheet U a) :=
  (PathCover.point_injOn_sheet (U := V) a).mono (sheet_mono hUV a)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_sections_iff_mod_two_homology_zero.SmallSheets.index_unique, obligation o360, Submission/Obl/hs_double_cover_sections_iff_mod_two_homology_zero/SmallSheets.lean:30-32, lib 73afa41051ce.
theorem index_unique {u : X} {α β : Path.Homotopic.Quotient x₀ u} {b : PathCover x₀}
    (ha : b ∈ PathCover.sheet U ⟨u, α⟩) (hb : b ∈ PathCover.sheet U ⟨u, β⟩) : α = β :=
  PathCover.sheet_index_unique (sheet_mono hUV _ ha) (sheet_mono hUV _ hb)

end SmallSheets
end CoverCriterion
end

section
namespace CoverCriterion
open Set Topology
open LoopCovers
open SubgroupCovers
open scoped LoopCovers.PathCover
open scoped SubgroupCovers
namespace SmallSheets
variable {X : Type*} [TopologicalSpace X] {x₀ : X}
variable {U V : Set X} [SimplyConnectedSpace V] (hUV : U ⊆ V)
include hUV
variable [LocallyPathConnectedSpace X] [PathConnectedSpace U] (hU : IsOpen U)
include hU

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_sections_iff_mod_two_homology_zero.SmallSheets.homeomorph, obligation o360, Submission/Obl/hs_double_cover_sections_iff_mod_two_homology_zero/SmallSheets.lean:38-53, lib 73afa41051ce.
/-- A sheet is a copy of an open path-connected set when all its paths have
unique homotopy classes in the ambient space. -/
def homeomorph (a : PathCover x₀) (ha : a.point ∈ U) : PathCover.sheet U a ≃ₜ U := by
  have hbij : Function.Bijective (PathCover.sheetProjection (U := U) a) := by
    constructor
    · intro b c h
      exact Subtype.ext (point_injOn hUV a b.2 c.2 (congrArg Subtype.val h))
    · intro y
      have hy : y.val ∈ PathCover.point '' PathCover.sheet U a := by
        rw [PathCover.image_point_sheet]
        exact (isPathConnected_iff_pathConnectedSpace.mpr inferInstance).joinedIn _ ha _ y.2
      obtain ⟨b, hb, he⟩ := hy
      exact ⟨⟨b, hb⟩, Subtype.ext he⟩
  apply (Equiv.ofBijective (PathCover.sheetProjection a) hbij).toHomeomorphOfContinuousOpen
  · exact (PathCover.continuous_point.comp continuous_subtype_val).subtype_mk _
  · exact (PathCover.isOpenMap_point.domRestrict (PathCover.isOpen_sheet hU a)).codRestrict _

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_sections_iff_mod_two_homology_zero.SmallSheets.sectionMap, obligation o360, Submission/Obl/hs_double_cover_sections_iff_mod_two_homology_zero/SmallSheets.lean:55-56, lib 73afa41051ce.
def sectionMap {u : X} (hu : u ∈ U) (α : Path.Homotopic.Quotient x₀ u) : U → PathCover x₀ :=
  fun y => ((homeomorph hUV hU ⟨u, α⟩ hu).symm y).val

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_sections_iff_mod_two_homology_zero.SmallSheets.section_mem, obligation o360, Submission/Obl/hs_double_cover_sections_iff_mod_two_homology_zero/SmallSheets.lean:58-60, lib 73afa41051ce.
theorem section_mem {u : X} (hu : u ∈ U) (α : Path.Homotopic.Quotient x₀ u) (y : U) :
    sectionMap hUV hU hu α y ∈ PathCover.sheet U ⟨u, α⟩ :=
  ((homeomorph hUV hU ⟨u, α⟩ hu).symm y).property

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_sections_iff_mod_two_homology_zero.SmallSheets.section_point, obligation o360, Submission/Obl/hs_double_cover_sections_iff_mod_two_homology_zero/SmallSheets.lean:62-65, lib 73afa41051ce.
@[local simp] theorem section_point {u : X} (hu : u ∈ U)
    (α : Path.Homotopic.Quotient x₀ u) (y : U) :
    (sectionMap hUV hU hu α y).point = y.val :=
  congrArg Subtype.val ((homeomorph hUV hU ⟨u, α⟩ hu).apply_symm_apply y)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_sections_iff_mod_two_homology_zero.SmallSheets.continuous_section, obligation o360, Submission/Obl/hs_double_cover_sections_iff_mod_two_homology_zero/SmallSheets.lean:67-69, lib 73afa41051ce.
theorem continuous_section {u : X} (hu : u ∈ U) (α : Path.Homotopic.Quotient x₀ u) :
    Continuous (sectionMap hUV hU hu α) :=
  continuous_subtype_val.comp (homeomorph hUV hU ⟨u, α⟩ hu).symm.continuous

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_sections_iff_mod_two_homology_zero.SmallSheets.isOpenMap_section, obligation o360, Submission/Obl/hs_double_cover_sections_iff_mod_two_homology_zero/SmallSheets.lean:71-74, lib 73afa41051ce.
theorem isOpenMap_section {u : X} (hu : u ∈ U) (α : Path.Homotopic.Quotient x₀ u) :
    IsOpenMap (sectionMap hUV hU hu α) :=
  (PathCover.isOpen_sheet hU ⟨u, α⟩).isOpenMap_subtype_val.comp
    (homeomorph hUV hU ⟨u, α⟩ hu).symm.isOpenMap

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_sections_iff_mod_two_homology_zero.SmallSheets.exists_sheet, obligation o360, Submission/Obl/hs_double_cover_sections_iff_mod_two_homology_zero/SmallSheets.lean:77-82, lib 73afa41051ce.
omit hUV hU [SimplyConnectedSpace V] [LocallyPathConnectedSpace X] in
theorem exists_sheet {u : X} (hu : u ∈ U) (b : PathCover x₀) (hb : b.point ∈ U) :
    ∃ α : Path.Homotopic.Quotient x₀ u, b ∈ PathCover.sheet U ⟨u, α⟩ := by
  obtain ⟨p, hp⟩ :=
    (isPathConnected_iff_pathConnectedSpace.mpr (inferInstance : PathConnectedSpace U)).joinedIn _ hu _ hb
  refine ⟨b.pathClass.trans (Path.Homotopic.Quotient.mk p).symm, p, hp, ?_⟩
  simp

end SmallSheets
end CoverCriterion
end

section
namespace CoverCriterion
open Set Topology
open LoopCovers
open SubgroupCovers
open scoped LoopCovers.PathCover
open scoped SubgroupCovers
namespace SmallSheets
variable {X : Type*} [TopologicalSpace X] {x₀ : X}
variable {U V : Set X} [SimplyConnectedSpace V] (hUV : U ⊆ V)
include hUV
variable [LocallyPathConnectedSpace X] [PathConnectedSpace U] (hU : IsOpen U)
include hU
variable (H : Subgroup (FundamentalGroup X x₀))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_sections_iff_mod_two_homology_zero.SmallSheets.quotient_index_unique, obligation o360, Submission/Obl/hs_double_cover_sections_iff_mod_two_homology_zero/SmallSheets.lean:87-97, lib 73afa41051ce.
omit hU [LocallyPathConnectedSpace X] [PathConnectedSpace U] in
theorem quotient_index_unique {u : X} {α β : Path.Homotopic.Quotient x₀ u}
    {a b : PathCover x₀} (ha : a ∈ PathCover.sheet U ⟨u, α⟩)
    (hb : b ∈ PathCover.sheet U ⟨u, β⟩)
    (hab : SubgroupPathCover.mk H a = SubgroupPathCover.mk H b) :
    SubgroupPathCover.mk H ⟨u, α⟩ = SubgroupPathCover.mk H ⟨u, β⟩ := by
  obtain ⟨g, hg⟩ := (SubgroupPathCover.mk_eq_iff H).mp hab
  have ht := pathCoverTranslate_sheet g.val hb
  rw [hg] at ht
  have he := index_unique hUV ha ht
  apply (SubgroupPathCover.mk_eq_iff H).mpr
  exact ⟨g, congrArg (PathCover.mk u) he.symm⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_sections_iff_mod_two_homology_zero.SmallSheets.quotient_section_eq, obligation o360, Submission/Obl/hs_double_cover_sections_iff_mod_two_homology_zero/SmallSheets.lean:99-111, lib 73afa41051ce.
theorem quotient_section_eq {u : X} (hu : u ∈ U)
    {α β : Path.Homotopic.Quotient x₀ u}
    (hab : SubgroupPathCover.mk H ⟨u, α⟩ = SubgroupPathCover.mk H ⟨u, β⟩) (y : U) :
    SubgroupPathCover.mk H (sectionMap hUV hU hu α y) =
      SubgroupPathCover.mk H (sectionMap hUV hU hu β y) := by
  obtain ⟨g, hg⟩ := (SubgroupPathCover.mk_eq_iff H).mp hab
  apply (SubgroupPathCover.mk_eq_iff H).mpr
  refine ⟨g, ?_⟩
  apply point_injOn hUV (⟨u, α⟩ : PathCover x₀)
  · have ht := pathCoverTranslate_sheet g.val (section_mem hUV hU hu β y)
    rwa [hg] at ht
  · exact section_mem hUV hU hu α y
  · simp only [pathCoverTranslate_point, section_point]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_sections_iff_mod_two_homology_zero.SmallSheets.quotientSheetsMap, obligation o360, Submission/Obl/hs_double_cover_sections_iff_mod_two_homology_zero/SmallSheets.lean:113-117, lib 73afa41051ce.
def quotientSheetsMap {u : X} (hu : u ∈ U) :
    U × WithDiscreteTopology ((SubgroupPathCover.point H) ⁻¹' {u}) →
      (SubgroupPathCover.point H) ⁻¹' U :=
  fun z => ⟨SubgroupPathCover.mk H (sectionMap hUV hU hu
    (SubgroupPathCover.fiberRepresentative H u z.2.ofTopology) z.1), by
      change (sectionMap hUV hU hu _ z.1).point ∈ U
      rw [section_point]
      exact z.1.property⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_sections_iff_mod_two_homology_zero.SmallSheets.quotientSheetsMap_bijective, obligation o360, Submission/Obl/hs_double_cover_sections_iff_mod_two_homology_zero/SmallSheets.lean:119-155, lib 73afa41051ce.
theorem quotientSheetsMap_bijective {u : X} (hu : u ∈ U) :
    Function.Bijective (quotientSheetsMap hUV hU H hu) := by
  constructor
  · rintro ⟨y, a⟩ ⟨z, b⟩ h
    have he := congrArg Subtype.val h
    change SubgroupPathCover.mk H (sectionMap hUV hU hu
        (SubgroupPathCover.fiberRepresentative H u a.ofTopology) y) =
      SubgroupPathCover.mk H (sectionMap hUV hU hu
        (SubgroupPathCover.fiberRepresentative H u b.ofTopology) z) at he
    have hyz : y = z := by
      apply Subtype.ext
      simpa only [SubgroupPathCover.point_mk, section_point] using
        congrArg (SubgroupPathCover.point H) he
    have hab : a.ofTopology = b.ofTopology := by
      apply Subtype.ext
      have hi := quotient_index_unique hUV H (section_mem hUV hU hu _ y)
        (section_mem hUV hU hu _ z) he
      simpa only [SubgroupPathCover.fiberRepresentative_spec] using hi
    exact Prod.ext hyz (congrArg (WithTopology.toTopology ⊥) hab)
  · intro a
    obtain ⟨b, hb⟩ := Quotient.mk_surjective a.val
    change SubgroupPathCover.mk H b = a.val at hb
    have hbU : b.point ∈ U := by
      have ha := a.property
      change SubgroupPathCover.point H a.val ∈ U at ha
      simpa only [← hb, SubgroupPathCover.point_mk] using ha
    obtain ⟨α, hα⟩ := exists_sheet hu b hbU
    let c : (SubgroupPathCover.point H) ⁻¹' {u} := ⟨SubgroupPathCover.mk H ⟨u, α⟩, rfl⟩
    refine ⟨(⟨b.point, hbU⟩, WithTopology.toTopology ⊥ c), ?_⟩
    apply Subtype.ext
    change SubgroupPathCover.mk H (sectionMap hUV hU hu
      (SubgroupPathCover.fiberRepresentative H u c) ⟨b.point, hbU⟩) = a.val
    rw [quotient_section_eq hUV hU H hu (SubgroupPathCover.fiberRepresentative_spec H u c)]
    have hs : sectionMap hUV hU hu α ⟨b.point, hbU⟩ = b :=
      point_injOn hUV ⟨u, α⟩ (section_mem hUV hU hu α _) hα
        (section_point hUV hU hu α _)
    exact (congrArg (SubgroupPathCover.mk H) hs).trans hb

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_sections_iff_mod_two_homology_zero.SmallSheets.isEvenlyCovered, obligation o360, Submission/Obl/hs_double_cover_sections_iff_mod_two_homology_zero/SmallSheets.lean:157-176, lib 73afa41051ce.
theorem isEvenlyCovered {u : X} (hu : u ∈ U) :
    IsEvenlyCovered (SubgroupPathCover.point H) u
      (WithDiscreteTopology ((SubgroupPathCover.point H) ⁻¹' {u})) := by
  have hc : Continuous (quotientSheetsMap hUV hU H hu) := by
    apply continuous_prod_of_discrete_right.mpr
    intro a
    exact ((SubgroupPathCover.continuous_mk H).comp (continuous_section hUV hU hu
      (SubgroupPathCover.fiberRepresentative H u a.ofTopology))).subtype_mk _
  have ho : IsOpenMap (quotientSheetsMap hUV hU H hu) := by
    apply isOpenMap_prod_of_discrete_right.mpr
    intro a
    exact ((SubgroupPathCover.isOpenMap_mk H).comp (isOpenMap_section hUV hU hu
      (SubgroupPathCover.fiberRepresentative H u a.ofTopology))).codRestrict _
  let e := (Equiv.ofBijective (quotientSheetsMap hUV hU H hu)
    (quotientSheetsMap_bijective hUV hU H hu)).toHomeomorphOfContinuousOpen hc ho
  refine ⟨inferInstance, U, hu, hU, hU.preimage (SubgroupPathCover.continuous_point H), e.symm, ?_⟩
  intro a
  have he := congrArg (fun b => SubgroupPathCover.point H b.val) (e.apply_symm_apply a)
  change SubgroupPathCover.point H (quotientSheetsMap hUV hU H hu (e.symm a)).val = _ at he
  simpa only [quotientSheetsMap, SubgroupPathCover.point_mk, section_point] using he

end SmallSheets
end CoverCriterion
end

section
namespace CoverCriterion
open Set Topology
open LoopCovers
open SubgroupCovers
open scoped LoopCovers.PathCover
open scoped SubgroupCovers

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_sections_iff_mod_two_homology_zero.subgroupPathCover_isCoveringMap, obligation o360, Submission/Obl/hs_double_cover_sections_iff_mod_two_homology_zero/SmallSheets.lean:180-195, lib 73afa41051ce.
/-- Contractible neighborhoods suffice for the subgroup path-cover construction. -/
theorem subgroupPathCover_isCoveringMap
    {X : Type*} [TopologicalSpace X] [StronglyLocallyContractibleSpace X]
    {x₀ : X} (H : Subgroup (FundamentalGroup X x₀)) :
    IsCoveringMap (SubgroupPathCover.point H) := by
  intro x
  obtain ⟨V, ⟨hV, hVC⟩, _⟩ := (contractible_basis x).mem_iff.mp (Filter.univ_mem : Set.univ ∈ 𝓝 x)
  let := hVC
  let U := pathComponentIn (interior V) x
  have hxV : x ∈ interior V := mem_interior_iff_mem_nhds.mpr hV
  have hU : IsOpen U := isOpen_interior.pathComponentIn x
  have hxU : x ∈ U := mem_pathComponentIn_self hxV
  let : PathConnectedSpace U :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_pathComponentIn hxV)
  have hUV : U ⊆ V := pathComponentIn_subset.trans interior_subset
  exact (SmallSheets.isEvenlyCovered hUV hU H hxU).to_isEvenlyCovered_preimage

end CoverCriterion
end

section
namespace CoverCriterion
open Set Function Topology
open LoopCovers
open SubgroupCovers
open scoped LoopCovers.PathCover
open scoped SubgroupCovers
namespace DoubleCoverCharacter
variable {X : Type*} [TopologicalSpace X] {x₀ : X}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_sections_iff_mod_two_homology_zero.DoubleCoverCharacter.translate_injective, obligation o360, Submission/Obl/hs_double_cover_sections_iff_mod_two_homology_zero/DoubleCoverCharacter.lean:19-26, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o234/x0570, DoubleCoverCharacter.lean.
/-- Freeness of the path-cover action, in the form needed to count sheets. -/
theorem translate_injective (a : PathCover x₀) :
    Injective (fun g : FundamentalGroup X x₀ => pathCoverTranslate g a) := by
  intro g h he
  have he' := congrArg (pathCoverTranslate h⁻¹) he
  rw [← pathCoverTranslate_mul, ← pathCoverTranslate_mul, inv_mul_cancel,
    pathCoverTranslate_one] at he'
  exact (inv_mul_eq_one.mp (pathCoverTranslate_free _ a he')).symm

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_sections_iff_mod_two_homology_zero.DoubleCoverCharacter.kernel_translate_eq_iff, obligation o360, Submission/Obl/hs_double_cover_sections_iff_mod_two_homology_zero/DoubleCoverCharacter.lean:28-44, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o234/x0570, DoubleCoverCharacter.lean.
/-- The quotient by a character kernel identifies exactly equal character values. -/
theorem kernel_translate_eq_iff {K : Type*} [Group K]
    (φ : FundamentalGroup X x₀ →* K) (a : PathCover x₀)
    (g h : FundamentalGroup X x₀) :
    SubgroupPathCover.mk φ.ker (pathCoverTranslate g a) =
      SubgroupPathCover.mk φ.ker (pathCoverTranslate h a) ↔ φ g = φ h := by
  rw [SubgroupPathCover.mk_eq_iff]
  constructor
  · rintro ⟨k, hk⟩
    have he : (k : FundamentalGroup X x₀) * h = g :=
      translate_injective a ((pathCoverTranslate_mul _ _ a).trans hk)
    rw [← he, map_mul, MonoidHom.mem_ker.mp k.property, one_mul]
  · intro he
    refine ⟨⟨g * h⁻¹, ?_⟩, ?_⟩
    · change φ (g * h⁻¹) = 1
      rw [map_mul, map_inv, he, mul_inv_cancel]
    · rw [← pathCoverTranslate_mul, inv_mul_cancel_right]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_sections_iff_mod_two_homology_zero.DoubleCoverCharacter.kernel_cover_card_two, obligation o360, Submission/Obl/hs_double_cover_sections_iff_mod_two_homology_zero/DoubleCoverCharacter.lean:46-81, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o234/x0570, DoubleCoverCharacter.lean.
/-- A nontrivial character into a group of order two gives exactly two sheets
in every fiber of its subgroup path cover. -/
theorem kernel_cover_card_two [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    {K : Type*} [Group K] (hK : Nat.card K = 2)
    (φ : FundamentalGroup X x₀ →* K) (g₀ : FundamentalGroup X x₀) (hg₀ : φ g₀ ≠ 1)
    (x : X) : Nat.card ((SubgroupPathCover.point φ.ker) ⁻¹' {x}) = 2 := by
  obtain ⟨a, ha⟩ := PathCover.point_surjective (x₀ := x₀) x
  let b : (SubgroupPathCover.point φ.ker) ⁻¹' {x} :=
    ⟨SubgroupPathCover.mk φ.ker a, ha⟩
  let c : (SubgroupPathCover.point φ.ker) ⁻¹' {x} :=
    ⟨SubgroupPathCover.mk φ.ker (pathCoverTranslate g₀ a), ha⟩
  have hbc : b ≠ c := by
    intro he
    have hh : φ 1 = φ g₀ := (kernel_translate_eq_iff φ a 1 g₀).mp (by
      simpa only [pathCoverTranslate_one] using congrArg Subtype.val he)
    exact hg₀ (hh.symm.trans (map_one φ))
  obtain ⟨k, hk, huniq⟩ := (Nat.card_eq_two_iff' (1 : K)).mp hK
  have hvalues (g : FundamentalGroup X x₀) : φ g = 1 ∨ φ g = φ g₀ := by
    by_cases hg : φ g = 1
    · exact Or.inl hg
    · exact Or.inr ((huniq _ hg).trans (huniq _ hg₀).symm)
  refine Nat.card_eq_two_iff.mpr ⟨b, c, hbc, Set.eq_univ_of_forall ?_⟩
  intro d
  obtain ⟨α, hα⟩ := SubgroupPathCover.exists_fiber_representative φ.ker x d
  obtain ⟨g, hg⟩ := (pathCover_point_eq_iff_orbit (⟨x, α⟩ : PathCover x₀) a).mp ha.symm
  change pathCoverTranslate g a = ⟨x, α⟩ at hg
  have hd : d.val = SubgroupPathCover.mk φ.ker (pathCoverTranslate g a) := by
    rw [hg, hα]
  rcases hvalues g with h | h
  · have he : d = b := Subtype.ext (hd.trans (by
      simpa only [pathCoverTranslate_one] using
        (kernel_translate_eq_iff φ a g 1).mpr (h.trans (map_one φ).symm)))
    simp [he]
  · have he : d = c := Subtype.ext
      (hd.trans ((kernel_translate_eq_iff φ a g g₀).mpr h))
    simp [he]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_sections_iff_mod_two_homology_zero.DoubleCoverCharacter.character_trivial, obligation o360, Submission/Obl/hs_double_cover_sections_iff_mod_two_homology_zero/DoubleCoverCharacter.lean:83-99, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o234/x0570, DoubleCoverCharacter.lean.
/-- The section hypothesis eliminates every fundamental-group character into
a group of order two. -/
theorem character_trivial
    {X : Type} [TopologicalSpace X] [PathConnectedSpace X] [StronglyLocallyContractibleSpace X]
    (hX : EveryDoubleCoverHasSection X) (x₀ : X)
    {K : Type*} [Group K] (hK : Nat.card K = 2)
    (φ : FundamentalGroup X x₀ →* K) : φ = 1 := by
  by_contra hφ
  have hex : ∃ g, φ g ≠ 1 := by
    by_contra h
    push Not at h
    exact hφ (MonoidHom.ext h)
  obtain ⟨g₀, hg₀⟩ := hex
  let : PathConnectedSpace (SubgroupPathCover φ.ker) :=
    Quotient.mk_surjective.pathConnectedSpace (SubgroupPathCover.continuous_mk φ.ker)
  exact not_preconnected_double_cover hX (subgroupPathCover_isCoveringMap φ.ker)
    (kernel_cover_card_two hK φ g₀ hg₀) x₀ inferInstance

end DoubleCoverCharacter
end CoverCriterion
end

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections.BoundaryHomology
end
