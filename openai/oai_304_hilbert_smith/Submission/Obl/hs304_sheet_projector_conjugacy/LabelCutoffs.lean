import Submission.Obl.hs304_sheet_projector_conjugacy.PhaseCutoffTopology
import Submission.Obl.hs304_compact_source_germ_calculus.GermFinal
import Submission.Lib.HS304CharacterGeometry.Basic
import Submission.Obl.hs304_sheet_projector_conjugacy.BiproductCutoff

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304TestTopology

noncomputable section

local instance labelCutoffDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance labelCutoffT2 (X : TestSpace) : T2Space X.top := testT2 X
local instance labelCutoffTestTriangulated (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance labelCutoffTestIsoClosed (X : TopCat.{0}) :
    (testObjects X).IsClosedUnderIsomorphisms := by
  dsimp [testObjects]
  infer_instance
local instance labelCutoffRestrictionAdditive {X : TopCat.{0}} (O : Opens X) :
    (topologicalRestriction ℝ O).Additive := ⟨by intros; rfl⟩
local instance labelCutoffPreimageRestrictionAdditive {X Y : TopCat.{0}}
    (q : X ⟶ Y) (O : Opens Y) :
    (sourcePreimageRestriction ℝ q O).Additive := ⟨by intros; rfl⟩

open Submission.Obl.hs304_compact_source_germ_calculus in
/-- Invertibility of an actual derived restriction can be checked on an
arbitrary open cover, by the cohomology stalks of its cone. -/
theorem isIso_restrictTo_iSup {X : TopCat.{0}} {A B : Ambient X} (f : A ⟶ B)
    {ι : Type} (V : ι → Opens X)
    (h : ∀ i : ι, IsIso ((restrictTo (V i)).map f)) :
    IsIso ((restrictTo (⨆ i : ι, V i)).map f) := by
  obtain ⟨Cn, g, k, hT⟩ := distinguished_cocone_triangle f
  apply (isIso_derivedRestriction_map_iff _ _ (Triangle.mk f g k) hT).mpr
  intro x r
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp x.2
  exact (isIso_derivedRestriction_map_iff _ _ (Triangle.mk f g k) hT).mp (h i) ⟨x.1, hi⟩ r

namespace LabelCutoff

open Submission.Obl.hs304_compact_source_germ_calculus

variable {X : TestSpace} {ι : Type} (A : Ambient X.top) (hA : HasCutoffs A)
    (U : Opens X.top) (β : LocallyConstant U ι)
    (K : Set X.top) (hK : IsCompact K) (hKU : K ⊆ U)

/-- Use the accepted compact-source cutoff separately on each label fiber. -/
def data (i : ι) : Cutoff A (K ∩ (labelOpen U β i : Set X.top))
    (labelOpen U β i : Set X.top) :=
  Classical.choice (hA _ _ ((isCompact_inter_labelOpen U β hK hKU i).isClosed)
    (labelOpen U β i).isOpen Set.inter_subset_right)

/-- Restrict the cutoff neighborhood to its own disjoint label piece. -/
def localOpen (i : ι) : Opens X.top :=
  (data A hA U β K hK hKU i).nbhd ⊓ labelOpen U β i

/-- A neighborhood of the entire compact fiber on which all label cutoffs
collectively recover the original object. -/
def neighborhood : Opens X.top := ⨆ i : ι, localOpen A hA U β K hK hKU i

theorem subset_neighborhood : K ⊆ neighborhood A hA U β K hK hKU := by
  intro x hx
  let y : U := ⟨x, hKU hx⟩
  have hy : x ∈ labelOpen U β (β y) := (mem_labelOpen U β (β y) y).mpr rfl
  exact Opens.mem_iSup.mpr ⟨β y,
    ⟨(data A hA U β K hK hKU (β y)).subset_nbhd ⟨hx, hy⟩, hy⟩⟩

theorem neighborhood_le : neighborhood A hA U β K hK hKU ≤ U := by
  apply iSup_le
  intro i
  exact le_trans inf_le_right (labelOpen_le U β i)

theorem localOpen_disjoint {i j : ι} (hij : i ≠ j) :
    Disjoint (localOpen A hA U β K hK hKU i) (localOpen A hA U β K hK hKU j) :=
  (labelOpen_disjoint U β hij).mono inf_le_right inf_le_right

theorem map_isIso (i : ι) :
    IsIso ((restrictTo (localOpen A hA U β K hK hKU i)).map
      (data A hA U β K hK hKU i).hom) :=
  isIso_restrictTo_of_le _ inf_le_left (data A hA U β K hK hKU i).isIso_nbhd

/-- Every other cutoff vanishes on a different label neighborhood. -/
theorem other_isZero {i j : ι} (hij : i ≠ j) :
    IsZero ((restrictTo (localOpen A hA U β K hK hKU i)).obj
      (data A hA U β K hK hKU j).obj) := by
  apply (isZero_derivedRestriction_iff _ _ _).mpr
  intro x r
  apply (data A hA U β K hK hKU j).supportedIn x.1
  intro hx
  have hxi : x.1 ∈ labelOpen U β i := x.2.2
  have hxj : x.1 ∈ labelOpen U β j :=
    (data A hA U β K hK hKU j).supp_subset hx
  exact Set.disjoint_left.mp (Opens.coe_disjoint.mpr (labelOpen_disjoint U β hij)) hxi hxj

section Finite

variable [Fintype ι]

/-- The finite sum of the global compact-source cutoff objects. -/
def sumObj : Ambient X.top := ⨁ (fun i : ι => (data A hA U β K hK hKU i).obj)

/-- All cutoff maps together, still defined on the original source. -/
def sumMap : sumObj A hA U β K hK hKU ⟶ A :=
  biproduct.desc (fun i : ι => (data A hA U β K hK hKU i).hom)

theorem sumObj_mem : testObjects X.top (sumObj A hA U β K hK hKU) := by
  let B := fun i : ι => (data A hA U β K hK hKU i).obj
  exact (testObjects X.top).prop_of_iso (biproduct.isoProduct B).symm
    ((testObjects X.top).prop_product (fun i => (data A hA U β K hK hKU i).mem))

theorem sumMap_local_isIso (i : ι) :
    IsIso ((restrictTo (localOpen A hA U β K hK hKU i)).map
      (sumMap A hA U β K hK hKU)) := by
  let F := restrictTo (localOpen A hA U β K hK hKU i)
  letI := map_isIso A hA U β K hK hKU i
  exact map_biproduct_desc_isIso_of_single_survivor F
    (fun j : ι => (data A hA U β K hK hKU j).obj)
    (fun j : ι => (data A hA U β K hK hKU j).hom) i
    (fun j hj => other_isZero A hA U β K hK hKU (Ne.symm hj))

/-- The one global cutoff-sum map is invertible near the entire compact fiber. -/
theorem sumMap_isIso :
    IsIso ((restrictTo (neighborhood A hA U β K hK hKU)).map
      (sumMap A hA U β K hK hKU)) :=
  isIso_restrictTo_iSup (sumMap A hA U β K hK hKU)
    (localOpen A hA U β K hK hKU) (sumMap_local_isIso A hA U β K hK hKU)

/-- Proper/open base change carries the one global finite cutoff sum to an
isomorphism on a target neighborhood of any fiber contained in the cutoff locus. -/
theorem exists_target_sumMap_isIso {Y : TopCat.{0}} (q : X.top ⟶ Y)
    (hq : IsClosedMap q) (y : Y) (hy : q ⁻¹' {y} ⊆ K) :
    ∃ W : Opens Y, y ∈ W ∧
      IsIso ((topologicalRestriction ℝ W).rightDerivedFunctorPlus.map
        ((derivedPush q).map (sumMap A hA U β K hK hKU))) := by
  obtain ⟨W, hyW, hW⟩ := exists_open_target_of_fiber_subset q hq y
    (neighborhood A hA U β K hK hKU)
    (hy.trans (subset_neighborhood A hA U β K hK hKU))
  refine ⟨W, hyW, ?_⟩
  let O := (Opens.map q).obj W
  have hs := isIso_restrictTo_of_le (sumMap A hA U β K hK hKU)
    (show O ≤ neighborhood A hA U β K hK hKU from hW)
    (sumMap_isIso A hA U β K hK hKU)
  letI : IsIso ((sourcePreimageRestriction ℝ q W).rightDerivedFunctorPlus.map
      (sumMap A hA U β K hK hKU)) := hs
  exact Submission.Obl.hs304_compact_source_germ_calculus.Poly.derivedPush_isIso_on_open_of_source
    q W (sumMap A hA U β K hK hKU)

end Finite

end LabelCutoff

end
end Submission.Obl.hs304_sheet_projector_conjugacy
