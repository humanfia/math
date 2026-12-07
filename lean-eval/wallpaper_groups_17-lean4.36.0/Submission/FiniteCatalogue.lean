import Submission.ResidueOrbit

namespace Submission.Catalogue

/-- The ten planar point-group types allowed by crystallographic restriction. -/
inductive PlanarPointGroupKind
  | cyclicOne
  | cyclicTwo
  | cyclicThree
  | cyclicFour
  | cyclicSix
  | dihedralOne
  | dihedralTwo
  | dihedralThree
  | dihedralFour
  | dihedralSix
  deriving DecidableEq

instance : Fintype PlanarPointGroupKind where
  elems := ⟨↑([.cyclicOne, .cyclicTwo, .cyclicThree, .cyclicFour, .cyclicSix,
      .dihedralOne, .dihedralTwo, .dihedralThree, .dihedralFour, .dihedralSix] : List PlanarPointGroupKind), by decide⟩
  complete x := by cases x <;> decide

/-- The conventional seventeen wallpaper-group labels. -/
inductive WallpaperCode
  | p1
  | p2
  | p3
  | p4
  | p6
  | pm
  | pg
  | cm
  | pmm
  | pmg
  | pgg
  | cmm
  | p3m1
  | p31m
  | p4m
  | p4g
  | p6m
  deriving DecidableEq

instance : Fintype WallpaperCode where
  elems := ⟨↑([.p1, .p2, .p3, .p4, .p6, .pm, .pg, .cm, .pmm,
      .pmg, .pgg, .cmm, .p3m1, .p31m, .p4m, .p4g, .p6m] : List WallpaperCode), by decide⟩
  complete x := by cases x <;> decide

/-- The point-group branch underlying a wallpaper-group label. -/
def WallpaperCode.pointGroupKind : WallpaperCode → PlanarPointGroupKind
  | .p1 => .cyclicOne
  | .p2 => .cyclicTwo
  | .p3 => .cyclicThree
  | .p4 => .cyclicFour
  | .p6 => .cyclicSix
  | .pm | .pg | .cm => .dihedralOne
  | .pmm | .pmg | .pgg | .cmm => .dihedralTwo
  | .p3m1 | .p31m => .dihedralThree
  | .p4m | .p4g => .dihedralFour
  | .p6m => .dihedralSix

/-- Order of the orientation-preserving cyclic subgroup for each branch. -/
def PlanarPointGroupKind.rotationOrder : PlanarPointGroupKind → ℕ
  | .cyclicOne | .dihedralOne => 1
  | .cyclicTwo | .dihedralTwo => 2
  | .cyclicThree | .dihedralThree => 3
  | .cyclicFour | .dihedralFour => 4
  | .cyclicSix | .dihedralSix => 6

/-- Whether the point group contains orientation-reversing elements. -/
def PlanarPointGroupKind.hasReflection : PlanarPointGroupKind → Bool
  | .cyclicOne | .cyclicTwo | .cyclicThree | .cyclicFour | .cyclicSix =>
      false
  | .dihedralOne | .dihedralTwo | .dihedralThree | .dihedralFour |
      .dihedralSix =>
      true

/-- Number of affine extension classes over each planar point group. -/
def PlanarPointGroupKind.extensionMultiplicity :
    PlanarPointGroupKind → ℕ
  | .cyclicOne | .cyclicTwo | .cyclicThree | .cyclicFour | .cyclicSix => 1
  | .dihedralOne => 3
  | .dihedralTwo => 4
  | .dihedralThree => 2
  | .dihedralFour => 2
  | .dihedralSix => 1

/-- The catalogue contains exactly seventeen labels. -/
theorem wallpaperCode_card : Fintype.card WallpaperCode = 17 := by
  decide

/-- A fixed finite indexing of the conventional wallpaper catalogue. -/
noncomputable def wallpaperCodeEquivFin : WallpaperCode ≃ Fin 17 :=
  Fintype.equivFinOfCardEq wallpaperCode_card

/-- Each point-group fiber has the expected extension multiplicity. -/
theorem wallpaperCode_pointGroupKind_fiber_card
    (k : PlanarPointGroupKind) :
    Fintype.card {c : WallpaperCode // c.pointGroupKind = k} =
      k.extensionMultiplicity := by
  cases k <;> decide

/-- Summing the ten extension multiplicities gives seventeen. -/
theorem planarPointGroup_extensionMultiplicity_sum :
    ∑ k : PlanarPointGroupKind, k.extensionMultiplicity = 17 := by
  decide

end Submission.Catalogue
