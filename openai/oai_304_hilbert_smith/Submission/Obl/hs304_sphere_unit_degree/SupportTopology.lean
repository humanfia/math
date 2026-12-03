import Submission.Obl.hs304_sphere_unit_degree.Homotopy
import Submission.Lib.HS304CharacterGeometry.Basic
import Submission.Obl.hs304_test_map_compactifications.Pullback

set_option autoImplicit false

namespace Submission.Obl.hs304_sphere_unit_degree

open CategoryTheory TopologicalSpace
open Submission.Lib.HS304LocalInterfaces
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_odd_sphere_telescope_groups
open Submission.Seed.HSPort.hs_newman

noncomputable section

/-- The complement of any specified sphere point has its actual Euclidean
homeomorphism, using the accepted based one-point compactification model. -/
def puncturedSphereHomeomorph (l : ℕ) (p : Sphere (l + 2)) :
    ({p}ᶜ : Set (Sphere (l + 2))) ≃ₜ EuclideanSpace ℝ (Fin (l + 2)) := by
  let e := sphereAtInfinity (l := l) p
  have he : ∀ x : Sphere (l + 2), x ∈ ({p}ᶜ : Set (Sphere (l + 2))) ↔
      e x ∈ ({OnePoint.infty}ᶜ : Set (OnePoint (EuclideanSpace ℝ (Fin (l + 2))))) := by
    intro x
    change x ≠ p ↔ e x ≠ OnePoint.infty
    rw [← sphereAtInfinity_apply_self p]
    exact e.injective.ne_iff.symm
  exact (e.subtype he).trans (finitePointHomeomorph _).symm

theorem puncturedSphere_contractible (l : ℕ) (p : Sphere (l + 2)) :
    ContractibleSpace ({p}ᶜ : Set (Sphere (l + 2))) :=
  (puncturedSphereHomeomorph l p).contractibleSpace

theorem puncturedSphere_nonempty (l : ℕ) (p : Sphere (l + 2)) :
    ({p}ᶜ : Set (Sphere (l + 2))).Nonempty := by
  exact ⟨((puncturedSphereHomeomorph l p).symm 0).val,
    ((puncturedSphereHomeomorph l p).symm 0).property⟩

/-- The literal preimage open, used for all proper/open pullback squares. -/
def mapPreimageOpen (X Y : TestSpace) (f : C(X.top, Y.top)) (N : Opens Y.top) : Opens X.top :=
  ⟨f ⁻¹' (N : Set Y.top), N.isOpen.preimage f.continuous⟩

def openSpaceInclusion (X : TestSpace) (N : Opens X.top) :
    C((Submission.Lib.HS304CharacterGeometry.openSpace X N).top, X.top) :=
  ⟨Subtype.val, continuous_subtype_val⟩

theorem openSpaceInclusion_open (X : TestSpace) (N : Opens X.top) :
    Topology.IsOpenEmbedding (openSpaceInclusion X N) :=
  N.isOpen.isOpenEmbedding_subtypeVal

def mapOverOpen (X Y : TestSpace) (f : C(X.top, Y.top)) (N : Opens Y.top) :
    C((Submission.Lib.HS304CharacterGeometry.openSpace X (mapPreimageOpen X Y f N)).top,
      (Submission.Lib.HS304CharacterGeometry.openSpace Y N).top) :=
  ⟨fun x => ⟨f x.val, x.property⟩, by fun_prop⟩

theorem mapOverOpen_pullback (X Y : TestSpace) (f : C(X.top, Y.top)) (N : Opens Y.top) :
    IsPullback
      (TopCat.ofHom (openSpaceInclusion X (mapPreimageOpen X Y f N)))
      (TopCat.ofHom (mapOverOpen X Y f N))
      (TopCat.ofHom f) (TopCat.ofHom (openSpaceInclusion Y N)) := by
  apply Submission.Obl.hs304_test_map_compactifications.isPullback_of_isEmbedding
  · rfl
  · exact Topology.IsEmbedding.subtypeVal
  · exact Subtype.val_injective
  · intro x hx
    obtain ⟨y, hy⟩ := hx
    exact ⟨⟨x, by change f x ∈ N; rw [← hy]; exact y.property⟩, rfl⟩

theorem mapOverOpen_proper (X Y : TestSpace) (f : C(X.top, Y.top))
    (hf : IsProperMap f) (N : Opens Y.top) : IsProperMap (mapOverOpen X Y f N) := by
  exact hf.restrictPreimage (N : Set Y.top)

end

end Submission.Obl.hs304_sphere_unit_degree
