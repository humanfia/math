import Submission.Obl.hs304_compact_character_class_covariance.FunctorRoofs
import Submission.Lib.HS304DerivedSheaves.SheafAdjunction

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory Topology
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304DerivedSheaves
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

/-- A continuous map whose range lies in an embedded subspace factors
continuously through that embedding. -/
def continuousLiftOfRangeSubset {X Y Z : TopCat.{0}} (l : X ⟶ Y)
    (hl : IsEmbedding l) (u : Z ⟶ Y) (h : Set.range u ⊆ Set.range l) : Z ⟶ X := by
  let g : Z → X := fun z => Classical.choose (h ⟨z, rfl⟩)
  have hg (z : Z) : l (g z) = u z := Classical.choose_spec (h ⟨z, rfl⟩)
  exact TopCat.ofHom ⟨g, hl.isInducing.continuous_iff.mpr (by
    change Continuous (fun z => l (g z))
    have he : (fun z => l (g z)) = u := funext hg
    rw [he]
    exact u.hom.continuous)⟩

theorem continuousLiftOfRangeSubset_comp {X Y Z : TopCat.{0}} (l : X ⟶ Y)
    (hl : IsEmbedding l) (u : Z ⟶ Y) (h : Set.range u ⊆ Set.range l) :
    continuousLiftOfRangeSubset l hl u h ≫ l = u := by
  ext z
  exact Classical.choose_spec (h ⟨z, rfl⟩)

local instance pullbackFactorChoice (X : TopCat.{0}) :
    HasDerivedCategory.{1} (RealSheaf X) := derivedChoice X

/-- Actual inverse image through a factorization has the expected
comparison, using the accepted specified composition isomorphism. -/
def derivedPullbackFactorIso {X Y Z : TopCat.{0}} (l : X ⟶ Y)
    (u : Z ⟶ Y) (r : Z ⟶ X) (h : r ≫ l = u) :
    derivedPullback (R := ℝ) u ≅
      derivedPullback (R := ℝ) l ⋙ derivedPullback (R := ℝ) r :=
  eqToIso (congrArg (derivedPullback (R := ℝ)) h.symm) ≪≫
    derivedPullbackCompIso ℝ r l

/-- An actual source roof remains a roof on every source map whose
range lies in the neighborhood where that roof was obtained. -/
theorem derivedPullback_roof_of_range_subset {X Y Z : TopCat.{0}}
    (l : X ⟶ Y) (hl : IsEmbedding l) (u : Z ⟶ Y)
    (h : Set.range u ⊆ Set.range l)
    {A B M : Ambient Y} (s : M ⟶ A) (t : M ⟶ B) (a : A ⟶ B)
    (hs : IsIso ((derivedPullback (R := ℝ) l).map s))
    (ht : (derivedPullback (R := ℝ) l).map t =
      (derivedPullback (R := ℝ) l).map s ≫ (derivedPullback (R := ℝ) l).map a) :
    IsIso ((derivedPullback (R := ℝ) u).map s) ∧
      (derivedPullback (R := ℝ) u).map t =
        (derivedPullback (R := ℝ) u).map s ≫ (derivedPullback (R := ℝ) u).map a := by
  let r := continuousLiftOfRangeSubset l hl u h
  let e := derivedPullbackFactorIso l u r (continuousLiftOfRangeSubset_comp l hl u h)
  let F := derivedPullback (R := ℝ) l
  let R := derivedPullback (R := ℝ) r
  letI := hs
  have hi : IsIso ((F ⋙ R).map s) := by
    change IsIso (R.map (F.map s))
    infer_instance
  refine ⟨(NatIso.isIso_map_iff e s).mpr hi, ?_⟩
  have hh : (F ⋙ R).map t = (F ⋙ R).map (s ≫ a) := by
    change R.map (F.map t) = R.map (F.map (s ≫ a))
    rw [F.map_comp, ht]
  have he := (natIso_map_eq_iff e t (s ≫ a)).mpr hh
  simpa only [Functor.map_comp] using he

end
end Submission.Obl.hs304_compact_character_class_covariance
