-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/Dimension/SphereCohomology.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.Hemispheres
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.CompactConvex
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.RelativeConstant
import Submission.Obl.hs304_local_sphere_pairing_symmetry.SphereCharts

/-! Closed-hemisphere Mayer–Vietoris for actual ordinary sphere cohomology. -/

set_option autoImplicit false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SheafCharacters
open scoped Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

noncomputable section

variable {X : TopCat.{0}}

/-- An additive cohomology functor sends a biproduct of acyclic terms to zero. -/
theorem H_biprod_isZero (q : ℤ) (F G : RealSheaf X)
    (hF : IsZero ((H q X).obj F)) (hG : IsZero ((H q X).obj G)) :
    IsZero ((H q X).obj (F ⊞ G)) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  apply _root_.subsingleton_of_forall_eq 0
  intro a
  apply additive_biprod_ext (H q X)
  · exact (ModuleCat.isZero_iff_subsingleton.mp hF).elim _ _
  · exact (ModuleCat.isZero_iff_subsingleton.mp hG).elim _ _

/-- The closed-cover connecting isomorphism, when both pieces are acyclic
in the adjacent degrees. -/
def mvConnectingIso {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (q q' : ℤ) (h : q + 1 = q')
    (hAq : IsZero ((H q X).obj (L A))) (hBq : IsZero ((H q X).obj (L B)))
    (hAq' : IsZero ((H q' X).obj (L A))) (hBq' : IsZero ((H q' X).obj (L B))) :
    (H q X).obj (L (A ∩ B)) ≅ (H q' X).obj (L (A ∪ B)) :=
  (LinearEquiv.ofBijective (Hδ (mv_shortExact hA hB) q q' h).hom
    (Hδ_bijective_of_middle_isZero (mv_shortExact hA hB) q q' h
      (H_biprod_isZero q _ _ hAq hBq) (H_biprod_isZero q' _ _ hAq' hBq'))).toModuleIso

/-- The direct image of the constant sheaf on the empty subspace is zero. -/
theorem L_empty_isZero : IsZero (L (∅ : Set X)) := by
  rw [IsZero.iff_id_eq_zero]
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  apply LocallyConstant.ext
  intro w
  exact w.val.property.elim

abbrev sphereTop (n : ℕ) : TopCat.{0} := TopCat.of (Hemisphere.Sphere n)

local instance sphereCompact (n : ℕ) : CompactSpace (sphereTop n) :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Hemisphere.E (n + 1)) 1)

/-- Cohomology of a hemisphere is ordinary constant cohomology of the
closed Euclidean ball, through the literal projection homeomorphism. -/
def hemisphereCohomologyIso (n : ℕ) (b : Bool) (q : ℤ) :
    (H q (sphereTop n)).obj (L (Hemisphere.cap n b)) ≅
      (H q (TopCat.of (Hemisphere.Ball n))).obj
        (locallyConstantModuleSheaf ℝ (TopCat.of (Hemisphere.Ball n))) :=
  closedSubsetCohomologyIso _ (Hemisphere.cap_isClosed n b) q ≪≫
    locallyConstantCohomologyHomeoIso (X := TopCat.of (Hemisphere.Ball n))
      (Y := TopCat.of (Hemisphere.cap n b)) (Hemisphere.capHomeomorph n b) q

theorem hemisphere_cohomology_isZero (n : ℕ) (b : Bool) (q : ℤ) (hq : 0 < q) :
    IsZero ((H q (sphereTop n)).obj (L (Hemisphere.cap n b))) :=
  (closedBall_cohomology_isZero n 0 1 q hq).of_iso (hemisphereCohomologyIso n b q)

/-- Cohomology of the equator is cohomology of the lower sphere. -/
def equatorCohomologyIso (n : ℕ) (q : ℤ) :
    (H q (sphereTop (n + 1))).obj
      (L (Hemisphere.cap (n + 1) true ∩ Hemisphere.cap (n + 1) false)) ≅
      (H q (sphereTop n)).obj (locallyConstantModuleSheaf ℝ (sphereTop n)) := by
  rw [Hemisphere.cap_inter]
  exact closedSubsetCohomologyIso _ (Hemisphere.equator_isClosed (n + 1)) q ≪≫
    locallyConstantCohomologyHomeoIso (X := sphereTop n)
      (Y := TopCat.of (Hemisphere.equator (n + 1))) (Hemisphere.equatorHomeomorph (n + 1)) q

/-- The union in the closed cover is the actual whole constant sheaf. -/
def sphereUnionCohomologyIso (n : ℕ) (q : ℤ) :
    (H q (sphereTop n)).obj (L (Hemisphere.cap n true ∪ Hemisphere.cap n false)) ≅
      (H q (sphereTop n)).obj (locallyConstantModuleSheaf ℝ (sphereTop n)) := by
  rw [Hemisphere.cap_union]
  exact (H q (sphereTop n)).mapIso (ambientToUnivIso (sphereTop n)).symm

/-- Positive sphere cohomology shifts once under suspension. This is the
actual Mayer–Vietoris connecting map between actual coefficient sheaves. -/
def sphereSuspensionCohomologyIso (n : ℕ) (q : ℤ) (hq : 0 < q) :
    (H q (sphereTop n)).obj (locallyConstantModuleSheaf ℝ (sphereTop n)) ≅
      (H (q + 1) (sphereTop (n + 1))).obj
        (locallyConstantModuleSheaf ℝ (sphereTop (n + 1))) :=
  (equatorCohomologyIso n q).symm ≪≫
    mvConnectingIso (Hemisphere.cap_isClosed (n + 1) true)
      (Hemisphere.cap_isClosed (n + 1) false) q (q + 1) rfl
      (hemisphere_cohomology_isZero _ _ _ hq) (hemisphere_cohomology_isZero _ _ _ hq)
      (hemisphere_cohomology_isZero _ _ _ (by omega))
      (hemisphere_cohomology_isZero _ _ _ (by omega)) ≪≫
    sphereUnionCohomologyIso (n + 1) (q + 1)

/-- The first cohomology group vanishes from the two-sphere onward,
since the equatorial restriction of constants is surjective. -/
theorem sphere_H1_isZero (n : ℕ) :
    IsZero ((H 1 (sphereTop (n + 2))).obj
      (locallyConstantModuleSheaf ℝ (sphereTop (n + 2)))) := by
  have hI : _root_.IsPreconnected
      (Hemisphere.cap (n + 2) true ∩ Hemisphere.cap (n + 2) false) := by
    rw [Hemisphere.cap_inter]
    letI : ConnectedSpace (Hemisphere.Sphere (n + 1)) :=
      Submission.Obl.hs304_local_sphere_pairing_symmetry.sphere_connectedSpace (n + 1) (by omega)
    letI : ConnectedSpace (Hemisphere.equator (n + 2)) :=
      (Hemisphere.equatorHomeomorph (n + 2)).surjective.connectedSpace
        (Hemisphere.equatorHomeomorph (n + 2)).continuous
    exact isPreconnected_iff_preconnectedSpace.mpr inferInstance
  apply (sphereUnionCohomologyIso (n + 2) 1).isZero_iff.mp
  rw [ModuleCat.isZero_iff_subsingleton]
  apply _root_.subsingleton_of_forall_eq 0
  intro v
  apply mv_H1_injective (Hemisphere.cap_isClosed _ true) (Hemisphere.cap_isClosed _ false) hI v
  · exact (ModuleCat.isZero_iff_subsingleton.mp
      (hemisphere_cohomology_isZero (n + 2) true 1 (by norm_num))).elim _ _
  · exact (ModuleCat.isZero_iff_subsingleton.mp
      (hemisphere_cohomology_isZero (n + 2) false 1 (by norm_num))).elim _ _

/-- The equator of the zero-sphere is empty. -/
theorem zeroSphere_cap_inter : Hemisphere.cap 0 true ∩ Hemisphere.cap 0 false = ∅ := by
  rw [Hemisphere.cap_inter]
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro y hy
  have he := Hemisphere.head_sq_add_tail_norm_sq y
  have ht : Hemisphere.tail y = 0 := Subsingleton.elim _ _
  change (y : Hemisphere.E 1) 0 = 0 at hy
  rw [hy, ht, norm_zero] at he
  norm_num at he

/-- The zero-sphere has no positive cohomology, by its disjoint two-cap cover. -/
theorem zeroSphere_positive_cohomology_isZero (q : ℤ) (hq : 0 < q) :
    IsZero ((H q (sphereTop 0)).obj (locallyConstantModuleSheaf ℝ (sphereTop 0))) := by
  have hI : IsZero ((H (q - 1) (sphereTop 0)).obj
      (L (Hemisphere.cap 0 true ∩ Hemisphere.cap 0 false))) := by
    rw [zeroSphere_cap_inter]
    exact (H (q - 1) (sphereTop 0)).map_isZero L_empty_isZero
  apply (sphereUnionCohomologyIso 0 q).isZero_iff.mp
  rw [ModuleCat.isZero_iff_subsingleton]
  apply _root_.subsingleton_of_forall_eq 0
  intro v
  apply mv_H_injective (Hemisphere.cap_isClosed 0 true) (Hemisphere.cap_isClosed 0 false) q hI v
  · exact (ModuleCat.isZero_iff_subsingleton.mp
      (hemisphere_cohomology_isZero 0 true q hq)).elim _ _
  · exact (ModuleCat.isZero_iff_subsingleton.mp
      (hemisphere_cohomology_isZero 0 false q hq)).elim _ _

/-- Positive actual constant-sheaf cohomology of the n-sphere is zero
away from degree n. -/
theorem sphere_positive_cohomology_isZero (n : ℕ) (q : ℤ) (hq : 0 < q) (hqn : q ≠ n) :
    IsZero ((H q (sphereTop n)).obj (locallyConstantModuleSheaf ℝ (sphereTop n))) := by
  induction n generalizing q with
  | zero => exact zeroSphere_positive_cohomology_isZero q hq
  | succ n ih =>
    by_cases hq1 : q = 1
    · subst q
      cases n with
      | zero => exact (hqn (by norm_num)).elim
      | succ m => exact sphere_H1_isZero m
    · have e := sphereSuspensionCohomologyIso n (q - 1) (by omega)
      have hz := ih (q - 1) (by omega) (by push_cast at hqn ⊢; omega)
      simpa only [sub_add_cancel] using e.isZero_iff.mp hz

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension
