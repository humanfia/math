import Submission.Obl.hs304_sphere_unit_degree.SupportAssembly
import Submission.Obl.hs304_sphere_unit_degree.GermDetection
import Submission.Obl.hs304_compact_source_germ_calculus

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_sphere_unit_degree

open CategoryTheory TopologicalSpace
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304LocalInterfaces

noncomputable section

local instance punctureDetectionDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance punctureDetectionTestTriangulated (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance punctureDetectionLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- On the sphere, any deleted point leaves a neighborhood of the complement
of a nonempty contractible open. Thus the general germ detector applies to
the literal punctured target used in the support assembly. -/
theorem punctureFormDetection_of_contractible_germ_detection {j : ℕ} (T : Geometry j)
    (hdet : ∀ (X : TestSpace) [CompactSpace X.top] (U : Opens X.top),
      (U : Set X.top).Nonempty → ContractibleSpace U →
      ∀ (N : TestSpace) (k : C(N.top, X.top)) (hk : Topology.IsOpenEmbedding k),
        (U : Set X.top)ᶜ ⊆ Set.range k →
      ∀ (A B : (T.duality X).Form),
      (((T.localTheory.restrict X N k hk).toDualityFunctor.mapForm
        ((T.inclusionDuality X).toDualityFunctor.mapForm A)).Isometry
        ((T.localTheory.restrict X N k hk).toDualityFunctor.mapForm
          ((T.inclusionDuality X).toDualityFunctor.mapForm B))) →
      wittClass (T.duality X) A = wittClass (T.duality X) B) :
    PunctureFormDetection T (TestSpace.sphere (2 * j + 3)) := by
  intro b A B hAB
  obtain ⟨p, hp⟩ := puncturedSphere_nonempty (2 * j + 1) b
  let X := TestSpace.sphere (2 * j + 3)
  let U := puncturedOpen X p
  let N := openSpace X (puncturedOpen X b)
  let k := openSpaceInclusion X (puncturedOpen X b)
  let hk := openSpaceInclusion_open X (puncturedOpen X b)
  letI : CompactSpace X.top := (sphereTest (2 * j + 3)).compact
  have hne : (U : Set X.top).Nonempty := puncturedSphere_nonempty (2 * j + 1) p
  have hc : ContractibleSpace U := puncturedSphere_contractible (2 * j + 1) p
  have hcov : (U : Set X.top)ᶜ ⊆ Set.range k := by
    intro x hx
    have he : x = p := by
      change ¬ x ≠ p at hx
      exact Classical.not_not.mp hx
    subst x
    exact ⟨⟨p, hp⟩, rfl⟩
  exact hdet X U hne hc N k hk hcov A B hAB.some

/-- The accepted germ calculus discharges that half of detection; only the
fixed integral Witt localization predicate remains as an explicit input. -/
theorem sphere_punctureFormDetection_of_openWittLocalization {j : ℕ} (T : Geometry j)
    (hW : Submission.Lib.HS304SphereWittInputs.OpenWittLocalization T) :
    PunctureFormDetection T (TestSpace.sphere (2 * j + 3)) :=
  punctureFormDetection_of_contractible_germ_detection T
    (wittClass_eq_of_germ_isometry T (Submission.hs304_compact_source_germ_calculus j T) hW)

/-- On the standard sphere, injectivity of the actual native quotient maps
at punctured opens is enough for detection. No localization surjectivity is
used. The accepted compact-source germ calculus supplies the roofs. -/
theorem sphere_punctureFormDetection_of_nativeWittMap_injective {j : ℕ} (T : Geometry j)
    (hinj : ∀ p : (TestSpace.sphere (2 * j + 3)).top,
      Function.Injective (nativeWittMap T (TestSpace.sphere (2 * j + 3))
        (puncturedOpen (TestSpace.sphere (2 * j + 3)) p))) :
    PunctureFormDetection T (TestSpace.sphere (2 * j + 3)) := by
  intro b A B hAB
  obtain ⟨p, hp⟩ := puncturedSphere_nonempty (2 * j + 1) b
  let X := TestSpace.sphere (2 * j + 3)
  let U := puncturedOpen X p
  let N := openSpace X (puncturedOpen X b)
  let k := openSpaceInclusion X (puncturedOpen X b)
  let hk := openSpaceInclusion_open X (puncturedOpen X b)
  letI : CompactSpace X.top := (sphereTest (2 * j + 3)).compact
  have hcov : (U : Set X.top)ᶜ ⊆ Set.range k := by
    intro x hx
    have he : x = p := by
      change ¬ x ≠ p at hx
      exact Classical.not_not.mp hx
    subst x
    exact ⟨⟨p, hp⟩, rfl⟩
  exact wittClass_eq_of_germ_isometry_of_injective T
    (Submission.hs304_compact_source_germ_calculus j T) X U (hinj p)
    N k hk hcov A B hAB.some

end

end Submission.Obl.hs304_sphere_unit_degree
