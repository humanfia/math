import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_homotopy_fiber_finite_type.Coefficients
import Submission.Obl.hs304_homotopy_fiber_finite_type.FiltrationAssembly
import Submission.Obl.hs304_homotopy_fiber_finite_type.MappingPathLifting
import Submission.Obl.hs304_homotopy_fiber_finite_type.TotalSymmetry
import Submission.Obl.hs304_bicomplex_total_finite_of_e2
import Submission.Obl.hs304_bicomplex_zero_column_collapse
import Submission.Obl.hs304_mapping_path_dress_bicomplex

/-!
Finite-type integral homology of the concrete mapping-path homotopy fiber.
The Dress double complex supplies both iterated-homology descriptions;
first-quadrant algebra supplies finite total homology and a collapse comparison.
Finite coefficient homology and path-space geometry are proved helpers.
-/

namespace Submission

open CategoryTheory
open Obl.hs304_homotopy_fiber_finite_type
open scoped Submission.Obl.hs304_homotopy_fiber_finite_type

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem hs304_homotopy_fiber_finite_type :
    ∀ (X B : TopCat.{0}) (x : X) (b : B) (f : C(X, B)), f x = b →
    SimplyConnectedSpace X →
    (∀ q : ℕ, Module.Finite ℤ
      (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℤ) q).obj
        (ModuleCat.of ℤ ℤ)).obj X)) →
    (∀ q : ℕ, Module.Finite ℤ
      (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℤ) q).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of (Path b b)))) →
    ∀ q : ℕ, Module.Finite ℤ
      (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℤ) q).obj
        (ModuleCat.of ℤ ℤ)).obj
          (TopCat.of {z : X × C(↥unitInterval, B) // z.2 0 = f z.1 ∧ z.2 1 = b})) := by
  intro X B x b f hfx hX hbase hloop
  obtain ⟨D, hcolumn, hrow, hedge⟩ :=
    hs304_mapping_path_dress_bicomplex X B x b f hfx hX
  have hE₂ (p q : ℕ) : Module.Finite ℤ
      ((((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ)
        (ComplexShape.down ℕ) q).mapHomologicalComplex (ComplexShape.down ℕ)).obj D).homology p) := by
    obtain ⟨e⟩ := hcolumn p q
    have : Module.Finite ℤ
        (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℤ) q).obj
          (ModuleCat.of ℤ ℤ)).obj (TopCat.of (Path b b))) := hloop q
    have : Module.Finite ℤ
        (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℤ) p).obj
          (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℤ) q).obj
            (ModuleCat.of ℤ ℤ)).obj (TopCat.of (Path b b)))).obj X) :=
      singularHomology_finite_coefficients X hbase _ p
    exact Module.Finite.of_surjective e.inv.hom
      ((ModuleCat.epi_iff_surjective e.inv).mp inferInstance)
  intro n
  have : Module.Finite ℤ ((D.total (ComplexShape.down ℕ)).homology n) :=
    hs304_bicomplex_total_finite_of_e2 D hE₂ n
  let eflip : (D.flip.total (ComplexShape.down ℕ)).homology n ≅
      (D.total (ComplexShape.down ℕ)).homology n :=
    (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ)
      (ComplexShape.down ℕ) n).mapIso (D.totalFlipIso (ComplexShape.down ℕ))
  have : Module.Finite ℤ ((D.flip.total (ComplexShape.down ℕ)).homology n) :=
    Module.Finite.of_surjective eflip.inv.hom
      ((ModuleCat.epi_iff_surjective eflip.inv).mp inferInstance)
  obtain ⟨ecollapse⟩ := hs304_bicomplex_zero_column_collapse D.flip hrow n
  obtain ⟨eedge⟩ := hedge n
  let e := ecollapse ≪≫ eedge
  exact Module.Finite.of_surjective e.hom.hom
    ((ModuleCat.epi_iff_surjective e.hom).mp inferInstance)

end Submission
