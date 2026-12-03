import Submission.Obl.hs304_fg_abelian_group_homology_finite_coefficients.Resolution
import Submission.Lib.HS304SpectralFinite
import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic
import Mathlib.RingTheory.FiniteType

/-!
# Finite generation of algebraic homology of finitely generated abelian groups

Adapted from the unaccepted source in this LOT tree, obligation o061,
session x0210, commit 1fc1fd7d78b5a2d0cb84deae785b5884e297956d,
file `Submission/Lib/HS304GroupHomologyFinite.lean`. The prepared library was not yet admitted when adapted.

Construct a finite free projective resolution over the Noetherian group
algebra, transfer it to representations, and compute the tensor
coinvariants of its finite free terms. This concerns algebraic group
homology; it asserts no comparison with singular homology.
-/

namespace Submission.Obl.hs304_fg_abelian_group_homology_finite_coefficients

open CategoryTheory
open scoped MonoidAlgebra

universe u

variable (R G : Type u) [CommRing R] [IsNoetherianRing R]
  [CommGroup G] [Group.FG G]

local instance noetherianGroupAlgebra : IsNoetherianRing R[G] := by
  have : Monoid.FG G := Group.fg_iff_monoid_fg.mp inferInstance
  exact Algebra.FiniteType.isNoetherianRing R R[G]

local instance finiteModuleFinite (M : FiniteResolution.FiniteModule R[G]) :
    Module.Finite R[G] M.obj := M.finite

local instance inverseAdditive :
    (Rep.ofModuleMonoidAlgebra (k := R) (G := G)).Additive :=
  { map_add := by
      intro X Y f g
      rfl }

noncomputable def trivialGroupModule : FiniteResolution.FiniteModule R[G] where
  obj := Rep.toModuleMonoidAlgebra.obj (Rep.trivial R G R)
  finite := by
    have : Module.Finite R (Rep.trivial R G R).ρ.asModule :=
      Module.Finite.equiv (Rep.trivial R G R).ρ.asModuleEquiv.symm
    change Module.Finite R[G] (Rep.trivial R G R).ρ.asModule
    exact Module.Finite.of_restrictScalars_finite R R[G] _

noncomputable def algebraResolution :=
  FiniteResolution.resolution R[G] (trivialGroupModule R G)

noncomputable def mappedResolution :=
  Functor.mapProjectiveResolution (Rep.ofModuleMonoidAlgebra (k := R) (G := G))
    (algebraResolution R G)

noncomputable def finiteRepResolution : ProjectiveResolution (Rep.trivial R G R) where
  complex := (mappedResolution R G).complex
  projective := (mappedResolution R G).projective
  π := (mappedResolution R G).π ≫
    (ChainComplex.single₀ (Rep R G)).map (Rep.unitIso (Rep.trivial R G R)).inv
  quasiIso := by
    have hsingle : QuasiIso ((ChainComplex.single₀ (Rep R G)).map
        (Rep.unitIso (Rep.trivial R G R)).inv) := quasiIso_of_isIso _
    exact quasiIso_comp (mappedResolution R G).π
      ((ChainComplex.single₀ (Rep R G)).map (Rep.unitIso (Rep.trivial R G R)).inv)
      (hφ := (mappedResolution R G).quasiIso) (hφ' := hsingle)

noncomputable abbrev resolutionRank (n : ℕ) :=
  (FiniteResolution.freeCover R[G]
    (FiniteResolution.stage R[G] (trivialGroupModule R G) n).obj).rank

noncomputable def finiteRepResolutionTermIso (n : ℕ) :
    (finiteRepResolution R G).complex.X n ≅ Rep.free R G (ULift.{u} (Fin (resolutionRank R G n))) := by
  let e : Rep.toModuleMonoidAlgebra.obj (Rep.free R G (ULift.{u} (Fin (resolutionRank R G n)))) ≅
      ModuleCat.of R[G] (Fin (resolutionRank R G n) → R[G]) :=
    ((Representation.finsuppLEquivFreeAsModule R G _).symm.trans
      (Finsupp.linearEquivFunOnFinite R[G] R[G] _ |>.trans
        (LinearEquiv.funCongrLeft R[G] R[G] Equiv.ulift.symm))).toModuleIso
  exact (Rep.ofModuleMonoidAlgebra (k := R) (G := G)).mapIso e.symm ≪≫
    (Rep.unitIso (Rep.free R G (ULift.{u} (Fin (resolutionRank R G n))))).symm

/-- Algebraic group homology of a finitely generated abelian group is finite
over a Noetherian coefficient ring when the coefficient module is finite. -/
theorem group_homology_finite_of_fg_abelian (A : Rep R G) [Module.Finite R A] (n : ℕ) :
    Module.Finite R (groupHomology A n) := by
  classical
  let P := finiteRepResolution R G
  have hterm (i : ℕ) : Module.Finite R ((P.complex.coinvariantsTensorObj A).X i) := by
    let e := ((Rep.coinvariantsTensor R G).obj A).mapIso (finiteRepResolutionTermIso R G i)
    have : Module.Finite R
        (((Rep.coinvariantsTensor R G).obj A).obj (Rep.free R G (ULift.{u} (Fin (resolutionRank R G i))))) :=
      Module.Finite.equiv (Rep.coinvariantsTensorFreeLEquiv A (ULift.{u} (Fin (resolutionRank R G i)))).symm
    exact Module.Finite.equiv e.toLinearEquiv.symm
  have : Module.Finite R ((P.complex.coinvariantsTensorObj A).sc n).X₂ := hterm n
  have : Module.Finite R ((P.complex.coinvariantsTensorObj A).homology n) :=
    Submission.Lib.HS304SpectralFinite.short_homology_finite
      ((P.complex.coinvariantsTensorObj A).sc n)
  exact Module.Finite.equiv (groupHomologyIso A n P).toLinearEquiv.symm

end Submission.Obl.hs304_fg_abelian_group_homology_finite_coefficients
