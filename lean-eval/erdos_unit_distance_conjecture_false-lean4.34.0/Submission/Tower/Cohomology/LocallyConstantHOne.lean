import Submission.Tower.Cohomology.LocallyConstantCochains
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Degree-one locally constant cohomology

For trivial discrete coefficients there are no nonzero degree-one
coboundaries, and the one-cocycle equation is exactly the homomorphism law.
This file identifies the categorical first cohomology object with the module
of locally constant additive characters.
-/

set_option linter.unusedSectionVars false

namespace Submission.Tower.LocallyConstantHOne

open CategoryTheory
open CategoryTheory.Limits
open LocallyConstantCochains

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (A : Type) [AddCommGroup A]

/-- For trivial coefficients the differential out of degree zero vanishes. -/
theorem d_zero_eq_zero : d G A 0 = 0 := by
  apply LinearMap.ext
  intro f
  apply Cochain.ext G A
  intro g
  change
    f (fun i => g i.succ) +
      (Finset.univ : Finset (Fin 1)).sum
        (fun j => (-1 : ℤ) ^ ((j : ℕ) + 1) •
          f (Fin.contractNth j (· * ·) g)) = 0
  rw [Fin.sum_univ_one]
  have hargs : (fun i => g i.succ) =
      Fin.contractNth 0 (· * ·) g := Subsingleton.elim _ _
  rw [hargs]
  simp

/-- Locally constant additive characters, represented intrinsically as the
kernel of the degree-one differential. -/
noncomputable abbrev Character : Type :=
  LinearMap.ker ((complex G A).d 1 2).hom

namespace Character

variable {G A}

/-- The locally constant one-cochain underlying a character. -/
def cochain (χ : Character G A) : Cochain G A 1 := by
  exact χ.1

/-- The underlying cochain lies in the kernel of the literal differential
`d : C¹ -> C²`. -/
theorem cocycle (χ : Character G A) : d G A 1 χ.cochain = 0 := by
  exact χ.property

/-- The cocycle equation is the character law. -/
theorem map_mul (χ : Character G A) (g h : G) :
    χ.cochain ![g * h] = χ.cochain ![g] + χ.cochain ![h] := by
  have hz0 := DFunLike.congr_fun χ.cocycle ![g, h]
  have hz : χ.cochain ![h] - χ.cochain ![g * h] +
      χ.cochain ![g] = 0 := by
    rw [d_one_apply] at hz0
    simpa using hz0
  calc
    χ.cochain ![g * h] = χ.cochain ![h] + χ.cochain ![g] := by
      rw [← sub_eq_zero]
      calc
        χ.cochain ![g * h] - (χ.cochain ![h] + χ.cochain ![g]) =
            -(χ.cochain ![h] - χ.cochain ![g * h] +
              χ.cochain ![g]) := by abel
        _ = 0 := by rw [hz, neg_zero]
    _ = χ.cochain ![g] + χ.cochain ![h] := add_comm _ _

/-- A locally constant character vanishes at the identity. -/
theorem map_one (χ : Character G A) : χ.cochain ![(1 : G)] = 0 := by
  have h := χ.map_mul (1 : G) 1
  simp only [one_mul] at h
  have h' := congrArg (fun z : A => z - χ.cochain ![(1 : G)]) h
  have hz : (0 : A) = χ.cochain ![(1 : G)] := by
    simpa only [sub_self, add_sub_cancel_right] using h'
  exact hz.symm

/-- The ordinary additive homomorphism underlying a locally constant
character.  The additive group `Additive G` has addition given by
multiplication in `G`. -/
def toAddMonoidHom (χ : Character G A) : Additive G →+ A where
  toFun g := χ.cochain ![g.toMul]
  map_zero' := χ.map_one
  map_add' g h := χ.map_mul g.toMul h.toMul

@[simp]
theorem toAddMonoidHom_apply (χ : Character G A) (g : G) :
    χ.toAddMonoidHom (.ofMul g) = χ.cochain ![g] := rfl

/-- The underlying character is locally constant on the profinite group. -/
theorem isLocallyConstant_toFun (χ : Character G A) :
    IsLocallyConstant (fun g : G => χ.toAddMonoidHom (.ofMul g)) := by
  change IsLocallyConstant (fun g : G => χ.cochain ![g])
  exact χ.cochain.isLocallyConstant.comp_continuous
    (by fun_prop)

end Character

/-- The abstract categorical cycles object is the concrete kernel defining
`Character`. -/
noncomputable def cyclesIsoCharacter :
    (complex G A).cycles 1 ≅ ModuleCat.of ℤ (Character G A) :=
  IsLimit.conePointUniqueUpToIso
    ((complex G A).cyclesIsKernel 1 2 (by simp))
    (ModuleCat.kernelIsLimit ((complex G A).d 1 2))

/-- The categorical first cohomology object is exactly the module of locally
constant characters. -/
noncomputable def hOneIsoCharacter :
    (complex G A).homology 1 ≅ ModuleCat.of ℤ (Character G A) :=
  (HomologicalComplex.isoHomologyπ (complex G A) 0 1
      (CochainComplex.prev_nat_succ 0) (by
        apply ModuleCat.hom_ext
        exact d_zero_eq_zero G A)).symm ≪≫
    cyclesIsoCharacter G A

/-- Linear-equivalence form of `hOneIsoCharacter`. -/
noncomputable def hOneLinearEquivCharacter :
    ((complex G A).homology 1 : Type) ≃ₗ[ℤ] Character G A :=
  (hOneIsoCharacter G A).toLinearEquiv

end Submission.Tower.LocallyConstantHOne
