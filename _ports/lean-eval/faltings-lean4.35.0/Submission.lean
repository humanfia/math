import Mathlib
import Submission.Helpers
import ChallengeDeps
import Submission.Mordell.FunctionField.Adele.Basic
import Submission.Mordell.FunctionField.Adele.Embedding
import Submission.Mordell.FunctionField.Genus
import Submission.Mordell.FunctionField.Place.Basic
import Submission.Mordell.FunctionField.Place.Poles
import Submission.Mordell.MordellConjecture.FunctionField
/-!
# Faltings' theorem (Mordell conjecture)

This file defines basic objects associated to function fields of one variable following
[Stichtenoth] just enough to state Faltings' theorem.

The repository https://github.com/vaca22/riemann-roch-function-fields contains more
advanced development of the theory of function fields.

[Stichtenoth] Henning Stichtenoth, *Algebraic Function Fields and Codes*, Second Edition.
-/

/- The proofs in this file are those of `Mordell/LeanEval/Faltings.lean` of AxiomMath/Mordell
(https://github.com/AxiomMath/Mordell, commit 82a30cb7857f, Apache License 2.0, see
LICENSES/Mordell/LICENSE), which proves this problem verbatim from the Mordell library vendored
under `Submission/Mordell/`. Changed for this Lean-Eval submission: the problem's own definitions
are not repeated (they are the generated `ChallengeDeps.lean` and the generated stub of this file,
with the instance names of lean-eval #721); Mordell's bridge lemmas (`Faltings.LeanEval.*`) are
placed around the stub; `genus_eq` is stated for the stub's `genus`; the module-system markers
(`module`, `public import`, `@[expose] public section`) are dropped, because this file imports
the non-module `ChallengeDeps`; Mordell's library option `maxSynthPendingDepth 3` is set for
Mordell's parts. -/

section MordellPlaces

set_option maxSynthPendingDepth 3

/-! ### Places -/

namespace Faltings.LeanEval

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- The places of `F/K` in the sense of the problem are the places of the library: both are a
`K`-subalgebra of `F` which is a valuation subring and is proper. -/
def placeEquiv : _root_.LeanEval.AlgebraicGeometry.Faltings.Place K F ≃ Faltings.Place K F where
  toFun v := { v.toSubalgebra, v.toValuationSubring with ne_top := v.ne_top }
  invFun w :=
    { toValuationSubalgebra := { w.toSubalgebra, w.toValuationSubring with }
      ne_top := w.ne_top }
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem mem_placeEquiv {v : _root_.LeanEval.AlgebraicGeometry.Faltings.Place K F} {x : F} :
    x ∈ (placeEquiv v).toSubalgebra ↔ x ∈ v :=
  Iff.rfl

end Faltings.LeanEval

end MordellPlaces


namespace Submission

open _root_.LeanEval
open _root_.LeanEval.AlgebraicGeometry
open _root_.LeanEval.AlgebraicGeometry.Faltings
open _root_.LeanEval.AlgebraicGeometry.Faltings.Adele
open _root_.LeanEval.AlgebraicGeometry.Faltings.BundledFunctionField
open _root_.LeanEval.AlgebraicGeometry.Faltings.Place
open _root_.LeanEval.AlgebraicGeometry.Faltings.ValuationSubalgebra
namespace LeanEval.AlgebraicGeometry.Faltings

section ValuationSubalgebra

variable (R F : Type*) [CommSemiring R] [Field F] [Algebra R F]



end ValuationSubalgebra

variable (K F : Type*) [Field K] [Field F] [Algebra K F]











variable (v : Place K F)

instance Place.instHasMemOrInvMem : HasMemOrInvMem v where
  mem_or_inv_mem := v.mem_or_inv_mem'

instance Place.instAlgebra : Algebra v F := inferInstanceAs (Algebra v.toSubalgebra F)

instance Place.instIsFractionRing : IsFractionRing v F := inferInstanceAs (IsFractionRing v.toValuationSubring F)


variable {F}

/-- [Stichtenoth, Corollary 1.3.4] (finitely many poles). -/
theorem finite_setOf_place_notMem [BundledFunctionField K F] (x : F) :
    {v : Place K F | x ∉ v}.Finite :=
  (_root_.Faltings.Place.finite_setOf_notMem x).preimage
    _root_.Faltings.LeanEval.placeEquiv.injective.injOn

variable (F)

open scoped RestrictedProduct





open RestrictedProduct

variable {F}

/-- The principal adele associated to an element in the function field. -/
def Adele.principal [BundledFunctionField K F] : F →+* Adele K F where
  toFun x := ⟨fun _ ↦ x, finite_setOf_place_notMem K x⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

variable (F)

instance Adele.instAlgebraFunctionField [BundledFunctionField K F] : Algebra F (Adele K F) where
  smul x a := ⟨x • a, (Adele.principal K x * a).2⟩
  algebraMap := Adele.principal K
  commutes' _ _ := mul_comm ..
  smul_def' _ _ := rfl

-- TODO: generalize this to RestrictedProduct


instance Adele.instIsScalarTower [BundledFunctionField K F] : IsScalarTower K F (Adele K F) :=
  .of_algebraMap_eq fun _ ↦ rfl



/-- The genus of a function field, [Stichtenoth, Corollary 1.5.5]. -/
noncomputable def genus [BundledFunctionField K F] : ℕ := Module.finrank K
  (Adele K F ⧸ integralAdele K F ⊔ (IsScalarTower.toAlgHom K F _).toLinearMap.range)

end LeanEval.AlgebraicGeometry.Faltings

end Submission

section MordellAdeles

set_option maxSynthPendingDepth 3

/-! ### Residue fields, adeles and the genus -/

namespace Faltings.LeanEval

open _root_.LeanEval.AlgebraicGeometry.Faltings (BundledFunctionField integralAdele)

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- The valuation ring of a place of the problem is the valuation ring of the corresponding
place. -/
def valuationRingEquiv (v : _root_.LeanEval.AlgebraicGeometry.Faltings.Place K F) :
    v ≃+* (placeEquiv v).toValuationSubring where
  toFun x := ⟨x.1, x.2⟩
  invFun y := ⟨y.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Corresponding places have `K`-isomorphic residue fields. -/
noncomputable def residueFieldLinearEquiv
    (v : _root_.LeanEval.AlgebraicGeometry.Faltings.Place K F) :
    IsLocalRing.ResidueField v ≃ₗ[K] (placeEquiv v).ResidueField where
  __ := IsLocalRing.ResidueField.mapEquiv (valuationRingEquiv v)
  map_smul' c a := by
    rw [Algebra.smul_def, Algebra.smul_def]
    exact map_mul (IsLocalRing.ResidueField.mapEquiv (valuationRingEquiv v)) _ _

/-- A place of the problem has residue field of rank one over `K` exactly when the corresponding
place has degree one. -/
theorem rank_residueField_eq_one_iff (v : _root_.LeanEval.AlgebraicGeometry.Faltings.Place K F) :
    Module.rank K (IsLocalRing.ResidueField v) = 1 ↔ (placeEquiv v).IsDegreeOne := by
  rw [Faltings.Place.IsDegreeOne, (residueFieldLinearEquiv v).rank_eq]

variable (K F) in
/-- The adele ring of the problem is `K`-isomorphic to the adele ring of the library, by
reindexing along `placeEquiv`: `(Φ a)_w = a_{placeEquiv⁻¹ w}`. -/
noncomputable def adeleLinearEquiv :
    _root_.LeanEval.AlgebraicGeometry.Faltings.Adele K F ≃ₗ[K] Faltings.Adele K F where
  toFun a := ⟨fun w ↦ a (placeEquiv.symm w),
    placeEquiv.symm.injective.tendsto_cofinite.eventually a.2⟩
  invFun α := ⟨fun v ↦ α (placeEquiv v), placeEquiv.injective.tendsto_cofinite.eventually α.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem adeleLinearEquiv_apply (a : _root_.LeanEval.AlgebraicGeometry.Faltings.Adele K F)
    (w : Faltings.Place K F) : adeleLinearEquiv K F a w = a (placeEquiv.symm w) :=
  rfl

@[simp]
theorem adeleLinearEquiv_symm_apply (α : Faltings.Adele K F)
    (v : _root_.LeanEval.AlgebraicGeometry.Faltings.Place K F) :
    (adeleLinearEquiv K F).symm α v = α (placeEquiv v) :=
  rfl

variable (K F) in
/-- The reindexing carries the integral adeles of the problem onto `Faltings.Adele.integral`. -/
theorem map_integralAdele :
    (integralAdele K F).map (adeleLinearEquiv K F : _ →ₗ[K] Faltings.Adele K F) =
      Faltings.Adele.integral K F := by
  ext α
  refine ⟨?_, fun hα ↦ ⟨(adeleLinearEquiv K F).symm α, fun v ↦ hα (placeEquiv v),
    (adeleLinearEquiv K F).apply_symm_apply α⟩⟩
  rintro ⟨a, ha, rfl⟩ w
  exact ha (placeEquiv.symm w)

variable (K F) in
/-- The reindexing carries the image of the diagonal `F → 𝒜_F` of the problem onto
`Faltings.Adele.principal`. -/
theorem map_range_toAlgHom [BundledFunctionField K F] :
    (LinearMap.range (IsScalarTower.toAlgHom K F
        (_root_.LeanEval.AlgebraicGeometry.Faltings.Adele K F)).toLinearMap).map
      (adeleLinearEquiv K F : _ →ₗ[K] Faltings.Adele K F) = Faltings.Adele.principal K F := by
  obtain ⟨ι, hι, hrange⟩ := Faltings.Adele.exists_algHom_range_eq_principal K F
  have hcomp : (adeleLinearEquiv K F : _ →ₗ[K] Faltings.Adele K F) ∘ₗ
      (IsScalarTower.toAlgHom K F
        (_root_.LeanEval.AlgebraicGeometry.Faltings.Adele K F)).toLinearMap =
      ι.toLinearMap :=
    LinearMap.ext fun x ↦ RestrictedProduct.ext _ _ fun w ↦ (hι x w).symm
  rw [← LinearMap.range_comp, hcomp, ← hrange]
  ext α
  simp

variable (K F) in
/-- The genus of the problem is the genus of the library. -/
theorem genus_eq [BundledFunctionField K F] :
    Submission.LeanEval.AlgebraicGeometry.Faltings.genus K F = Faltings.genus K F :=
  (Submodule.Quotient.equiv _ _ (adeleLinearEquiv K F) (by
    rw [Submodule.map_sup, map_integralAdele, map_range_toAlgHom])).finrank_eq

/-- If the places of degree one of `F/K` are finitely many, so are the places of the problem with
residue field of rank one over `K`. -/
theorem finite_setOf_rank_residueField_eq_one
    (h : {w : Faltings.Place K F | w.IsDegreeOne}.Finite) :
    {v : _root_.LeanEval.AlgebraicGeometry.Faltings.Place K F |
      Module.rank K (IsLocalRing.ResidueField v) = 1}.Finite := by
  refine (h.preimage placeEquiv.injective.injOn).subset fun v hv ↦ ?_
  exact (rank_residueField_eq_one_iff v).mp hv

end Faltings.LeanEval

end MordellAdeles

namespace Submission

open _root_.LeanEval
open _root_.LeanEval.AlgebraicGeometry
open _root_.LeanEval.AlgebraicGeometry.Faltings
open _root_.LeanEval.AlgebraicGeometry.Faltings.Adele
open _root_.LeanEval.AlgebraicGeometry.Faltings.BundledFunctionField
open _root_.LeanEval.AlgebraicGeometry.Faltings.Place
open _root_.LeanEval.AlgebraicGeometry.Faltings.ValuationSubalgebra
namespace LeanEval.AlgebraicGeometry.Faltings

variable (K F : Type*) [Field K] [Field F] [Algebra K F]

/-- Every function field of genus at least 2 (equivalently, every curve of geometric genus
at least 2) over a number field has only finitely many rational points.
Note: if K is not the full constant field of F/K then there are no rational points, because
every place contains the full constant field. -/
theorem faltings [NumberField K] [BundledFunctionField K F] (h : 2 ≤ genus K F) :
    {v : Place K F | Module.rank K (IsLocalRing.ResidueField v) = 1}.Finite :=
  _root_.Faltings.LeanEval.finite_setOf_rank_residueField_eq_one
    (_root_.Faltings.finite_setOf_place_isDegreeOne
      (_root_.Faltings.LeanEval.genus_eq K F ▸ h))

end LeanEval.AlgebraicGeometry.Faltings

end Submission
