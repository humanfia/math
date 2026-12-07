-- Adapted from: here:o040
import Submission.Lib.HS304Transgression.CupCochains

/-!
# Simplicial cochains are the full duals of simplicial chains

Evaluation on the canonical coproduct summands identifies all functions on
simplices with linear functionals on Mathlib's actual simplicial chains.
-/

namespace Submission.Lib.HS304Transgression.CupProduct

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false

variable (R : Type) [CommRing R] (X : SSet.{0})

noncomputable abbrev Chains (n : ℕ) := (X.chainComplex (ModuleCat.of R R)).X n

/-- The basis chain carried by a simplex. -/
noncomputable def basisChain {n : ℕ} (σ : X.obj (op ⦋n⦌)) : Chains R X n :=
  (X.ιChainComplex (R := ModuleCat.of R R) σ) 1

/-- Evaluation on basis chains. -/
noncomputable def evaluateCochain (n : ℕ) :
    Module.Dual R (Chains R X n) →ₗ[R] Cochain R X n where
  toFun φ σ := φ (basisChain R X σ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Extend a cochain linearly using the coproduct defining simplicial chains. -/
noncomputable def extendCochain (n : ℕ) (c : Cochain R X n) :
    Module.Dual R (Chains R X n) :=
  (Sigma.desc (fun σ : X.obj (op ⦋n⦌) =>
    ModuleCat.ofHom (LinearMap.toSpanSingleton R R (c σ)))).hom

theorem extend_on_summand (n : ℕ) (c : Cochain R X n) (σ : X.obj (op ⦋n⦌)) :
    X.ιChainComplex (R := ModuleCat.of R R) σ ≫
      ModuleCat.ofHom (extendCochain R X n c) =
        ModuleCat.ofHom (LinearMap.toSpanSingleton R R (c σ)) := by
  simp [extendCochain, SSet.ιChainComplex]

theorem evaluate_extend (n : ℕ) (c : Cochain R X n) :
    evaluateCochain R X n (extendCochain R X n c) = c := by
  ext σ
  change ((X.ιChainComplex (R := ModuleCat.of R R) σ ≫
    ModuleCat.ofHom (extendCochain R X n c)) 1) = c σ
  rw [extend_on_summand]
  exact LinearMap.toSpanSingleton_apply_one R R (c σ)

theorem extend_evaluate (n : ℕ) (φ : Module.Dual R (Chains R X n)) :
    extendCochain R X n (evaluateCochain R X n φ) = φ := by
  have h : ModuleCat.ofHom (extendCochain R X n (evaluateCochain R X n φ)) =
      ModuleCat.ofHom φ := by
    apply SSet.chainComplex_hom_ext
    intro σ
    rw [extend_on_summand]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change r • φ (basisChain R X σ) = φ ((X.ιChainComplex (R := ModuleCat.of R R) σ) r)
    rw [← φ.map_smul]
    congr 1
    unfold basisChain
    rw [← (X.ιChainComplex (R := ModuleCat.of R R) σ).hom.map_smul]
    simp
  exact congrArg ModuleCat.Hom.hom h

/-- All simplicial cochains, without support restrictions, are exactly the
full dual of the simplicial chain module. -/
noncomputable def cochainEquiv (n : ℕ) :
    Module.Dual R (Chains R X n) ≃ₗ[R] Cochain R X n where
  toFun := evaluateCochain R X n
  invFun := extendCochain R X n
  left_inv := extend_evaluate R X n
  right_inv := evaluate_extend R X n
  map_add' := (evaluateCochain R X n).map_add
  map_smul' := (evaluateCochain R X n).map_smul

/-- Evaluation turns the dual of the chain boundary into the alternating
cochain differential. This uses the canonical Mathlib boundary map. -/
theorem evaluate_boundary (n : ℕ) (φ : Module.Dual R (Chains R X n)) :
    evaluateCochain R X (n + 1)
        (φ.comp ((X.chainComplex (ModuleCat.of R R)).d (n + 1) n).hom) =
      differential R X (evaluateCochain R X n φ) := by
  ext σ
  have h := congrArg ModuleCat.Hom.hom
    (X.ιChainComplex_d (R := ModuleCat.of R R) σ)
  simp only [ModuleCat.hom_comp, ModuleCat.hom_sum, ModuleCat.hom_zsmul] at h
  have he := congrArg (fun f : R →ₗ[R] Chains R X n => φ (f 1)) h
  change φ (((X.chainComplex (ModuleCat.of R R)).d (n + 1) n).hom
      ((X.ιChainComplex (R := ModuleCat.of R R) σ).hom 1)) =
    ∑ i : Fin (n + 2), (-1 : R) ^ i.val *
      φ ((X.ιChainComplex (R := ModuleCat.of R R) (X.δ i σ)).hom 1)
  simpa [zsmul_eq_mul] using he

end Submission.Lib.HS304Transgression.CupProduct
