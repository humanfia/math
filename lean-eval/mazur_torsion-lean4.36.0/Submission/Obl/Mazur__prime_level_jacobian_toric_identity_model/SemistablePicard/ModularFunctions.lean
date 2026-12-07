import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.ScalarFunctions
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.ModularAdicPicard
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.ProjectiveComponents
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalCurve.IntegralModularModel
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticFibers
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
open AlgebraicGeometry CategoryTheory Limits
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open Submission.Obl.Mazur__abelian_hom_connected_finite_factor
open Submission.Obl.Mazur__hecke_translate_unramified_stalk.MarkedRestriction
open Submission.Lib.SplitToricReduction
open scoped Submission.Lib.SplitToricReduction
open NodalCurve
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra AddCommGroup.toIntModule
attribute [local instance 2100] Algebra.toModule
variable (p : ℕ)
theorem modular_change_cartesian {R S : Type} [CommRing R] [CommRing S] (q : R →+* S) :
    IsPullback (ModularAdicPicard.change p q) (ArithmeticCurve.fiber p S).hom
      (ArithmeticCurve.fiber p R).hom (Spec.map (CommRingCat.ofHom q)) :=
  AdicThickenings.fiberMap_cartesian (ArithmeticCurve.model p).hom _ (specZIsTerminal.hom_ext _ _)
variable [Fact p.Prime]
/-- Both marked affine charts are reduced subrings of pairs of polynomial rings. -/
theorem modular_geometric_reduced (k : Type) [Field k] [IsAlgClosed k] [CharP k p] [Algebra (ZMod p) k] :
    IsReduced (ArithmeticCurve.fiber p k).left := by
  let C := ArithmeticCurve.fiber p k
  have reducedChart (i : Fin 2) (Q : Polynomial k)
      (e : (TensorProduct ℤ k (ArithmeticCurve.chartOrder p i)) ≃ₐ[k] LevelCrossings.polynomialGluing p Q) :
      IsReduced (LevelCrossings.chartOpen p k i).toScheme := by
    let A := TensorProduct ℤ k (ArithmeticCurve.chartOrder p i)
    have : _root_.IsReduced A := isReduced_of_injective
      ((LevelCrossings.polynomialGluing p Q).val.toRingHom.comp e.toRingHom) (Subtype.val_injective.comp e.injective)
    exact isReduced_of_isOpenImmersion (LevelCrossings.chartToSpec p k i).hom
  have hred (i : Fin 2) : IsReduced (LevelCrossings.chartOpen p k i).toScheme := by
    fin_cases i
    · obtain ⟨Q,_,_,_,e,_⟩ := LevelCrossings.finite_chart_presentation p k
      exact reducedChart _ _ e
    · obtain ⟨Q,_,e,_⟩ := LevelCrossings.reciprocal_chart_presentation p k
      exact reducedChart _ _ e
  apply +allowSynthFailures isReduced_of_isReduced_stalk
  intro x
  obtain ⟨i,hi⟩ := ArithmeticCurve.cover p (pullback.fst (ArithmeticCurve.model p).hom (scalarMap ℤ k) x)
  have aux (i : Fin 2) (hx : x ∈ LevelCrossings.chartOpen p k i) :
      _root_.IsReduced ((ArithmeticCurve.fiber p k).left.presheaf.stalk x) := by
    let q : (LevelCrossings.chartOpen p k i).toScheme := ⟨x,hx⟩
    let f := (LevelCrossings.chartOpen p k i).ι.stalkMap q
    have := hred i
    exact isReduced_of_injective f.hom (ConcreteCategory.bijective_of_isIso f).injective
  exact aux i ((LevelCrossings.chart_membership p k i x).mpr hi)
theorem modular_flat_fiber (R : Type) [CommRing R] : Flat (ArithmeticCurve.fiber p R).hom := by
  have : Flat (ArithmeticCurve.model p).hom := fullModularStructure_flat p
  exact inferInstanceAs (Flat (pullback.snd (ArithmeticCurve.model p).hom (scalarMap ℤ R)))
theorem modular_prime_reduced : IsReduced (ArithmeticCurve.fiber p (ZMod p)).left := by
  let k := AlgebraicClosure (ZMod p)
  let i := Spec.algebraMap (ZMod p) k
  let C := ArithmeticCurve.fiber p (ZMod p)
  have := modular_geometric_reduced p k
  have : IsReduced (pullback C.hom i) := isReduced_of_isOpenImmersion (ArithmeticCurve.iterated p i).hom.left
  have : IsDominant i := ⟨(Function.surjective_to_subsingleton i).denseRange⟩
  have : IsSchemeTheoreticallyDominant i := .of_isDominant i
  have : Flat C.hom := modular_flat_fiber p _
  exact IsSchemeTheoreticallyDominant.isReduced (pullback.fst C.hom i)
/-- The level fiber has scalar functions, over every field of level characteristic. -/
theorem modular_level_functions (k : Type) [Field k] [Algebra (ZMod p) k] :
    IsIso (ArithmeticCurve.fiber p k).hom.appTop := by
  let C := ArithmeticCurve.fiber p (ZMod p)
  have := modular_prime_reduced p
  have := ArithmeticCurve.connected p p
  have := ArithmeticCurve.proper_fiber p (ZMod p)
  have : IsIso C.hom.appTop := scalar_on_connected_reduced C.hom
    (ArithmeticCurve.sectionOver p (ZMod p)).left (ArithmeticCurve.sectionOver p (ZMod p)).w
  have : Flat (Spec.algebraMap (ZMod p) k) := by
    rw [Flat.SpecMap_iff]
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  exact flat_base_scalars (modular_change_cartesian p (algebraMap (ZMod p) k))
/-- Formation of global functions on the pointed integral modular curve over W
commutes with arbitrary base change, including all infinitesimal tests. -/
theorem modular_witt_functions {T X : Scheme} (t : T ⟶ Spec (.of (wittRing p)))
    (j : X ⟶ (ArithmeticCurve.fiber p (wittRing p)).left) (u : X ⟶ T)
    (H : IsPullback j u (ArithmeticCurve.fiber p (wittRing p)).hom t) : IsoOnSections u := by
  let R := wittRing p
  let k := IsLocalRing.ResidueField R
  let C := ArithmeticCurve.fiber p R
  have : IsProper C.hom := ArithmeticCurve.proper_fiber p R
  have : Flat C.hom := modular_flat_fiber p R
  have : IsProper (ArithmeticCurve.model p).hom := MarkedProjectiveLine.proper_structure p
  have : IsIso (ArithmeticCurve.model p).hom.appTop := ArithmeticCurve.global_functions p
  have : Flat (scalarMap ℤ R) := by
    rw [Flat.SpecMap_iff]
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  have : IsIso C.hom.appTop := flat_base_scalars (IsPullback.of_hasPullback (ArithmeticCurve.model p).hom (scalarMap ℤ R))
  let hπ := WittVector.irreducible p (k := AlgebraicClosure (ZMod p))
  let e : k ≃+* AlgebraicClosure (ZMod p) := (Ideal.quotEquivOfEq hπ.maximalIdeal_eq).trans WittVector.quotientPEquiv
  have : CharP k p := charP_of_injective_ringHom (f := e.symm.toRingHom) e.symm.injective p
  let := ZMod.algebra k p
  have : IsIso (ArithmeticCurve.fiber p k).hom.appTop := modular_level_functions p k
  let a := ArithmeticCurve.iterated p (Spec.algebraMap R k)
  have : IsIso a.hom.left.appTop := Scheme.Γ.map_isIso a.hom.left.op
  have he := congrArg Scheme.Hom.appTop a.hom.w
  simp only [Scheme.Hom.comp_appTop] at he
  have : IsIso (pullback.snd C.hom (Spec.algebraMap R k)).appTop := he ▸ inferInstance
  exact ScalarFunctions.all_tests C (ArithmeticCurve.sectionOver p R) t j u H
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
