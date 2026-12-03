import Submission.Obl.hs304_rational_em_homology_detection.Algebra

/-!
# Specializing the algebra to rational singular cochains

Adapted from session x0092, commit 70f3881,
Submission/Obl/hs304_rational_em_homology_detection/RationalChains.lean.
Only the Mathlib-native short-complex specialization is needed here.
-/

namespace Submission.Obl.hs304_rational_em_homology_detection

open CategoryTheory

noncomputable section

abbrev rationalComplex (X : Type) [TopologicalSpace X] :=
  (TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℚ ℚ)

abbrev RationalChains (X : Type) [TopologicalSpace X] (n : ℕ) :=
  (rationalComplex X).X n

abbrev rationalChainMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : rationalComplex X ⟶ rationalComplex Y :=
  SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) (ModuleCat.of ℚ ℚ)


/-- A rational singular cocycle pulls back to a coboundary whenever the map
on rational singular homology is zero. -/
theorem rational_cocycle_pullback {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ)
    (hf : ((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1}
      (ModuleCat.{0} ℚ) (n + 1)).obj (ModuleCat.of ℚ ℚ)).map (TopCat.ofHom f) = 0)
    (c : RationalChains Y (n + 1) →ₗ[ℚ] ℚ)
    (hc : c.comp ((rationalComplex Y).d (n + 2) (n + 1)).hom = 0) :
    ∃ b : RationalChains X n →ₗ[ℚ] ℚ,
      c.comp ((rationalChainMap f).f (n + 1)).hom =
        b.comp ((rationalComplex X).d (n + 1) n).hom := by
  let φ := (HomologicalComplex.shortComplexFunctor (ModuleCat ℚ)
    (ComplexShape.down ℕ) (n + 1)).map (rationalChainMap f)
  have hφ : ShortComplex.homologyMap φ = 0 := hf
  have hc' : ((rationalComplex Y).sc (n + 1)).f ≫ ModuleCat.ofHom c = 0 :=
    by
      change (rationalComplex Y).d ((ComplexShape.down ℕ).prev (n + 1)) (n + 1) ≫
        ModuleCat.ofHom c = 0
      rw [_root_.ChainComplex.prev]
      exact ModuleCat.hom_ext hc
  have res := cocycle_comp_eq_coboundary_of_homologyMap_eq_zero φ hφ
    (ModuleCat.ofHom c) hc'
  have res' : ∃ b : RationalChains X n ⟶ ModuleCat.of ℚ ℚ,
      (rationalChainMap f).f (n + 1) ≫ ModuleCat.ofHom c =
        (rationalComplex X).d (n + 1) n ≫ b := by
    change ∃ b : (rationalComplex X).X ((ComplexShape.down ℕ).next (n + 1)) ⟶ ModuleCat.of ℚ ℚ,
      (rationalChainMap f).f (n + 1) ≫ ModuleCat.ofHom c =
        (rationalComplex X).d (n + 1) ((ComplexShape.down ℕ).next (n + 1)) ≫ b at res
    rwa [_root_.ChainComplex.next_nat_succ] at res
  obtain ⟨b, hb⟩ := res'
  exact ⟨b.hom, congrArg ModuleCat.Hom.hom hb⟩


end
end Submission.Obl.hs304_rational_em_homology_detection
