module

public import Submission.Obl.hs304_rational_em_homology_detection.Algebra
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris

/-!
# Rational singular chains

The concrete simplex indexing is imported from
`LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris`.
The coproduct calculations below adapt that file's integral chain API to
rational coefficients.
-/



namespace Submission.Obl.hs304_rational_em_homology_detection

open CategoryTheory CategoryTheory.Limits
open Mathoverflow1973

noncomputable section

abbrev rationalComplex (X : Type) [TopologicalSpace X] :=
  (TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℚ ℚ)

abbrev RationalChains (X : Type) [TopologicalSpace X] (n : ℕ) :=
  (rationalComplex X).X n

abbrev rationalChainMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : rationalComplex X ⟶ rationalComplex Y :=
  SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) (ModuleCat.of ℚ ℚ)

def rationalSimplex (X : Type) [TopologicalSpace X] (n : ℕ)
    (σ : FirstHurewicz.SingularSimplex X n) : RationalChains X n :=
  ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of ℚ ℚ)
    (FirstHurewicz.simplexIndex X n σ)) 1

def rationalChainLift (X : Type) [TopologicalSpace X] (n : ℕ)
    {A : Type} [AddCommGroup A] [Module ℚ A]
    (f : FirstHurewicz.SingularSimplex X n → A) : RationalChains X n →ₗ[ℚ] A :=
  (Sigma.desc
    (fun s : (TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op (SimplexCategory.mk n)) =>
      ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ A
        (f ((FirstHurewicz.simplexIndexEquiv X n).symm s)))) :
    RationalChains X n ⟶ ModuleCat.of ℚ A).hom

@[simp]
theorem rationalChainLift_simplex (X : Type) [TopologicalSpace X] (n : ℕ)
    {A : Type} [AddCommGroup A] [Module ℚ A]
    (f : FirstHurewicz.SingularSimplex X n → A) (σ : FirstHurewicz.SingularSimplex X n) :
    rationalChainLift X n f (rationalSimplex X n σ) = f σ := by
  have h := Sigma.ι_comp_desc
    (fun s : (TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op (SimplexCategory.mk n)) =>
      ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ A
        (f ((FirstHurewicz.simplexIndexEquiv X n).symm s))))
    (FirstHurewicz.simplexIndex X n σ)
  have he := congrArg (fun g : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ A => g.hom 1) h
  change rationalChainLift X n f (rationalSimplex X n σ) =
    LinearMap.toSpanSingleton ℚ A
      (f ((FirstHurewicz.simplexIndexEquiv X n).symm (FirstHurewicz.simplexIndex X n σ))) 1 at he
  simpa only [LinearMap.toSpanSingleton_apply_one, FirstHurewicz.simplexIndex,
    Equiv.symm_apply_apply] using he

theorem rationalChain_ext (X : Type) [TopologicalSpace X] (n : ℕ)
    {A : Type} [AddCommGroup A] [Module ℚ A]
    {f g : RationalChains X n →ₗ[ℚ] A}
    (h : ∀ σ, f (rationalSimplex X n σ) = g (rationalSimplex X n σ)) : f = g := by
  have hcat : (ModuleCat.ofHom f : RationalChains X n ⟶ ModuleCat.of ℚ A) =
      ModuleCat.ofHom g := by
    apply SSet.chainComplex_hom_ext
    intro s
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change f (((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of ℚ ℚ) s).hom 1) =
      g (((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of ℚ ℚ) s).hom 1)
    have hs := h ((FirstHurewicz.simplexIndexEquiv X n).symm s)
    simpa only [rationalSimplex, FirstHurewicz.simplexIndex, Equiv.apply_symm_apply] using hs
  exact congrArg ModuleCat.Hom.hom hcat

theorem rationalBoundary_simplex (X : Type) [TopologicalSpace X] (n : ℕ)
    (σ : FirstHurewicz.SingularSimplex X (n + 1)) :
    (rationalComplex X).d (n + 1) n (rationalSimplex X (n + 1) σ) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        rationalSimplex X n (σ.comp (FirstHurewicz.simplexFace n i)) := by
  have h := (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex_d (R := ModuleCat.of ℚ ℚ)
    (FirstHurewicz.simplexIndex X (n + 1) σ)
  let ev : (ModuleCat.of ℚ ℚ ⟶ RationalChains X n) →+ RationalChains X n :=
    { toFun := fun f => f.hom 1
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have he := congrArg ev h
  rw [map_sum] at he
  simp only [map_zsmul, FirstHurewicz.simplexIndex_face] at he
  exact he

@[simp]
theorem rationalChainMap_simplex {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) (σ : FirstHurewicz.SingularSimplex X n) :
    (rationalChainMap f).f n (rationalSimplex X n σ) = rationalSimplex Y n (f.comp σ) := by
  have h := SSet.ι_chainComplexMap_f (TopCat.toSSet.obj (TopCat.of X))
    (TopCat.toSSet.obj (TopCat.of Y)) (TopCat.toSSet.map (TopCat.ofHom f))
    (ModuleCat.of ℚ ℚ) (FirstHurewicz.simplexIndex X n σ)
  exact congrArg (fun g : ModuleCat.of ℚ ℚ ⟶ RationalChains Y n => g.hom 1) h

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
