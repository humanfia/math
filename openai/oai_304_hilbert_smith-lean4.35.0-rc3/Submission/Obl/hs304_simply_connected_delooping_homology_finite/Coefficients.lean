import Mathlib

/-!
# Finite generation with constant coefficients

A finite free coefficient presentation and the long exact homology sequence
suffice for the coefficient-finiteness input in the path-loop spectral sequence.
-/

namespace Submission.Obl.hs304_simply_connected_delooping_homology_finite

open CategoryTheory Limits

set_option backward.isDefEq.respectTransparency false

noncomputable section

variable {R : Type} [CommRing R]

/-- An additive functor sends finite free modules to finite modules if its value
on the rank-one free module is finite. -/
theorem additive_finite_free (G : ModuleCat.{0} R ⥤ ModuleCat.{0} R) [G.Additive]
    (M : ModuleCat.{0} R) [Module.Free R M] [Module.Finite R M]
    [Module.Finite R (G.obj (ModuleCat.of R R))] : Module.Finite R (G.obj M) := by
  let b := Module.Free.chooseBasis R M
  let e := b.equivFun.toModuleIso
  let e' := G.mapIso e ≪≫ (G.mapIso (ModuleCat.biproductIsoPi
    (fun _ : Module.Free.ChooseBasisIndex R M => ModuleCat.of R R))).symm ≪≫
      G.mapBiproduct (fun _ : Module.Free.ChooseBasisIndex R M => ModuleCat.of R R) ≪≫
        ModuleCat.biproductIsoPi
          (fun _ : Module.Free.ChooseBasisIndex R M => G.obj (ModuleCat.of R R))
  exact Module.Finite.equiv e'.toLinearEquiv.symm

/-- Singular chains, with the topological space fixed and the coefficient module
varying. -/
abbrev coefficientChains (X : TopCat.{0}) : ModuleCat.{0} R ⥤ ChainComplex (ModuleCat.{0} R) ℕ :=
  AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} R) ⋙
    (evaluation _ _).obj X

/-- Singular homology regarded as a functor of the coefficient module. -/
abbrev coefficientHomology (X : TopCat.{0}) (n : ℕ) : ModuleCat.{0} R ⥤ ModuleCat.{0} R :=
  coefficientChains X ⋙ HomologicalComplex.homologyFunctor _ _ n

/-- A short exact coefficient sequence induces a short exact sequence of singular
chain complexes. In each degree this is exactness of coproducts of modules. -/
theorem coefficientChains_shortExact (X : TopCat.{0})
    (S : ShortComplex (ModuleCat.{0} R)) (hS : S.ShortExact) :
    (S.map (coefficientChains X)).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  let I := (TopCat.toSSet.obj X).obj (Opposite.op (SimplexCategory.mk n))
  let G := (Functor.const (Discrete I) : ModuleCat.{0} R ⥤ Discrete I ⥤ ModuleCat.{0} R) ⋙ colim
  exact hS.map_of_exact G

/-- Finite end terms force a finite middle term in an exact module sequence over
a Noetherian ring. Surjectivity onto the right end is unnecessary. -/
theorem exact_middle_finite [IsNoetherianRing R]
    (S : ShortComplex (ModuleCat.{0} R)) (hS : S.Exact)
    [Module.Finite R S.X₁] [Module.Finite R S.X₃] : Module.Finite R S.X₂ := by
  have : Module.Finite R S.g.hom.range := inferInstance
  apply Module.Finite.of_exact (f := S.f.hom) (g := S.g.hom.rangeRestrict)
  · intro x
    change (S.g.hom.rangeRestrict x = 0) ↔ _
    rw [Subtype.ext_iff]
    exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS x
  · exact S.g.hom.surjective_rangeRestrict

/-- Finite generation of integral homology through degree `n` gives finite
generation through that degree with any finite coefficient module. The proof
works over every principal ideal domain. -/
theorem homology_finite_coefficients [IsDomain R] [IsPrincipalIdealRing R]
    (X : TopCat.{0}) (n : ℕ)
    (h : ∀ i ≤ n, Module.Finite R ((coefficientHomology X i).obj (ModuleCat.of R R)))
    (M : ModuleCat.{0} R) [Module.Finite R M] :
    Module.Finite R ((coefficientHomology X n).obj M) := by
  obtain ⟨r, f, hf⟩ := Module.Finite.exists_fin' R M
  let S := f.shortComplexKer
  have hS := coefficientChains_shortExact X S (f.shortExact_shortComplexKer hf)
  let C := S.map (coefficientChains X)
  have hfree (i : ℕ) (hi : i ≤ n) :
      Module.Finite R (C.X₂.homology i) := by
    have := h i hi
    exact additive_finite_free (coefficientHomology X i) (ModuleCat.of R (Fin r → R))
  cases n with
  | zero =>
    have := hfree 0 le_rfl
    have := hS.epi_g
    have : Epi (HomologicalComplex.homologyMap C.g 0) :=
      HomologicalComplex.epi_homologyMap_of_epi_of_not_rel C.g 0 (by simp)
    exact Module.Finite.of_surjective (HomologicalComplex.homologyMap C.g 0).hom
      ((ModuleCat.epi_iff_surjective _).mp inferInstance)
  | succ n =>
    have : Module.Finite R (C.X₂.homology (n + 1)) := hfree (n + 1) le_rfl
    have : Module.Finite R (C.X₁.homology n) := by
      have := h n (by omega)
      exact additive_finite_free (coefficientHomology X n) (ModuleCat.of R f.ker)
    exact exact_middle_finite _ (hS.homology_exact₃ (n + 1) n rfl)

end

end Submission.Obl.hs304_simply_connected_delooping_homology_finite
