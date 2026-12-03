module

public import Mathlib

@[expose] public section

namespace Submission.Obl.hs304_polyhedral_primary_obstruction

open CategoryTheory Limits

noncomputable section

/-- Evaluating a cocycle on a chain homotopy leaves only its lower-degree term. -/
theorem chainHomotopy_cocycle_formula {F : Type} [Ring F]
    {C D : ChainComplex (ModuleCat.{0} F) ℕ} {f g : C ⟶ D}
    (H : _root_.Homotopy f g) (n : ℕ) {A : ModuleCat.{0} F}
    (c : D.X (n + 1) ⟶ A) (hc : D.d (n + 2) (n + 1) ≫ c = 0) :
    f.f (n + 1) ≫ c = C.d (n + 1) n ≫ H.hom n (n + 1) ≫ c + g.f (n + 1) ≫ c := by
  rw [H.comm (n + 1), _root_.Homotopy.dNext_succ_chainComplex,
    _root_.Homotopy.prevD_chainComplex]
  simp only [Preadditive.add_comp, Category.assoc, hc, comp_zero, add_zero]

/-- Being a coboundary is preserved when the chain map is changed by a homotopy. -/
theorem coboundary_of_chainHomotopy {F : Type} [Ring F]
    {C D : ChainComplex (ModuleCat.{0} F) ℕ} {f g : C ⟶ D}
    (H : _root_.Homotopy f g) (n : ℕ) {A : ModuleCat.{0} F}
    (c : D.X (n + 1) ⟶ A) (hc : D.d (n + 2) (n + 1) ≫ c = 0)
    (b : C.X n ⟶ A) (hb : f.f (n + 1) ≫ c = C.d (n + 1) n ≫ b) :
    ∃ b' : C.X n ⟶ A, g.f (n + 1) ≫ c = C.d (n + 1) n ≫ b' := by
  refine ⟨b - H.hom n (n + 1) ≫ c, ?_⟩
  rw [Preadditive.comp_sub, ← hb]
  apply eq_sub_iff_add_eq.mpr
  exact (add_comm _ _).trans (chainHomotopy_cocycle_formula H n c hc).symm

/-- The pullback-coboundary hypothesis survives a homotopy of continuous maps. -/
theorem rational_coboundary_of_homotopic {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X, Y)}
    (H : f.Homotopic g) (n : ℕ)
    (c : (((AlgebraicTopology.singularChainComplexFunctor.{0, 0, 1} (ModuleCat.{0} ℚ)).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of Y)).X (n + 1) →ₗ[ℚ] ℚ)
    (hc : c.comp ((((AlgebraicTopology.singularChainComplexFunctor.{0, 0, 1}
      (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of Y)).d (n + 2) (n + 1)).hom = 0)
    (hb : ∃ b : (((AlgebraicTopology.singularChainComplexFunctor.{0, 0, 1}
      (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of X)).X n →ₗ[ℚ] ℚ,
      c.comp ((((AlgebraicTopology.singularChainComplexFunctor.{0, 0, 1}
        (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)).map (TopCat.ofHom f)).f (n + 1)).hom =
      b.comp ((((AlgebraicTopology.singularChainComplexFunctor.{0, 0, 1}
        (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of X)).d (n + 1) n).hom) :
    ∃ b : (((AlgebraicTopology.singularChainComplexFunctor.{0, 0, 1}
      (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of X)).X n →ₗ[ℚ] ℚ,
      c.comp ((((AlgebraicTopology.singularChainComplexFunctor.{0, 0, 1}
        (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)).map (TopCat.ofHom g)).f (n + 1)).hom =
      b.comp ((((AlgebraicTopology.singularChainComplexFunctor.{0, 0, 1}
        (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of X)).d (n + 1) n).hom := by
  obtain ⟨b, hb⟩ := hb
  let HH := TopCat.Homotopy.singularChainComplexFunctorObjMap
    (C := ModuleCat.{0} ℚ) (f := TopCat.ofHom f) (g := TopCat.ofHom g)
    (Classical.choice H) (ModuleCat.of ℚ ℚ)
  obtain ⟨b', hb'⟩ := coboundary_of_chainHomotopy HH n (ModuleCat.ofHom c)
    (ModuleCat.hom_ext hc) (ModuleCat.ofHom b) (ModuleCat.hom_ext hb)
  exact ⟨b'.hom, congrArg ModuleCat.Hom.hom hb'⟩

end

end Submission.Obl.hs304_polyhedral_primary_obstruction
