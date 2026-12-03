import Submission.Obl.hs304_rational_additive_bar_natural_formality.NativeDimensions

open CategoryTheory

noncomputable section

namespace Submission.Obl.hs304_rational_additive_bar_natural_formality

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-- Signed permutation cycles show that the exterior projection is onto. -/
lemma exteriorMap_surjective (V : Type) [AddCommGroup V] [Module ℚ V] (n : ℕ) :
    Function.Surjective (Bar.exteriorBarHomologyMap (R := ℚ) (V := V) n) := by
  apply Bar.Cycles.homologyMap_surjective_of_wedgeEvaluation
  simpa only [Bar.multilinearBarEval, AlternatingMap.coe_multilinearMap] using
    Bar.exteriorBarHomologyMap_comp_π (R := ℚ) (V := V) n

/-- Transfer the finite-dimensional calculation from the native nerve to the
inhomogeneous bar model. -/
lemma barHomology_finite_rank (V : Type) [AddCommGroup V] [Module ℚ V]
    [Module.Finite ℚ V] (n : ℕ) :
    Module.Finite ℚ (groupHomology (Rep.trivial ℚ (Multiplicative V) ℚ) n) ∧
      Module.finrank ℚ (groupHomology (Rep.trivial ℚ (Multiplicative V) ℚ) n) =
        (Module.finrank ℚ V).choose n := by
  let E : (rationalNerveChains V).homology n ≃ₗ[ℚ]
      groupHomology (Rep.trivial ℚ (Multiplicative V) ℚ) n :=
    ((HomologicalComplex.homologyFunctor _ _ n).mapIso
      (Bar.nerveBarChainIso ℚ (Multiplicative V))).toLinearEquiv
  have h := rationalNerveHomology_finite_rank V n
  let : Module.Finite ℚ ((rationalNerveChains V).homology n) := h.1
  exact ⟨Module.Finite.equiv E, E.finrank_eq.symm.trans h.2⟩

/-- In finite dimension, surjectivity and equal dimensions give bijectivity. -/
lemma exteriorMap_bijective_finite (V : Type) [AddCommGroup V] [Module ℚ V]
    [Module.Finite ℚ V] (n : ℕ) :
    Function.Bijective (Bar.exteriorBarHomologyMap (R := ℚ) (V := V) n) := by
  have h := barHomology_finite_rank V n
  let : Module.Finite ℚ (groupHomology (Rep.trivial ℚ (Multiplicative V) ℚ) n) := h.1
  have hrank : Module.finrank ℚ (groupHomology (Rep.trivial ℚ (Multiplicative V) ℚ) n) =
      Module.finrank ℚ (⋀[ℚ]^n V) := by
    rw [h.2, exteriorPower.finrank_eq]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mpr
    (exteriorMap_surjective V n), exteriorMap_surjective V n⟩

/-- Every bar class has finite support, so the finite-dimensional result gives
bijectivity in arbitrary rank. -/
lemma exteriorMap_bijective (V : Type) [AddCommGroup V] [Module ℚ V] (n : ℕ) :
    Function.Bijective (Bar.exteriorBarHomologyMap (R := ℚ) (V := V) n) := by
  apply Bar.exteriorBarHomologyMap_bijective_of_finite V n
  intro W hW
  let : Module.Finite ℚ W := hW
  exact exteriorMap_bijective_finite W n

/-- The degreewise exterior-complex functor is the standard exterior power. -/
def exteriorFunctorEvalIso (p : ℕ) :
    Bar.exteriorBarComplexFunctor ℚ ⋙
      HomologicalComplex.eval (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) p ≅
        ModuleCat.exteriorPower.functor ℚ p :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro V W f
    apply ModuleCat.hom_ext
    rfl)

end Submission.Obl.hs304_rational_additive_bar_natural_formality
