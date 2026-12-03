/-
Adapted from the shared own-tree o102 code of session x0358,
commit f3a8aa1b7332383147a07afa1b8d3d02b00a5783, file Submission/Lib/HS304RationalBar/QuasiIso.lean.
The author's original attribution comments are retained below.
This adaptation uses the published source while the shared-library intake is full.
-/
/-
Adapted from: here:o102
Developed on the o102 desk by session x0358.
-/
import Submission.Obl.hs304_rational_additive_bar_natural_formality.Bar.ProjectionLow

open CategoryTheory CategoryTheory.Limits
noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
namespace Submission.Obl.hs304_rational_additive_bar_natural_formality.Bar
variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

/-- Homology of the exterior complex is its indicated exterior power. -/
def exteriorBarHomologyIso (n : ℕ) :
    (exteriorBarComplex (R := R) (V := V)).homology n ≅
      ModuleCat.of R (⋀[R]^n V) :=
  ((exteriorBarComplex (R := R) (V := V)).isoHomologyπ _ n rfl
      (by simp [exteriorBarComplex, ChainComplex.of.d])).symm ≪≫
    (exteriorBarComplex (R := R) (V := V)).iCyclesIso n _ rfl
      (by simp [exteriorBarComplex, ChainComplex.of.d])

@[reassoc]
lemma exteriorBarHomologyIso_π (n : ℕ) :
    (exteriorBarComplex (R := R) (V := V)).homologyπ n ≫
      (exteriorBarHomologyIso (R := R) (V := V) n).hom =
    (exteriorBarComplex (R := R) (V := V)).iCycles n := by
  simp [exteriorBarHomologyIso]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma exteriorBarProjection_homologyMap (n : ℕ) :
    HomologicalComplex.homologyMap (exteriorBarProjection (R := R) (V := V)) n ≫
        (exteriorBarHomologyIso (R := R) (V := V) n).hom =
      ModuleCat.ofHom (exteriorBarHomologyMap (R := R) (V := V) n) := by
  apply (cancel_epi
    ((groupHomology.inhomogeneousChains (Rep.trivial R (Multiplicative V) R)).homologyπ n)).mp
  rw [HomologicalComplex.homologyπ_naturality_assoc, exteriorBarHomologyIso_π,
    HomologicalComplex.cyclesMap_i, exteriorBarHomologyMap_comp_π]
  rfl

lemma exteriorBarProjection_quasiIsoAt_iff (n : ℕ) :
    QuasiIsoAt (exteriorBarProjection (R := R) (V := V)) n ↔
      Function.Bijective (exteriorBarHomologyMap (R := R) (V := V) n) := by
  change _ ↔ Function.Bijective
    (ModuleCat.ofHom (exteriorBarHomologyMap (R := R) (V := V) n))
  rw [quasiIsoAt_iff_isIso_homologyMap, ← ConcreteCategory.isIso_iff_bijective,
    ← exteriorBarProjection_homologyMap]
  exact (isIso_comp_right_iff _ _).symm

lemma exteriorBarProjection_quasiIso_iff :
    QuasiIso (exteriorBarProjection (R := R) (V := V)) ↔
      ∀ n, Function.Bijective (exteriorBarHomologyMap (R := R) (V := V) n) := by
  simp only [quasiIso_iff, exteriorBarProjection_quasiIsoAt_iff]

/-- The exterior projection is always a quasi-isomorphism in degree zero. -/
lemma exteriorBarProjection_quasiIsoAt_zero :
    QuasiIsoAt (exteriorBarProjection (R := R) (V := V)) 0 := by
  rw [exteriorBarProjection_quasiIsoAt_iff]
  exact (ConcreteCategory.isIso_iff_bijective
    (ModuleCat.ofHom (exteriorBarHomologyMap (R := R) (V := V) 0))).mp
      (exteriorBarHomologyMap_zero_isIso (R := R) (V := V))

/-- In degree one the rational exterior projection is a quasi-isomorphism. -/
lemma exteriorBarProjection_quasiIsoAt_one
    (W : Type) [AddCommGroup W] [Module ℚ W] :
    QuasiIsoAt (exteriorBarProjection (R := ℚ) (V := W)) 1 := by
  rw [exteriorBarProjection_quasiIsoAt_iff]
  exact (ConcreteCategory.isIso_iff_bijective
    (ModuleCat.ofHom (exteriorBarHomologyMap (R := ℚ) (V := W) 1))).mp
      (exteriorBarHomologyMap_one_isIso W)

/-- The rank-one rational exterior projection is a quasi-isomorphism. -/
lemma rational_exteriorBarProjection_quasiIso :
    QuasiIso (exteriorBarProjection (R := ℚ) (V := ℚ)) := by
  rw [exteriorBarProjection_quasiIso_iff]
  intro n
  exact (ConcreteCategory.isIso_iff_bijective
    (ModuleCat.ofHom (exteriorBarHomologyMap (R := ℚ) (V := ℚ) n))).mp
      (rational_exteriorBarHomologyMap_isIso n)

end Submission.Obl.hs304_rational_additive_bar_natural_formality.Bar
