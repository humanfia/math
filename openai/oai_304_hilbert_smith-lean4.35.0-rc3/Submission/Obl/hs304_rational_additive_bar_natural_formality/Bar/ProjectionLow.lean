/-
Adapted from the shared own-tree o102 code of session x0358,
commit f3a8aa1b7332383147a07afa1b8d3d02b00a5783, file Submission/Lib/HS304RationalBar/ProjectionLow.lean.
The author's original attribution comments are retained below.
This adaptation uses the published source while the shared-library intake is full.
-/
/-
Adapted from: here:o102
Developed on the o102 desk by session x0358.
-/
import Submission.Obl.hs304_rational_additive_bar_natural_formality.Bar.Multilinear
import Submission.Obl.hs304_rational_additive_bar_natural_formality.Bar.Low
import Submission.Obl.hs304_rational_additive_bar_natural_formality.Bar.Cyclic

open CategoryTheory CategoryTheory.Limits
open Submission.Obl.hs304_rational_additive_bar_natural_formality.Bar

noncomputable section

namespace Submission.Obl.hs304_rational_additive_bar_natural_formality.Bar

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

lemma exteriorBarHomologyMap_comp_π (n : ℕ) :
    (groupHomology.inhomogeneousChains (Rep.trivial R (Multiplicative V) R)).homologyπ n ≫
        ModuleCat.ofHom (exteriorBarHomologyMap (R := R) (V := V) n) =
      (groupHomology.inhomogeneousChains (Rep.trivial R (Multiplicative V) R)).iCycles n ≫
        ModuleCat.ofHom (multilinearBarEval (exteriorPower.ιMulti R n).toMultilinearMap) := by
  change _ ≫ (HomologicalComplex.homologyMap (exteriorBarChainMap (R := R) (V := V) n) n ≫
    (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) n
      (ModuleCat.of R (⋀[R]^n V))).hom) = _
  rw [HomologicalComplex.homologyπ_naturality_assoc,
    HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom,
    HomologicalComplex.singleObjCyclesSelfIso_hom, ← Category.assoc,
    HomologicalComplex.cyclesMap_i]
  simp [exteriorBarChainMap, multilinearBarChainMap, Category.assoc]

lemma exteriorBarHomologyMap_one_single (W : Type) [AddCommGroup W] [Module ℚ W]
    (v : W) (a : ℚ) :
    exteriorPower.oneEquiv ℚ W
      (exteriorBarHomologyMap (R := ℚ) (V := W) 1
        (groupHomology.H1π (Rep.trivial ℚ (Multiplicative W) ℚ)
          ((groupHomology.cycles₁IsoOfIsTrivial (Rep.trivial ℚ (Multiplicative W) ℚ)).inv
            (Finsupp.single (Multiplicative.ofAdd v) a)))) = a • v := by
  let A := Rep.trivial ℚ (Multiplicative W) ℚ
  let c := (groupHomology.isoCycles₁ A).inv
    ((groupHomology.cycles₁IsoOfIsTrivial A).inv (Finsupp.single (Multiplicative.ofAdd v) a))
  have h := ConcreteCategory.congr_hom
    (exteriorBarHomologyMap_comp_π (R := ℚ) (V := W) 1) c
  change exteriorBarHomologyMap (R := ℚ) (V := W) 1
      (groupHomology.H1π A
        ((groupHomology.cycles₁IsoOfIsTrivial A).inv
          (Finsupp.single (Multiplicative.ofAdd v) a))) =
    multilinearBarEval (exteriorPower.ιMulti ℚ 1).toMultilinearMap
      ((groupHomology.inhomogeneousChains A).iCycles 1 c) at h
  rw [h]
  have hc := ConcreteCategory.congr_hom (groupHomology.isoCycles₁_inv_comp_iCycles A)
    ((groupHomology.cycles₁IsoOfIsTrivial A).inv (Finsupp.single (Multiplicative.ofAdd v) a))
  change (groupHomology.inhomogeneousChains A).iCycles 1 c =
    (groupHomology.chainsIso₁ A).inv
      ((groupHomology.shortComplexH1 A).moduleCatLeftHomologyData.i
        ((groupHomology.cycles₁IsoOfIsTrivial A).inv
          (Finsupp.single (Multiplicative.ofAdd v) a))) at hc
  rw [hc]
  change exteriorPower.oneEquiv ℚ W
    (multilinearBarEval (exteriorPower.ιMulti ℚ 1).toMultilinearMap
      (Finsupp.equivMapDomain (Equiv.funUnique (Fin 1) (Multiplicative W)).symm
        (Finsupp.single (Multiplicative.ofAdd v) a))) = a • v
  simp

lemma exteriorBarHomologyMap_one_eq (W : Type) [AddCommGroup W] [Module ℚ W] :
    exteriorBarHomologyMap (R := ℚ) (V := W) 1 =
      ((rationalAdditiveH1Equiv W).trans (exteriorPower.oneEquiv ℚ W).symm).toLinearMap := by
  let A := Rep.trivial ℚ (Multiplicative W) ℚ
  let e := exteriorPower.oneEquiv ℚ W
  let p : ModuleCat.of ℚ ((Multiplicative W) →₀ ℚ) ⟶ groupHomology A 1 :=
    (groupHomology.cycles₁IsoOfIsTrivial A).inv ≫ groupHomology.H1π A
  have hpre :
      (e.toLinearMap.comp (exteriorBarHomologyMap (R := ℚ) (V := W) 1)).comp p.hom =
        (rationalAdditiveH1Equiv W).toLinearMap.comp p.hom := by
    apply Finsupp.lhom_ext'
    intro g
    apply LinearMap.ext_ring
    change exteriorPower.oneEquiv ℚ W
        (exteriorBarHomologyMap (R := ℚ) (V := W) 1
          (groupHomology.H1π A ((groupHomology.cycles₁IsoOfIsTrivial A).inv
            (Finsupp.single g 1)))) =
      rationalAdditiveH1Equiv W
        (groupHomology.H1π A ((groupHomology.cycles₁IsoOfIsTrivial A).inv
          (Finsupp.single g 1)))
    exact (exteriorBarHomologyMap_one_single W g.toAdd 1).trans
      (rationalAdditiveH1Equiv_single W g.toAdd 1).symm
  have hp : Function.Surjective p := (ModuleCat.epi_iff_surjective p).mp inferInstance
  have hcomp : e.toLinearMap.comp (exteriorBarHomologyMap (R := ℚ) (V := W) 1) =
      (rationalAdditiveH1Equiv W).toLinearMap := by
    ext x
    obtain ⟨c, rfl⟩ := hp x
    exact LinearMap.congr_fun hpre c
  apply LinearMap.ext
  intro x
  apply e.injective
  simpa [e] using LinearMap.congr_fun hcomp x

lemma exteriorBarHomologyMap_one_isIso (W : Type) [AddCommGroup W] [Module ℚ W] :
    IsIso (ModuleCat.ofHom (exteriorBarHomologyMap (R := ℚ) (V := W) 1)) := by
  rw [exteriorBarHomologyMap_one_eq]
  change IsIso (((rationalAdditiveH1Equiv W).trans
    (exteriorPower.oneEquiv ℚ W).symm).toModuleIso.hom)
  infer_instance

lemma exteriorBarHomologyMap_zero_coordinate (a : R) :
    exteriorPower.zeroEquiv R V
      (exteriorBarHomologyMap (R := R) (V := V) 0
        (groupHomology.H0π (Rep.trivial R (Multiplicative V) R) a)) = a := by
  let A := Rep.trivial R (Multiplicative V) R
  let c := (groupHomology.cyclesIso₀ A).inv a
  have h := ConcreteCategory.congr_hom
    (exteriorBarHomologyMap_comp_π (R := R) (V := V) 0) c
  change exteriorBarHomologyMap (R := R) (V := V) 0 (groupHomology.H0π A a) =
    multilinearBarEval (exteriorPower.ιMulti R 0).toMultilinearMap
      ((groupHomology.inhomogeneousChains A).iCycles 0 c) at h
  rw [h]
  have hc := ConcreteCategory.congr_hom (groupHomology.cyclesIso₀_inv_comp_iCycles A) a
  change (groupHomology.inhomogeneousChains A).iCycles 0 c =
    (groupHomology.chainsIso₀ A).inv a at hc
  rw [hc]
  change exteriorPower.zeroEquiv R V
    (multilinearBarEval (exteriorPower.ιMulti R 0).toMultilinearMap
      (Finsupp.single (default : Fin 0 → Multiplicative V) a)) = a
  simp

lemma exteriorBarHomologyMap_zero_eq :
    exteriorBarHomologyMap (R := R) (V := V) 0 =
      ((groupHomology.H0IsoOfIsTrivial (Rep.trivial R (Multiplicative V) R)).toLinearEquiv.trans
        (exteriorPower.zeroEquiv R V).symm).toLinearMap := by
  let A := Rep.trivial R (Multiplicative V) R
  have hp : Function.Surjective (groupHomology.H0π A) :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  apply LinearMap.ext
  intro x
  obtain ⟨a, rfl⟩ := hp x
  apply (exteriorPower.zeroEquiv R V).injective
  rw [exteriorBarHomologyMap_zero_coordinate]
  simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  change a = (groupHomology.H0IsoOfIsTrivial A).hom (groupHomology.H0π A a)
  simpa only [ConcreteCategory.comp_apply, CategoryTheory.id_apply,
    groupHomology.H0IsoOfIsTrivial_inv_eq_π] using
      (ConcreteCategory.congr_hom (groupHomology.H0IsoOfIsTrivial A).inv_hom_id a).symm

lemma exteriorBarHomologyMap_zero_isIso :
    IsIso (ModuleCat.ofHom (exteriorBarHomologyMap (R := R) (V := V) 0)) := by
  rw [exteriorBarHomologyMap_zero_eq]
  change IsIso (((groupHomology.H0IsoOfIsTrivial (Rep.trivial R (Multiplicative V) R)).toLinearEquiv.trans
    (exteriorPower.zeroEquiv R V).symm).toModuleIso.hom)
  infer_instance

lemma rational_exteriorBarHomologyMap_isIso (n : ℕ) :
    IsIso (ModuleCat.ofHom (exteriorBarHomologyMap (R := ℚ) (V := ℚ) n)) := by
  rcases n with _ | _ | q
  · exact exteriorBarHomologyMap_zero_isIso
  · exact exteriorBarHomologyMap_one_isIso ℚ
  · have : Subsingleton (groupHomology (Rep.trivial ℚ (Multiplicative ℚ) ℚ) (q + 2)) :=
      ModuleCat.isZero_iff_subsingleton.mp
        (rational_groupHomology_isZero (Rep.trivial ℚ (Multiplicative ℚ) ℚ) q)
    have hspan : Submodule.span ℚ (Set.range (fun _ : Fin 1 => (1 : ℚ))) = ⊤ := by
      apply Submodule.eq_top_iff'.mpr
      intro a
      have h := Submodule.smul_mem (Submodule.span ℚ (Set.range (fun _ : Fin 1 => (1 : ℚ)))) a
        (Submodule.subset_span (Set.mem_range_self (0 : Fin 1)))
      simpa only [smul_eq_mul, mul_one] using h
    have : Subsingleton (⋀[ℚ]^(q + 2) ℚ) :=
      exteriorPower.subsingleton_of_span_eq_top_of_card_lt (fun _ : Fin 1 => (1 : ℚ))
        hspan (q + 2) (by simp)
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    constructor
    · intro x y h
      exact Subsingleton.elim _ _
    · intro y
      exact ⟨0, Subsingleton.elim _ _⟩

end Submission.Obl.hs304_rational_additive_bar_natural_formality.Bar
