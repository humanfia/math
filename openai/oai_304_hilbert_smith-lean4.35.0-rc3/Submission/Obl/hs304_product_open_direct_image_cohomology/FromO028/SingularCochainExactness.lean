-- Adapted from this LOT tree, obligation o028, session x0078,
-- commit 348055ded2c6bb7dd9cdf11a725c021de8f7047a.
-- Original file: Submission/Obl/hs304_fixed_lattice_characters/SingularCochainExactness.lean.
-- Original provenance comments are retained below.
import Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.SingularCochainSheaf
import Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.PresheafLocalExactness
import Submission.Lib.HS304TestTopology.ContractibleBasis
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
Local exactness of the actual singular cochains over a field.
The universal-coefficient comparison is the accepted transgression theorem.
-/

namespace Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Simplicial
open scoped Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028

namespace SingularCochainSheaf

open Submission.Lib.HS304Transgression.CupProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

variable (K : Type) [Field K]

/-- Positive singular homology with arbitrary field coefficients vanishes
on a contractible space. -/
theorem contractible_singularHomology_isZero (X : TopCat.{0}) [ContractibleSpace X]
    (n : ℕ) (hn : n ≠ 0) :
    IsZero ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} K) n).obj
      (ModuleCat.of K K)).obj X)) := by
  let F := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} K) n).obj
    (ModuleCat.of K K)
  obtain ⟨x, ⟨H⟩⟩ := id_nullhomotopic X
  let p : X ⟶ TopCat.of Unit := TopCat.ofHom (ContinuousMap.const X ())
  let s : TopCat.of Unit ⟶ X := TopCat.ofHom (ContinuousMap.const Unit x)
  have hpoint : IsZero (F.obj (TopCat.of Unit)) :=
    AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{0} K) n (ModuleCat.of K K) (TopCat.of Unit) hn
  have hH : F.map (𝟙 X) = F.map (p ≫ s) :=
    TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      (f := 𝟙 X) (g := p ≫ s) H (ModuleCat.of K K) n
  apply (IsZero.iff_id_eq_zero _).mpr
  calc
    𝟙 (F.obj X) = F.map (𝟙 X) := (CategoryTheory.Functor.map_id F X).symm
    _ = F.map (p ≫ s) := hH
    _ = 0 := by
      rw [CategoryTheory.Functor.map_comp, hpoint.eq_of_tgt (F.map p) 0, zero_comp]

/-- Every positive singular cocycle on a contractible space has an actual
singular-cochain primitive. -/
theorem contractible_cocycle_has_primitive (X : TopCat.{0}) [ContractibleSpace X]
    (n : ℕ) (c : Cochain K (TopCat.toSSet.obj X) (n + 1))
    (hc : Submission.Lib.HS304Transgression.CupProduct.differential K _ c = 0) :
    ∃ b : Cochain K (TopCat.toSSet.obj X) n,
      Submission.Lib.HS304Transgression.CupProduct.differential K _ b = c := by
  let C := cochainComplex K (TopCat.toSSet.obj X)
  have hd (m : ℕ) : C.d m (m + 1) =
      AlgebraicTopology.AlternatingCofaceMapComplex.objD
        (cosimplicialCochains K (TopCat.toSSet.obj X)) m := by
    dsimp only [C, cochainComplex, AlgebraicTopology.AlternatingCofaceMapComplex.obj]
    exact CochainComplex.of_d
      (fun m => (cosimplicialCochains K (TopCat.toSSet.obj X)).obj ⦋m⦌)
      (AlgebraicTopology.AlternatingCofaceMapComplex.objD
        (cosimplicialCochains K (TopCat.toSSet.obj X))) m
  have hz : IsZero (C.homology (n + 1)) :=
    (singular_cochainHomology_isZero_iff K X (n + 1)).mpr
      (contractible_singularHomology_isZero K X (n + 1) (Nat.succ_ne_zero n))
  have he : C.ExactAt (n + 1) :=
    (HomologicalComplex.exactAt_iff_isZero_homology C (n + 1)).mpr hz
  have hs : (C.sc' n (n + 1) (n + 2)).Exact :=
    (HomologicalComplex.exactAt_iff' C n (n + 1) (n + 2) (by simp) (by simp)).mp he
  have hker : c ∈ LinearMap.ker (C.d (n + 1) (n + 2)).hom := by
    change (C.d (n + 1) ((n + 1) + 1)) c = 0
    rw [hd]
    exact (differential_eq_objD K (TopCat.toSSet.obj X) c).symm.trans hc
  obtain ⟨b, hb⟩ := (hs.moduleCat_range_eq_ker.symm ▸ hker)
  refine ⟨b, ?_⟩
  change (C.d n (n + 1)) b = c at hb
  rw [hd] at hb
  exact (differential_eq_objD K (TopCat.toSSet.obj X) b).trans hb

/-- Two consecutive actual presheaf coboundaries. -/
def consecutiveComplex (X : TopCat.{0}) (n : ℕ) :
    ShortComplex (TopCat.Presheaf (ModuleCat.{0} K) X) :=
  ShortComplex.mk (differential K X n) (differential K X (n + 1))
    (differential_squared K X n)

/-- A contractible open basis makes every positive stalk cocycle a boundary. -/
theorem stalk_consecutive_exact (X : TopCat.{0})
    (hX : Submission.Lib.HS304TestTopology.HasContractibleOpenBasis X) (n : ℕ) (x : X) :
    ((consecutiveComplex K X n).map
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} K) x)).Exact := by
  apply presheaf_stalk_exact_of_locally_exact K X _ _ x
  intro y U hyU
  obtain ⟨V, hVo, hyV, hVU, hVc⟩ := hX y U U.isOpen hyU
  let V' : Opens X := ⟨V, hVo⟩
  refine ⟨V', hyV, hVU, ?_⟩
  letI : ContractibleSpace ((Opens.toTopCat X).obj V') := hVc
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro c hc
  change AlgebraicTopology.AlternatingCofaceMapComplex.objD
    (cosimplicialCochains K (TopCat.toSSet.obj ((Opens.toTopCat X).obj V'))) (n + 1) c = 0 at hc
  obtain ⟨b, hb⟩ := contractible_cocycle_has_primitive K ((Opens.toTopCat X).obj V') n c
    ((differential_eq_objD K _ c).trans hc)
  refine ⟨b, ?_⟩
  change AlgebraicTopology.AlternatingCofaceMapComplex.objD
    (cosimplicialCochains K (TopCat.toSSet.obj ((Opens.toTopCat X).obj V'))) n b = c
  exact (differential_eq_objD K _ b).symm.trans hb

/-- Positive exactness after actual degreewise sheafification. -/
theorem sheaf_consecutive_exact (X : TopCat.{0})
    (hX : Submission.Lib.HS304TestTopology.HasContractibleOpenBasis X) (n : ℕ) :
    ((consecutiveComplex K X n).map (moduleSheafification K X)).Exact :=
  sheafification_exact_of_stalk_exact K X _ (stalk_consecutive_exact K X hX n)

theorem presheafComplex_d (X : TopCat.{0}) (n : ℕ) :
    (presheafComplex K X).d n (n + 1) = differential K X n := by
  exact CochainComplex.of_d (presheaf K X) (differential K X) n

/-- The singular-cochain sheaf complex has zero positive cohomology sheaves
on every space with a contractible open basis. -/
theorem sheafComplex_exactAt_succ (X : TopCat.{0})
    (hX : Submission.Lib.HS304TestTopology.HasContractibleOpenBasis X) (n : ℕ) :
    (sheafComplex K X).ExactAt (n + 1) := by
  apply (HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp)).mpr
  let E := moduleSheafification K X
  let e : (consecutiveComplex K X n).map E ≅
      (sheafComplex K X).sc' n (n + 1) (n + 2) :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by
        change (𝟙 (E.obj (presheaf K X n))) ≫ E.map ((presheafComplex K X).d n (n + 1)) =
          E.map (differential K X n) ≫ 𝟙 _
        simp only [Category.id_comp, Category.comp_id]
        exact congrArg E.map (presheafComplex_d K X n))
      (by
        change (𝟙 (E.obj (presheaf K X (n + 1)))) ≫
            E.map ((presheafComplex K X).d (n + 1) ((n + 1) + 1)) =
          E.map (differential K X (n + 1)) ≫ 𝟙 _
        simp only [Category.id_comp, Category.comp_id]
        exact congrArg E.map (presheafComplex_d K X (n + 1)))
  exact ShortComplex.exact_of_iso e (sheaf_consecutive_exact K X hX n)

end

end SingularCochainSheaf

end Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028
