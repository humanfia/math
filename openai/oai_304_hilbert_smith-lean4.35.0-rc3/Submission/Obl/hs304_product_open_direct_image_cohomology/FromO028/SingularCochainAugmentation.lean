-- Adapted from this LOT tree, obligation o028, session x0078,
-- commit 348055ded2c6bb7dd9cdf11a725c021de8f7047a.
-- Original file: Submission/Obl/hs304_fixed_lattice_characters/SingularCochainAugmentation.lean.
-- Original provenance comments are retained below.
import Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.SingularCochainExactness
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy
import Submission.Lib.HS304TestTopology.CanonicalConstants

/-! The canonical coefficient-one map is the degree-zero kernel of singular cochains. -/

namespace Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Simplicial
open scoped Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028

namespace SingularCochainSheaf

open Submission.Lib.HS304Transgression.CupProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

variable (R : Type) [CommRing R]

/-- A zero-cocycle on a connected simplicial set is literally a constant
function on its vertices. -/
theorem zero_cocycle_constant (T : SSet.{0}) [T.IsConnected]
    (c : Cochain R T 0)
    (hc : Submission.Lib.HS304Transgression.CupProduct.differential R T c = 0) :
    ∃ r : R, c = fun _ => r := by
  have hedge : ∀ ⦃x y : T.obj (op ⦋0⦌)⦄ (_ : T.Edge x y), c x = c y := by
    intro x y e
    have he := congrFun hc e.edge
    have he' : c (T.δ 0 e.edge) - c (T.δ 1 e.edge) = 0 := by
      simpa [Submission.Lib.HS304Transgression.CupProduct.differential,
        Fin.sum_univ_succ, SimplicialObject.δ, sub_eq_add_neg] using he
    exact (congrArg c e.src_eq).symm.trans
      ((sub_eq_zero.mp he').symm.trans (congrArg c e.tgt_eq))
  let f := SSet.π₀.lift c hedge
  let v : T.obj (op ⦋0⦌) := Classical.arbitrary _
  refine ⟨c v, ?_⟩
  funext w
  exact congrArg f (Subsingleton.elim (SSet.π₀.mk w) (SSet.π₀.mk v))

/-- The coefficient-one augmentation and its outgoing differential. -/
def augmentedComplex (X : TopCat.{0}) :
    ShortComplex (TopCat.Presheaf (ModuleCat.{0} R) X) :=
  ShortComplex.mk (augmentation R X) (differential R X 0) (augmentation_differential R X)

/-- The actual augmentation is injective on stalks, including on spaces
with empty open subsets. -/
theorem augmentation_stalk_injective (X : TopCat.{0}) (x : X) :
    Function.Injective ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} R) x).map
      (augmentation R X)) := by
  let P : TopCat.Presheaf (ModuleCat.{0} R) X :=
    (Functor.const (Opens X)ᵒᵖ).obj (ModuleCat.of R R)
  let C := presheaf R X 0
  intro s t hst
  obtain ⟨U, hxU, a, rfl⟩ := P.exists_germ_eq s
  obtain ⟨V, hxV, b, rfl⟩ := P.exists_germ_eq t
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply,
    TopCat.Presheaf.stalkFunctor_map_germ_apply] at hst
  obtain ⟨W, hxW, iWU, iWV, heq⟩ := C.germ_eq x hxU hxV _ _ hst
  let σ := (TopCat.toSSetObj₀Equiv (X := (Opens.toTopCat X).obj W)).symm (⟨x, hxW⟩ : W)
  have hab : a = b := congrArg (fun c : C.obj (op W) => c σ) heq
  exact P.germ_ext W hxW iWU iWV hab

/-- Sheafification of the specified coefficient-one augmentation is monic. -/
theorem sheaf_augmentation_mono (X : TopCat.{0}) :
    Mono ((moduleSheafification R X).map (augmentation R X)) := by
  apply sheafification_mono_of_stalk_mono R X
  intro x
  exact (ModuleCat.mono_iff_injective _).mpr (augmentation_stalk_injective R X x)

/-- The actual augmentation from the canonical constant module sheaf. -/
def sheafAugmentation (X : TopCat.{0}) :
    Submission.Lib.HS304TestTopology.constantModuleSheaf R (ModuleCat.of R R) X ⟶
      (sheafComplex R X).X 0 :=
  (moduleSheafification R X).map (augmentation R X)

theorem sheafAugmentation_mono (X : TopCat.{0}) : Mono (sheafAugmentation R X) :=
  sheaf_augmentation_mono R X

/-- The actual constant-presheaf augmentation is exact at degree zero on stalks. -/
theorem stalk_augmented_exact (X : TopCat.{0})
    (hX : Submission.Lib.HS304TestTopology.HasContractibleOpenBasis X) (x : X) :
    ((augmentedComplex R X).map
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} R) x)).Exact := by
  apply presheaf_stalk_exact_of_locally_exact R X _ _ x
  intro y U hyU
  obtain ⟨V, hVo, hyV, hVU, hVc⟩ := hX y U U.isOpen hyU
  let V' : Opens X := ⟨V, hVo⟩
  refine ⟨V', hyV, hVU, ?_⟩
  letI : ContractibleSpace ((Opens.toTopCat X).obj V') := hVc
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro c hc
  change AlgebraicTopology.AlternatingCofaceMapComplex.objD
    (cosimplicialCochains R (TopCat.toSSet.obj ((Opens.toTopCat X).obj V'))) 0 c = 0 at hc
  obtain ⟨r, hr⟩ := zero_cocycle_constant R
    (TopCat.toSSet.obj ((Opens.toTopCat X).obj V')) c
    ((differential_eq_objD R _ c).trans hc)
  exact ⟨r, hr.symm⟩

/-- The canonical constant sheaf is the degree-zero kernel of the
sheafified singular-cochain differential. -/
theorem sheaf_augmented_exact (X : TopCat.{0})
    (hX : Submission.Lib.HS304TestTopology.HasContractibleOpenBasis X) :
    ((augmentedComplex R X).map (moduleSheafification R X)).Exact :=
  sheafification_exact_of_stalk_exact R X _ (stalk_augmented_exact R X hX)

end

end SingularCochainSheaf

end Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028
