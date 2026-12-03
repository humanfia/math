-- Adapted from: here:o004
import Submission.Lib.HS304SheafCharacters.CharacterDecomposition
import Submission.Lib.HS304SheafCharacters.ModuleSheafColimits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.Topology.Sheaves.Abelian

/-!
# Character eigensheaves and their stalks

Sheaf eigenspaces are kernels. Taking stalks preserves their defining
kernel and the scalar action. Consequently a stalkwise locally periodic
operator has the algebraic character decomposition from Lemma 6.1.
-/

namespace Submission.Lib.HS304SheafCharacters

open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped DirectSum

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {K : Type} [Field K] {X : TopCat.{0}}

scoped instance modulePresheaf_linear : CategoryTheory.Linear K (TopCat.Presheaf (ModuleCat.{0} K) X) :=
  inferInstanceAs (CategoryTheory.Linear K ((Opens X)ᵒᵖ ⥤ ModuleCat.{0} K))

scoped instance moduleSheaf_linear : CategoryTheory.Linear K (TopCat.Sheaf (ModuleCat.{0} K) X) :=
  inferInstanceAs (CategoryTheory.Linear K
    (CategoryTheory.Sheaf (Opens.grothendieckTopology X) (ModuleCat.{0} K)))

scoped instance moduleSheafForget_linear :
    Functor.Linear K (TopCat.Sheaf.forget (ModuleCat.{0} K) X) :=
  inferInstanceAs (Functor.Linear K
    (sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{0} K)))

/-- Taking stalks of presheaves of modules is linear over the coefficient field. -/
scoped instance presheafStalkFunctor_linear (x : X) :
    Functor.Linear K (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} K) x) where
  map_smul {F G} f r := by
    apply TopCat.Presheaf.stalk_hom_ext F
    intro U hx
    ext s
    change (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} K) x).map (r • f)
        (F.germ U x hx s) =
      r • ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} K) x).map f (F.germ U x hx s))
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply,
      TopCat.Presheaf.stalkFunctor_map_germ_apply]
    change G.germ U x hx (r • f.app (op U) s) = r • G.germ U x hx (f.app (op U) s)
    exact map_smul _ r _

/-- The stalk functor on sheaves, with its module-valued codomain. -/
abbrev sheafStalk (x : X) : TopCat.Sheaf (ModuleCat.{0} K) X ⥤ ModuleCat.{0} K :=
  TopCat.Sheaf.forget (ModuleCat.{0} K) X ⋙ TopCat.Presheaf.stalkFunctor (ModuleCat.{0} K) x

scoped instance sheafStalk_linear (x : X) : Functor.Linear K (sheafStalk (K := K) x) := by
  infer_instance

variable (F : TopCat.Sheaf (ModuleCat.{0} K) X) (T : F ⟶ F)

/-- The eigensheaf for a scalar is the kernel of `T - a`. -/
def eigenSheaf (a : K) : TopCat.Sheaf (ModuleCat.{0} K) X := kernel (T - a • 𝟙 F)

/-- Its canonical inclusion into the original sheaf. -/
def eigenSheafι (a : K) : eigenSheaf F T a ⟶ F := kernel.ι (T - a • 𝟙 F)

/-- The induced linear endomorphism of a stalk. -/
abbrev stalkEnd (x : X) : Module.End K ((sheafStalk x).obj F) :=
  ((sheafStalk x).map T).hom

/-- The defining endomorphism for the eigensheaf is unchanged on taking a stalk. -/
theorem sheafStalk_map_sub_smul (x : X) (a : K) :
    (sheafStalk x).map (T - a • 𝟙 F) =
      ModuleCat.ofHom (stalkEnd F T x - a • LinearMap.id) := by
  simp only [Functor.map_sub, Functor.map_smul]
  rw [(sheafStalk x).map_id]
  rfl

theorem stalkKernel_eq_eigenspace (x : X) (a : K) :
    ((sheafStalk x).map (T - a • 𝟙 F)).hom.ker = (stalkEnd F T x).eigenspace a := by
  rw [sheafStalk_map_sub_smul F T x a, Module.End.eigenspace_def]
  rfl

/-- The stalk of an eigensheaf is the corresponding eigenspace of the stalk. -/
def eigenSheafStalkIso (x : X) (a : K) :
    (sheafStalk x).obj (eigenSheaf F T a) ≅
      ModuleCat.of K ((stalkEnd F T x).eigenspace a) :=
  PreservesKernel.iso (sheafStalk x) (T - a • 𝟙 F) ≪≫
    ModuleCat.kernelIsoKer ((sheafStalk x).map (T - a • 𝟙 F)) ≪≫
    (LinearEquiv.ofEq _ _ (stalkKernel_eq_eigenspace F T x a)).toModuleIso

@[reassoc (attr := simp)]
theorem eigenSheafStalkIso_inv_ι (x : X) (a : K) :
    (eigenSheafStalkIso F T x a).inv ≫ (sheafStalk x).map (eigenSheafι F T a) =
      ModuleCat.ofHom ((stalkEnd F T x).eigenspace a).subtype := by
  simp only [eigenSheafStalkIso, Iso.trans_inv, Category.assoc, eigenSheafι,
    PreservesKernel.iso_inv_ι, ModuleCat.kernelIsoKer_inv_kernel_ι]
  ext s
  rfl

@[reassoc (attr := simp)]
theorem eigenSheafStalkIso_hom_subtype (x : X) (a : K) :
    (eigenSheafStalkIso F T x a).hom ≫
      ModuleCat.ofHom ((stalkEnd F T x).eigenspace a).subtype =
      (sheafStalk x).map (eigenSheafι F T a) := by
  rw [← eigenSheafStalkIso_inv_ι F T x a, Iso.hom_inv_id_assoc]

/-- Sum the canonical eigensheaf inclusions, over all roots of `p`-power order. -/
def characterCoproductMap (p : ℕ) :
    (∐ fun a : PowerRoot K p => eigenSheaf F T a.1) ⟶ F :=
  Sigma.desc (fun a => eigenSheafι F T a.1)

variable [DecidableEq K] [IsAlgClosed K] [CharZero K]

/-- At a locally periodic stalk, the character coproduct has the stalk of `F` as its sum. -/
def characterCoproductStalkIso (p : ℕ) (hp : 0 < p) (x : X)
    (hT : ∀ v : (sheafStalk x).obj F,
      ∃ k : ℕ, (stalkEnd F T x ^ (p ^ k)) v = v) :
    (sheafStalk x).obj (∐ fun a : PowerRoot K p => eigenSheaf F T a.1) ≅
      (sheafStalk x).obj F :=
  PreservesCoproduct.iso (sheafStalk x) (fun a : PowerRoot K p => eigenSheaf F T a.1) ≪≫
    Sigma.mapIso (fun a : PowerRoot K p => eigenSheafStalkIso F T x a.1) ≪≫
    ModuleCat.coprodIsoDirectSum
      (fun a : PowerRoot K p => ModuleCat.of K ((stalkEnd F T x).eigenspace a.1)) ≪≫
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap _)
      (powerRoot_coeLinearMap_bijective p hp (stalkEnd F T x) hT)).toModuleIso

theorem characterCoproductStalkIso_hom (p : ℕ) (hp : 0 < p) (x : X)
    (hT : ∀ v : (sheafStalk x).obj F,
      ∃ k : ℕ, (stalkEnd F T x ^ (p ^ k)) v = v) :
    (characterCoproductStalkIso F T p hp x hT).hom =
      (sheafStalk x).map (characterCoproductMap F T p) := by
  let Q := fun a : PowerRoot K p => eigenSheaf F T a.1
  let E := fun a : PowerRoot K p => (stalkEnd F T x).eigenspace a.1
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap E)
    (powerRoot_coeLinearMap_bijective p hp (stalkEnd F T x) hT)
  have he (a : PowerRoot K p) :
      ModuleCat.ofHom (DirectSum.lof K (PowerRoot K p) (fun a => ↥(E a)) a) ≫ e.toModuleIso.hom =
        ModuleCat.ofHom (E a).subtype := by
    ext v
    exact DirectSum.coeLinearMap_lof E a v
  have hι (a : PowerRoot K p) :
      Sigma.ι (fun a => ModuleCat.of K ↥(E a)) a ≫
        (ModuleCat.coprodIsoDirectSum (fun a => ModuleCat.of K ↥(E a))).hom ≫
          e.toModuleIso.hom = ModuleCat.ofHom (E a).subtype := by
    rw [← Category.assoc, ModuleCat.ι_coprodIsoDirectSum_hom]
    exact he a
  apply (cancel_epi (PreservesCoproduct.iso (sheafStalk x) Q).inv).mp
  dsimp only [Q]
  simp only [characterCoproductStalkIso, Iso.trans_hom, Iso.inv_hom_id_assoc]
  apply Sigma.hom_ext
  intro a
  rw [PreservesCoproduct.inv_hom]
  simp only [Sigma.ι_mapIso_hom_assoc, ι_comp_sigmaComparison_assoc,
    ← Functor.map_comp, characterCoproductMap, Sigma.ι_comp_desc]
  change (eigenSheafStalkIso F T x a.1).hom ≫
      (Sigma.ι (fun b : PowerRoot K p => ModuleCat.of K ↥(E b)) a ≫
        (ModuleCat.coprodIsoDirectSum (fun b => ModuleCat.of K ↥(E b))).hom ≫
          e.toModuleIso.hom) = (sheafStalk x).map (eigenSheafι F T a.1)
  rw [hι, eigenSheafStalkIso_hom_subtype]

/-- Lemma 6.1's algebraic sheaf coproduct assertion, from its stalk periodicity.
No sectionwise finiteness or dimension bound on the base is assumed. -/
theorem characterCoproductMap_isIso (p : ℕ) (hp : 0 < p)
    (hT : ∀ (x : X) (v : (sheafStalk x).obj F),
      ∃ k : ℕ, (stalkEnd F T x ^ (p ^ k)) v = v) :
    IsIso (characterCoproductMap F T p) := by
  have : ∀ x : X, IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} K) x).map
      (characterCoproductMap F T p).hom) := by
    intro x
    change IsIso ((sheafStalk x).map (characterCoproductMap F T p))
    rw [← characterCoproductStalkIso_hom F T p hp x (hT x)]
    infer_instance
  exact TopCat.Presheaf.isIso_of_stalkFunctor_map_iso _

/-- The canonical coproduct identification for a stalkwise locally periodic sheaf. -/
def characterCoproductIso (p : ℕ) (hp : 0 < p)
    (hT : ∀ (x : X) (v : (sheafStalk x).obj F),
      ∃ k : ℕ, (stalkEnd F T x ^ (p ^ k)) v = v) :
    (∐ fun a : PowerRoot K p => eigenSheaf F T a.1) ≅ F := by
  letI := characterCoproductMap_isIso F T p hp hT
  exact asIso (characterCoproductMap F T p)

end

end Submission.Lib.HS304SheafCharacters
