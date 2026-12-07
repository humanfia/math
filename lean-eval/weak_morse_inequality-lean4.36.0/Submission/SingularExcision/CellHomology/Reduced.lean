import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.Topology.Category.TopPair
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ExactSequenceFour
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
import Submission.SingularExcision.Definitions

/-!
# Relative singular homology

This file develops the short exact sequence associated to an inclusion of spaces and its
connecting morphism in singular homology. It also proves the vanishing and morphism properties
needed for contractible spaces.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Simplicial
open scoped Simplicial

universe w v u

namespace Submission.SingularExcision
namespace CellHomology

/-! ## Relative chain complexes and the connecting homomorphism -/

lemma singularChainComplex_map_mono (R : Type u) [Ring R] {X Y : TopCat.{u}}
    (f : X ⟶ Y) (hf : Function.Injective f) :
    Mono ((singularChainComplex R).map f) := by
  apply HomologicalComplex.mono_of_mono_f
  intro n
  rw [ModuleCat.mono_iff_injective]
  exact singularChainComplex_map_injective R f hf n

/-- The short complex `C(A) ⟶ C(X) ⟶ C(X,A)` associated to an inclusion of spaces. -/
def singularChainComplexPairShortComplex (R : Type u) [Ring R]
    {A X : TopCat.{u}} (f : A ⟶ X) :
    ShortComplex (ChainComplex (ModuleCat.{u} R) ℕ) :=
  ShortComplex.cokernelSequence ((singularChainComplex R).map f)

lemma singularChainComplexPairShortExact (R : Type u) [Ring R] {A X : TopCat.{u}}
    (f : A ⟶ X) (hf : Function.Injective f) :
    (singularChainComplexPairShortComplex R f).ShortExact := by
  refine ShortComplex.ShortExact.mk'
    (ShortComplex.cokernelSequence_exact ((singularChainComplex R).map f)) ?_ ?_
  · change Mono ((singularChainComplex R).map f)
    exact singularChainComplex_map_mono R f hf
  · change Epi (cokernel.π ((singularChainComplex R).map f))
    infer_instance

def singularHomologyConnectingHomomorphism (R : Type u) [Ring R]
    (n : ℕ) {A X : TopCat.{u}} (f : A ⟶ X) (hf : Function.Injective f) :
    (singularHomologyOfPair R (n + 1)).obj (Arrow.mk f) ⟶
      (singularHomology R n).obj A := by
  change (singularChainComplexPairShortComplex R f).X₃.homology (n + 1) ⟶
    (singularChainComplexPairShortComplex R f).X₁.homology n
  exact (singularChainComplexPairShortExact R f hf).δ (n + 1) n (by
    rw [ComplexShape.down_Rel])

lemma singularHomologyConnectingHomomorphism_isIso_of_isZero (R : Type u) [Ring R]
    (n : ℕ) {A X : TopCat.{u}} (f : A ⟶ X) (hf : Function.Injective f)
    (hX₁ : IsZero ((singularHomology R (n + 1)).obj X))
    (hX₀ : IsZero ((singularHomology R n).obj X)) :
    IsIso (singularHomologyConnectingHomomorphism R n f hf) := by
  change IsIso ((singularChainComplexPairShortExact R f hf).δ (n + 1) n
    (by rw [ComplexShape.down_Rel]))
  apply (singularChainComplexPairShortExact R f hf).isIso_δ
  · change IsZero ((singularHomology R (n + 1)).obj X)
    exact hX₁
  · change IsZero ((singularHomology R n).obj X)
    exact hX₀

lemma singularHomologyOfBaseToOfPair_isIso_of_isZero_of_mono
    (R : Type u) [Ring R] (n : ℕ) {A X : TopCat.{u}}
    (f : A ⟶ X) (hf : Function.Injective f)
    (hA : IsZero ((singularHomology R (n + 1)).obj A))
    (hmono : Mono ((singularHomology R n).map f)) :
    IsIso ((singularHomologyOfBaseToOfPair R (n + 1)).app (Arrow.mk f)) := by
  let S := singularChainComplexPairShortComplex R f
  let hS := singularChainComplexPairShortExact R f hf
  change IsIso (HomologicalComplex.homologyMap S.g (n + 1))
  have hij : (ComplexShape.down ℕ).Rel (n + 1) n := by
    rw [ComplexShape.down_Rel]
  have hmono' : Mono (HomologicalComplex.homologyMap S.f n) := by
    change Mono ((singularHomology R n).map f)
    exact hmono
  have hδ_zero : hS.δ (n + 1) n hij = 0 := by
    exact ((hS.homology_exact₁ (n + 1) n hij).mono_g_iff).1 hmono'
  have hmap_zero : HomologicalComplex.homologyMap S.f (n + 1) = 0 := by
    change (singularHomology R (n + 1)).map f = 0
    exact hA.eq_of_src _ _
  haveI : Mono (HomologicalComplex.homologyMap S.g (n + 1)) :=
    ((hS.homology_exact₂ (n + 1)).mono_g_iff).2 hmap_zero
  haveI : Epi (HomologicalComplex.homologyMap S.g (n + 1)) :=
    ((hS.homology_exact₃ (n + 1) n hij).epi_f_iff).2 hδ_zero
  apply isIso_of_mono_of_epi

/-! ## Contractible spaces -/

/-- Homotopic maps induce equal maps on the concrete module-valued singular homology functor. -/
lemma singularHomology_map_eq_of_homotopy (R : Type u) [Ring R] (n : ℕ)
    {X Y : TopCat.{u}} {f g : X ⟶ Y} (H : TopCat.Homotopy f g) :
    (singularHomology R n).map f = (singularHomology R n).map g := by
  change HomologicalComplex.homologyMap
      ((AlgebraicTopology.alternatingFaceMapComplex (ModuleCat R)).map
        (((SimplicialObject.whiskering (Type u) (ModuleCat R)).obj
          (ModuleCat.free R)).map (TopCat.toSSet.map f))) n =
    HomologicalComplex.homologyMap
      ((AlgebraicTopology.alternatingFaceMapComplex (ModuleCat R)).map
        (((SimplicialObject.whiskering (Type u) (ModuleCat R)).obj
          (ModuleCat.free R)).map (TopCat.toSSet.map g))) n
  exact (H.toSSet.toSimplicialObjectHomotopy.whiskerRight
    (ModuleCat.free R)).map_homology_eq n

/-- For a totally disconnected space, the concrete singular chain complex is the alternating
constant complex on the free module generated by its points. -/
def singularChainComplexIsoAlternatingConstOfTotallyDisconnectedSpace
    (R : Type u) [Ring R] (X : TopCat.{u}) [TotallyDisconnectedSpace X] :
    (singularChainComplex R).obj X ≅
      ChainComplex.alternatingConst.obj ((ModuleCat.free R).obj X) :=
  (AlgebraicTopology.alternatingFaceMapComplex (ModuleCat R)).mapIso
    (((SimplicialObject.whiskering (Type u) (ModuleCat R)).obj
      (ModuleCat.free R)).mapIso (TopCat.toSSetIsoConst X) ≪≫
      Functor.constComp _ _ _) ≪≫
    AlgebraicTopology.alternatingFaceMapComplexConst.app _

/-- Positive-dimensional singular homology vanishes on a totally disconnected space. -/
lemma isZero_singularHomology_of_totallyDisconnectedSpace
    (R : Type u) [Ring R] (X : TopCat.{u}) [TotallyDisconnectedSpace X]
    (n : ℕ) (hn : n ≠ 0) :
    IsZero ((singularHomology R n).obj X) := by
  change IsZero (((singularChainComplex R).obj X).homology n)
  exact (show ((singularChainComplex R).obj X).ExactAt n from by
    apply HomologicalComplex.ExactAt.of_iso
      (ChainComplex.alternatingConst_exactAt ((ModuleCat.free R).obj X) n hn)
      (singularChainComplexIsoAlternatingConstOfTotallyDisconnectedSpace R X).symm
    ).isZero_homology

/-- Positive-dimensional singular homology vanishes on a contractible space. -/
lemma isZero_singularHomology_of_contractibleSpace
    (R : Type u) [Ring R] (X : TopCat.{u}) (hX : ContractibleSpace X)
    (n : ℕ) (hn : n ≠ 0) :
    IsZero ((singularHomology R n).obj X) := by
  letI := hX
  obtain ⟨e⟩ := ContractibleSpace.hequiv X (ULift.{u} Unit)
  let P : TopCat.{u} := TopCat.of (ULift.{u} Unit)
  let p : X ⟶ P := TopCat.ofHom e.toFun
  let i : P ⟶ X := TopCat.ofHom e.invFun
  have Hpi : TopCat.Homotopy (p ≫ i) (𝟙 X) := by
    convert e.left_inv.some using 1 <;> first | rfl | (ext x; rfl)
  have Hip : TopCat.Homotopy (i ≫ p) (𝟙 P) := by
    convert e.right_inv.some using 1 <;> first | rfl | (ext x; rfl)
  have hpi :
      (singularHomology R n).map p ≫ (singularHomology R n).map i = 𝟙 _ := by
    calc
      _ = (singularHomology R n).map (p ≫ i) :=
        ((singularHomology R n).map_comp p i).symm
      _ = (singularHomology R n).map (𝟙 X) :=
        singularHomology_map_eq_of_homotopy R n Hpi
      _ = _ := (singularHomology R n).map_id X
  have hip :
      (singularHomology R n).map i ≫ (singularHomology R n).map p = 𝟙 _ := by
    calc
      _ = (singularHomology R n).map (i ≫ p) :=
        ((singularHomology R n).map_comp i p).symm
      _ = (singularHomology R n).map (𝟙 P) :=
        singularHomology_map_eq_of_homotopy R n Hip
      _ = _ := (singularHomology R n).map_id P
  exact ({ hom := (singularHomology R n).map p
           inv := (singularHomology R n).map i
           hom_inv_id := hpi
           inv_hom_id := hip } :
    (singularHomology R n).obj X ≅
      (singularHomology R n).obj P).isZero_iff.mpr
        (isZero_singularHomology_of_totallyDisconnectedSpace R P n hn)

/-- Every map out of a contractible space induces a split monomorphism on singular homology. -/
lemma singularHomology_map_mono_of_contractibleSpace
    (R : Type u) [Ring R] (n : ℕ) {A X : TopCat.{u}}
    (f : A ⟶ X) (hA : ContractibleSpace A) :
    Mono ((singularHomology R n).map f) := by
  letI := hA
  obtain ⟨a, ha⟩ := id_nullhomotopic A
  let r : X ⟶ A := TopCat.ofHom (ContinuousMap.const X a)
  have H : TopCat.Homotopy (f ≫ r) (𝟙 A) := by
    convert ha.symm.some using 1 <;> first | rfl | (ext x; rfl)
  have hfr :
      (singularHomology R n).map f ≫ (singularHomology R n).map r = 𝟙 _ := by
    calc
      _ = (singularHomology R n).map (f ≫ r) :=
        ((singularHomology R n).map_comp f r).symm
      _ = (singularHomology R n).map (𝟙 A) :=
        singularHomology_map_eq_of_homotopy R n H
      _ = _ := (singularHomology R n).map_id A
  letI : IsSplitMono ((singularHomology R n).map f) :=
    IsSplitMono.mk' ⟨(singularHomology R n).map r, hfr⟩
  infer_instance

/-- The map from absolute to relative homology is an isomorphism in positive degrees when the
subspace is contractible. -/
lemma singularHomologyOfBaseToOfPair_isIso_of_contractibleSpace
    (R : Type u) [CommRing R] [Nontrivial R] (A X : TopCat.{u})
    (f : A ⟶ X) (hf : Function.Injective f)
    (hA : ContractibleSpace A) (n : ℕ) (hn : n > 0) :
    IsIso ((singularHomologyOfBaseToOfPair R n).app (Arrow.mk f)) := by
  have hn' : n - 1 + 1 = n := Nat.sub_add_cancel hn
  rw [← hn']
  apply singularHomologyOfBaseToOfPair_isIso_of_isZero_of_mono
    R (n - 1) f hf
  · rw [hn']
    exact isZero_singularHomology_of_contractibleSpace
      R A hA n (Nat.ne_of_gt hn)
  · exact singularHomology_map_mono_of_contractibleSpace R (n - 1) f hA

/-- The connecting homomorphism is an isomorphism in positive degrees when the ambient space is
contractible. -/
lemma singularHomologyConnectingHomomorphism_isIso_of_contractibleSpace
    (R : Type u) [CommRing R] (A X : TopCat.{u})
    (f : A ⟶ X) (hf : Function.Injective f)
    (hX : ContractibleSpace X) (n : ℕ) (hn : n > 0) :
    IsIso (singularHomologyConnectingHomomorphism R n f hf) := by
  apply singularHomologyConnectingHomomorphism_isIso_of_isZero R n f hf
  · exact isZero_singularHomology_of_contractibleSpace
      R X hX (n + 1) (Nat.succ_ne_zero n)
  · exact isZero_singularHomology_of_contractibleSpace
      R X hX n (Nat.ne_of_gt hn)

end CellHomology
end Submission.SingularExcision
