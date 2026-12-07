-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Homology/Algebra/AugmentHomology.lean, DifferentialGeometry/Topology/Homology/Relative/Reduced.lean, DifferentialGeometry/Topology/Homology/Relative/ReducedMap.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Homology.Algebra.Augment
import Submission.DG.Topology.Homology.Relative.Map
import Submission.DG.Topology.Homology.Reduced

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Homology/Algebra/AugmentHomology.lean ======
section


set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace DifferentialGeometry.HomologicalComplex
variable {C : Type*} [Category* C] [Abelian C]
  {ι : Type*} {c : ComplexShape ι} {K L : HomologicalComplex C c}
  (f : K ⟶ L) (i j k : ι) (hi : c.prev j = i) (hk : c.next j = k)
private theorem homologyIsoSc'_naturality :
    _root_.HomologicalComplex.homologyMap f j ≫ (L.homologyIsoSc' i j k hi hk).hom =
      (K.homologyIsoSc' i j k hi hk).hom ≫
        ShortComplex.homologyMap ((_root_.HomologicalComplex.shortComplexFunctor' C c i j k).map f) := by
  subst i k
  simp only [_root_.HomologicalComplex.homologyIsoSc'_eq_refl, Iso.refl_hom]
  change _root_.HomologicalComplex.homologyMap f j ≫ 𝟙 (L.homology j) =
    𝟙 (K.homology j) ≫ _root_.HomologicalComplex.homologyMap f j
  simp only [Category.comp_id,Category.id_comp]

end DifferentialGeometry.HomologicalComplex

namespace DifferentialGeometry.ChainComplex
variable {C : Type*} [Category* C] [Abelian C]
  {K L : ChainComplex C ℕ} {A B : C}
  {ε : K.X 0 ⟶ A} {η : L.X 0 ⟶ B}
  (hε : K.d 1 0 ≫ ε = 0) (hη : L.d 1 0 ≫ η = 0)
private def augmentPositiveShortComplexIso (n : ℕ) :
    (K.augment ε hε).sc' (n + 3) (n + 2) (n + 1) ≅ K.sc' (n + 2) (n + 1) n :=
  ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by change 𝟙 _ ≫ K.d _ _ = K.d _ _ ≫ 𝟙 _; simp)
    (by change 𝟙 _ ≫ K.d _ _ = K.d _ _ ≫ 𝟙 _; simp)


def augmentHomologySuccIso (n : ℕ) :
    (K.augment ε hε).homology (n + 2) ≅ K.homology (n + 1) :=
  (K.augment ε hε).homologyIsoSc' (n + 3) (n + 2) (n + 1) (by simp) (by simp) ≪≫
    ShortComplex.homologyMapIso (augmentPositiveShortComplexIso hε n) ≪≫
      (K.homologyIsoSc' (n + 2) (n + 1) n (by simp) (by simp)).symm

private theorem augmentPositiveShortComplexIso_naturality (f : K ⟶ L) (a : A ⟶ B)
    (w : f.f 0 ≫ η = ε ≫ a) (n : ℕ) :
    ((_root_.HomologicalComplex.shortComplexFunctor' C (ComplexShape.down ℕ)
      (n + 3) (n + 2) (n + 1)).map (augmentMap hε hη f a w)) ≫
      (augmentPositiveShortComplexIso hη n).hom =
    (augmentPositiveShortComplexIso hε n).hom ≫
      ((_root_.HomologicalComplex.shortComplexFunctor' C (ComplexShape.down ℕ)
        (n + 2) (n + 1) n).map f) := by
  ext
  · change f.f (n + 2) ≫ 𝟙 _ = 𝟙 _ ≫ f.f (n + 2); simp
  · change f.f (n + 1) ≫ 𝟙 _ = 𝟙 _ ≫ f.f (n + 1); simp
  · change f.f n ≫ 𝟙 _ = 𝟙 _ ≫ f.f n; simp


@[reassoc]
theorem augmentHomologySuccIso_naturality (f : K ⟶ L) (a : A ⟶ B)
    (w : f.f 0 ≫ η = ε ≫ a) (n : ℕ) :
    _root_.HomologicalComplex.homologyMap (augmentMap hε hη f a w) (n + 2) ≫
      (augmentHomologySuccIso hη n).hom =
    (augmentHomologySuccIso hε n).hom ≫ _root_.HomologicalComplex.homologyMap f (n + 1) := by
  have hshort := congrArg (fun g => (ShortComplex.homologyMap g :
    ((K.augment ε hε).sc' (n + 3) (n + 2) (n + 1)).homology ⟶
      (L.sc' (n + 2) (n + 1) n).homology))
    (augmentPositiveShortComplexIso_naturality hε hη f a w n)
  simp only [ShortComplex.homologyMap_comp] at hshort
  have hinv : (K.homologyIsoSc' (n + 2) (n + 1) n (by simp) (by simp)).inv ≫
      _root_.HomologicalComplex.homologyMap f (n + 1) =
    ShortComplex.homologyMap ((_root_.HomologicalComplex.shortComplexFunctor' C (ComplexShape.down ℕ)
      (n + 2) (n + 1) n).map f) ≫
      (L.homologyIsoSc' (n + 2) (n + 1) n (by simp) (by simp)).inv := by
    apply (cancel_epi (K.homologyIsoSc' (n + 2) (n + 1) n (by simp) (by simp)).hom).mp
    rw [Iso.hom_inv_id_assoc, ← Category.assoc,
      ← DifferentialGeometry.HomologicalComplex.homologyIsoSc'_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  dsimp only [augmentHomologySuccIso, Iso.trans_hom, Iso.symm_hom]
  simp only [ShortComplex.homologyMapIso_hom]
  rw [← Category.assoc, DifferentialGeometry.HomologicalComplex.homologyIsoSc'_naturality]
  simp only [Category.assoc]
  rw [← Category.assoc (ShortComplex.homologyMap _), hshort]
  simp only [Category.assoc]
  rw [← hinv]
end DifferentialGeometry.ChainComplex
end
end
-- ====== end DifferentialGeometry/Topology/Homology/Algebra/AugmentHomology.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/Relative/Reduced.lean ======
section


set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped ZeroObject
noncomputable section
universe u
namespace DifferentialGeometry.Homology
variable (X : TopCat.{u}) (s : Set X) {k : Type u} [Ring k] (R : ModuleCat.{u} k)


def augmentedRelativeChainComplex : ChainComplex (ModuleCat.{u} k) ℕ :=
  (relativeChainComplex X s R).augment (0 : (relativeChainComplex X s R).X 0 ⟶ 0) (by simp)


def augmentedRelativeProjection :
    augmentedSingularChainComplex R X ⟶ augmentedRelativeChainComplex X s R :=
  DifferentialGeometry.ChainComplex.augmentMap (d_singularAugmentation R X) (by simp)
    (relativeProjection X s R) (0 : R ⟶ 0) (by simp)


@[simp]
theorem augmentedRelativeProjection_f_zero :
    (augmentedRelativeProjection X s R).f 0 = (0 : R ⟶ 0) := rfl


@[simp]
theorem augmentedRelativeProjection_f_succ (n : ℕ) :
    (augmentedRelativeProjection X s R).f (n + 1) = (relativeProjection X s R).f n := rfl


abbrev augmentedRelativeShortComplex : ShortComplex (ChainComplex (ModuleCat.{u} k) ℕ) :=
  ShortComplex.mk
    (augmentedSingularChainMap R
      (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(s, X))))
    (augmentedRelativeProjection X s R) (by
      apply HomologicalComplex.Hom.ext
      funext n
      cases n with
      | zero => change 𝟙 R ≫ (0 : R ⟶ 0) = 0; simp
      | succ n =>
        exact congrArg (fun f => f.f n) (relativeInclusion_projection X s R))


theorem augmentedRelativeShortExact : (augmentedRelativeShortComplex X s R).ShortExact := by
  rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
  intro n
  cases n with
  | zero =>
    have hmono : Mono (𝟙 R) := inferInstance
    have hepi : Epi (0 : R ⟶ 0) := inferInstance
    refine { exact := ?_, mono_f := hmono, epi_g := hepi }
    apply (ShortComplex.exact_iff_epi _ (by rfl)).mpr
    change Epi (𝟙 R)
    infer_instance
  | succ n =>
    exact (HomologicalComplex.shortExact_iff_degreewise_shortExact _).mp
      (relativeShortExact X s R) n

private def relativePositiveShortComplexIso (n : ℕ) :
    (augmentedRelativeChainComplex X s R).sc' (n + 3) (n + 2) (n + 1) ≅
      (relativeChainComplex X s R).sc' (n + 2) (n + 1) n :=
  ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by change 𝟙 _ ≫ (relativeChainComplex X s R).d _ _ =
      (relativeChainComplex X s R).d _ _ ≫ 𝟙 _; simp)
    (by change 𝟙 _ ≫ (relativeChainComplex X s R).d _ _ =
      (relativeChainComplex X s R).d _ _ ≫ 𝟙 _; simp)


def augmentedRelativeHomologySuccIso (n : ℕ) :
    (augmentedRelativeChainComplex X s R).homology (n + 2) ≅
      relativeHomology X s R (n + 1) :=
  (augmentedRelativeChainComplex X s R).homologyIsoSc' (n + 3) (n + 2) (n + 1)
    (by simp) (by simp) ≪≫
    ShortComplex.homologyMapIso (relativePositiveShortComplexIso X s R n) ≪≫
      ((relativeChainComplex X s R).homologyIsoSc' (n + 2) (n + 1) n
        (by simp) (by simp)).symm

def relativeReducedConnectingIso [ContractibleSpace X] (n : ℕ) :
    relativeHomology X s R (n + 1) ≅ reducedSingularHomology R (TopCat.of s) n :=
  (augmentedRelativeHomologySuccIso X s R n).symm ≪≫
    (augmentedRelativeShortExact X s R).δIso (n + 2) (n + 1) rfl
      (isZero_reducedSingularHomology_of_contractible R X (n + 1))
      (isZero_reducedSingularHomology_of_contractible R X n)

@[reassoc (attr := simp)]
theorem augmentedRelativeHomologySuccIso_connecting [ContractibleSpace X] (n : ℕ) :
    (augmentedRelativeHomologySuccIso X s R n).hom ≫
      (relativeReducedConnectingIso X s R n).hom =
        (augmentedRelativeShortExact X s R).δ (n + 2) (n + 1) rfl := by
  change _ ≫ (_ ≫ _) = _
  erw [Iso.hom_inv_id_assoc]
  rfl

end DifferentialGeometry.Homology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/Relative/Reduced.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/Relative/ReducedMap.lean ======
section


set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped ZeroObject
namespace DifferentialGeometry.Homology
universe u
variable {X Y : TopCat.{u}} {s : Set X} {t : Set Y}
  {k : Type u} [Ring k] (R : ModuleCat.{u} k)

def augmentedRelativeChainMap (f : X ⟶ Y) (hf : Set.MapsTo f s t) :
    augmentedRelativeChainComplex X s R ⟶ augmentedRelativeChainComplex Y t R :=
  DifferentialGeometry.ChainComplex.augmentMap (by simp) (by simp) (relativeChainMap R f hf)
    (0 : (0 : ModuleCat.{u} k) ⟶ 0) (by simp)


def augmentedRelativeShortComplexMap (f : X ⟶ Y) (hf : Set.MapsTo f s t) :
    augmentedRelativeShortComplex X s R ⟶ augmentedRelativeShortComplex Y t R where
  τ₁ := augmentedSingularChainMap R (relativeSubspaceMap f hf)
  τ₂ := augmentedSingularChainMap R f
  τ₃ := augmentedRelativeChainMap R f hf
  comm₁₂ := by
    apply _root_.HomologicalComplex.Hom.ext
    funext n
    cases n with
    | zero => change 𝟙 R ≫ 𝟙 R = 𝟙 R ≫ 𝟙 R; rfl
    | succ n => exact congrArg (fun g => g.f n) (relativeInclusion_naturality R f hf).symm
  comm₂₃ := by
    apply _root_.HomologicalComplex.Hom.ext
    funext n
    cases n with
    | zero => change 𝟙 R ≫ (0 : R ⟶ 0) = (0 : R ⟶ 0) ≫ 0; simp
    | succ n => exact congrArg (fun g => g.f n) (relativeProjection_chainMap R f hf).symm


@[reassoc]
theorem augmentedRelativeHomologySuccIso_naturality (f : X ⟶ Y) (hf : Set.MapsTo f s t)
    (n : ℕ) :
    _root_.HomologicalComplex.homologyMap (augmentedRelativeChainMap R f hf) (n + 2) ≫
      (augmentedRelativeHomologySuccIso Y t R n).hom =
    (augmentedRelativeHomologySuccIso X s R n).hom ≫ relativeHomologyMap R f hf (n + 1) :=
  DifferentialGeometry.ChainComplex.augmentHomologySuccIso_naturality (by simp) (by simp)
    (relativeChainMap R f hf) (0 : (0 : ModuleCat.{u} k) ⟶ 0) (by simp) n


@[reassoc]
theorem relativeReducedConnectingIso_naturality [ContractibleSpace X] [ContractibleSpace Y]
    (f : X ⟶ Y) (hf : Set.MapsTo f s t) (n : ℕ) :
    (relativeReducedConnectingIso X s R n).hom ≫
      reducedSingularHomologyMap R (relativeSubspaceMap f hf) n =
    relativeHomologyMap R f hf (n + 1) ≫ (relativeReducedConnectingIso Y t R n).hom := by
  apply (cancel_epi (augmentedRelativeHomologySuccIso X s R n).hom).mp
  rw [augmentedRelativeHomologySuccIso_connecting_assoc,
    ← augmentedRelativeHomologySuccIso_naturality_assoc,
    augmentedRelativeHomologySuccIso_connecting]
  exact _root_.HomologicalComplex.HomologySequence.δ_naturality
    (augmentedRelativeShortComplexMap R f hf)
    (augmentedRelativeShortExact X s R) (augmentedRelativeShortExact Y t R) (n + 2) (n + 1) rfl
end DifferentialGeometry.Homology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/Relative/ReducedMap.lean ======
