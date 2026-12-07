-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Homology/Subdivision/EventualSmallness.lean, DifferentialGeometry/Topology/Homology/Subdivision/SingularSupport.lean, DifferentialGeometry/Topology/Homology/Algebra/LocallyNilpotent.lean, DifferentialGeometry/Topology/Homology/Algebra/CokernelHomotopy.lean, DifferentialGeometry/Topology/Homology/Algebra/EventualImage.lean, DifferentialGeometry/Topology/Homology/SmallChains/QuasiIso.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.LinearAlgebra.Quotient.Defs
import Submission.DG.Topology.Homology.Subdivision.SimplexSmallness
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomologySequenceLemmas

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Homology/Subdivision/EventualSmallness.lean ======
section


set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Simplicial

universe u v

namespace DifferentialGeometry.Homology

variable {k : Type u} [Ring k] (R : ModuleCat.{u} k)
  (X : TopCat.{u}) {ι : Type v} (U : ι → Set X)

local notation "K" => _root_.SSet.chainComplex (TopCat.toSSet.obj X) R

private def eventuallySmallChainSubmodule (n : ℕ) : Submodule k ((K).X n) where
  carrier := {c | ∃ N : ℕ, ∀ m ≥ N,
    (End.of (singularSubdivision R X) ^ m).asHom.f n c ∈
      LinearMap.range ((smallChainMap X U R).f n).hom}
  zero_mem' := ⟨0, fun _ _ ↦ by rw [map_zero]; exact Submodule.zero_mem _⟩
  add_mem' := by
    rintro c d ⟨N, hN⟩ ⟨M, hM⟩
    refine ⟨max N M, fun m hm ↦ ?_⟩
    rw [map_add]
    exact Submodule.add_mem _ (hN m ((le_max_left _ _).trans hm))
      (hM m ((le_max_right _ _).trans hm))
  smul_mem' := by
    rintro a c ⟨N, hN⟩
    refine ⟨N, fun m hm ↦ ?_⟩
    rw [map_smul]
    exact Submodule.smul_mem _ a (hN m hm)

private theorem singularChain_submodule_eq_top {n : ℕ} (P : Submodule k ((K).X n))
    (hP : ∀ (σ : TopCat.toSSet.obj X _⦋n⦌) (r : R),
      (TopCat.toSSet.obj X).ιChainComplex (R := R) σ r ∈ P) : P = ⊤ := by
  let q : (K).X n ⟶ ModuleCat.of k (((K).X n) ⧸ P) := ModuleCat.ofHom P.mkQ
  have hq : q = 0 := by
    apply SSet.chainComplex_hom_ext
    intro σ
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change P.mkQ ((TopCat.toSSet.obj X).ιChainComplex (R := R) σ r) = 0
    exact (Submodule.Quotient.mk_eq_zero P).mpr (hP σ r)
  apply top_unique
  intro c _
  have hc := congrArg (fun f ↦ ModuleCat.Hom.hom f c) hq
  exact (Submodule.Quotient.mk_eq_zero P).mp hc

theorem exists_eventually_small_subdivision_power
    (hopen : ∀ i, IsOpen (U i)) (hcover : ∀ x : X, ∃ i, x ∈ U i)
    (n : ℕ) (c : (K).X n) :
    ∃ N : ℕ, ∀ m ≥ N,
      (End.of (singularSubdivision R X) ^ m).asHom.f n c ∈
        LinearMap.range ((smallChainMap X U R).f n).hom := by
  have htop : eventuallySmallChainSubmodule R X U n = ⊤ := by
    apply singularChain_submodule_eq_top
    intro σ r
    obtain ⟨N, hN⟩ := exists_small_subdivision_power_generator R X U hopen hcover σ
    exact ⟨N, fun m hm ↦ hN m hm r⟩
  have hc : c ∈ eventuallySmallChainSubmodule R X U n := by rw [htop]; trivial
  exact hc

theorem exists_small_subdivision_power
    (hopen : ∀ i, IsOpen (U i)) (hcover : ∀ x : X, ∃ i, x ∈ U i)
    (n : ℕ) (c : (K).X n) :
    ∃ N : ℕ, (End.of (singularSubdivision R X) ^ N).asHom.f n c ∈
      LinearMap.range ((smallChainMap X U R).f n).hom := by
  obtain ⟨N, hN⟩ := exists_eventually_small_subdivision_power R X U hopen hcover n c
  exact ⟨N, hN N le_rfl⟩

end DifferentialGeometry.Homology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/Subdivision/EventualSmallness.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/Subdivision/SingularSupport.lean ======
section


set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Simplicial

universe u v

namespace DifferentialGeometry.Homology

variable (X : TopCat.{u}) {ι : Type v} (U : ι → Set X)

local notation "A" => smallSingularSimplices X U


def smallSingularSimplexPushforward {n : ℕ} (σ : (A : SSet) _⦋n⦌) :
    TopCat.toSSet.obj (SimplexCategory.toTop.obj ⦋n⦌) ⟶ (A : SSet) :=
  SSet.Subcomplex.lift (TopCat.toSSet.map (singularSimplexMap X σ.val)) (by
    intro m τ hτ
    obtain ⟨ρ, rfl⟩ := hτ
    obtain ⟨i, hi⟩ := σ.property
    refine ⟨i, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hi ⟨((SimplexCategory.toTop.obj ⦋n⦌).toSSetObjEquiv m ρ z).down, rfl⟩)


@[reassoc (attr := simp)]
theorem smallSingularSimplexPushforward_ι {n : ℕ} (σ : (A : SSet) _⦋n⦌) :
    smallSingularSimplexPushforward X U σ ≫ (A).ι =
      TopCat.toSSet.map (singularSimplexMap X σ.val) := rfl

variable {k : Type u} [Ring k] (R : ModuleCat.{u} k)

local notation "KA" => _root_.SSet.chainComplex (A : SSet) R
local notation "K" => _root_.SSet.chainComplex (TopCat.toSSet.obj X) R
local notation "I" => _root_.SSet.chainComplexMap (SSet.Subcomplex.ι (A)) R

private theorem smallPushforward_inclusion {n : ℕ} (σ : (A : SSet) _⦋n⦌) :
    SSet.chainComplexMap (smallSingularSimplexPushforward X U σ) R ≫ (I) =
      SSet.chainComplexMap (TopCat.toSSet.map (singularSimplexMap X σ.val)) R := by
  change ((SSet.chainComplexFunctor _).obj R).map _ ≫
      ((SSet.chainComplexFunctor _).obj R).map _ =
    ((SSet.chainComplexFunctor _).obj R).map _
  rw [← Functor.map_comp, smallSingularSimplexPushforward_ι]


def smallSingularSubdivisionMap (n : ℕ) : (KA).X n ⟶ (KA).X n :=
  Sigma.desc (fun σ : (A : SSet) _⦋n⦌ ↦ barycentricSimplexChain R n ≫
    (SSet.chainComplexMap (smallSingularSimplexPushforward X U σ) R).f n)


@[reassoc]
theorem ι_smallSingularSubdivisionMap {n : ℕ} (σ : (A : SSet) _⦋n⦌) :
    (A : SSet).ιChainComplex σ ≫ smallSingularSubdivisionMap X U R n =
      barycentricSimplexChain R n ≫
        (SSet.chainComplexMap (smallSingularSimplexPushforward X U σ) R).f n :=
  Sigma.ι_comp_desc _ _


theorem smallSingularSubdivisionMap_inclusion (n : ℕ) :
    smallSingularSubdivisionMap X U R n ≫ (I).f n =
      (I).f n ≫ singularSubdivisionMap R X n := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [← Category.assoc, ι_smallSingularSubdivisionMap, Category.assoc,
    ← Category.assoc ((A : SSet).ιChainComplex σ), SSet.ι_chainComplexMap_f,
    ι_singularSubdivisionMap]
  have h := HomologicalComplex.congr_hom (smallPushforward_inclusion X U R σ) n
  simp only [HomologicalComplex.comp_f] at h
  rw [h]
  rfl


def smallSingularSubdivisionHomotopyMap (n : ℕ) : (KA).X n ⟶ (KA).X (n + 1) :=
  Sigma.desc (fun σ : (A : SSet) _⦋n⦌ ↦ barycentricSimplexHomotopyChain R n ≫
    (SSet.chainComplexMap (smallSingularSimplexPushforward X U σ) R).f (n + 1))


@[reassoc]
theorem ι_smallSingularSubdivisionHomotopyMap {n : ℕ} (σ : (A : SSet) _⦋n⦌) :
    (A : SSet).ιChainComplex σ ≫ smallSingularSubdivisionHomotopyMap X U R n =
      barycentricSimplexHomotopyChain R n ≫
        (SSet.chainComplexMap (smallSingularSimplexPushforward X U σ) R).f (n + 1) :=
  Sigma.ι_comp_desc _ _


theorem smallSingularSubdivisionHomotopyMap_inclusion (n : ℕ) :
    smallSingularSubdivisionHomotopyMap X U R n ≫ (I).f (n + 1) =
      (I).f n ≫ singularSubdivisionHomotopyMap R X n := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [← Category.assoc, ι_smallSingularSubdivisionHomotopyMap, Category.assoc,
    ← Category.assoc ((A : SSet).ιChainComplex σ), SSet.ι_chainComplexMap_f,
    ι_singularSubdivisionHomotopyMap]
  have h := HomologicalComplex.congr_hom (smallPushforward_inclusion X U R σ) (n + 1)
  simp only [HomologicalComplex.comp_f] at h
  rw [h]
  rfl

private theorem smallSingularSubdivision_comm (n : ℕ) :
    smallSingularSubdivisionMap X U R (n + 1) ≫ (KA).d (n + 1) n =
      (KA).d (n + 1) n ≫ smallSingularSubdivisionMap X U R n := by
  have : Mono ((I).f n) := mono_smallChainMap_f X U R n
  apply (cancel_mono ((I).f n)).mp
  simp only [Category.assoc]
  rw [← (I).comm, ← Category.assoc, smallSingularSubdivisionMap_inclusion,
    Category.assoc, singularSubdivisionMap_comm, smallSingularSubdivisionMap_inclusion]
  rw [← Category.assoc ((KA).d (n + 1) n), ← (I).comm]
  simp only [Category.assoc]


def smallSingularSubdivision : (KA) ⟶ (KA) where
  f := smallSingularSubdivisionMap X U R
  comm' i j hij := by
    have h : j + 1 = i := hij
    subst i
    exact smallSingularSubdivision_comm X U R j


@[simp]
theorem smallSingularSubdivision_f (n : ℕ) :
    (smallSingularSubdivision X U R).f n = smallSingularSubdivisionMap X U R n := rfl


theorem smallSingularSubdivision_inclusion :
    smallSingularSubdivision X U R ≫ (I) = (I) ≫ singularSubdivision R X := by
  apply HomologicalComplex.hom_f_injective
  funext n
  exact smallSingularSubdivisionMap_inclusion X U R n

private theorem smallSingularSubdivisionHomotopy_comm (n : ℕ) :
    smallSingularSubdivisionMap X U R (n + 1) - 𝟙 _ =
      (KA).d (n + 1) n ≫ smallSingularSubdivisionHomotopyMap X U R n +
        smallSingularSubdivisionHomotopyMap X U R (n + 1) ≫ (KA).d (n + 2) (n + 1) := by
  have : Mono ((I).f (n + 1)) := mono_smallChainMap_f X U R (n + 1)
  apply (cancel_mono ((I).f (n + 1))).mp
  calc
    _ = (I).f (n + 1) ≫ (singularSubdivisionMap R X (n + 1) - 𝟙 _) := by
      simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp,
        Category.comp_id, smallSingularSubdivisionMap_inclusion]
    _ = _ := by
      rw [singularSubdivisionHomotopyMap_comm, Preadditive.comp_add, Preadditive.add_comp]
      simp only [Category.assoc]
      rw [smallSingularSubdivisionHomotopyMap_inclusion]
      rw [← (I).comm, ← Category.assoc (smallSingularSubdivisionHomotopyMap X U R (n + 1)),
        smallSingularSubdivisionHomotopyMap_inclusion]
      rw [← Category.assoc ((KA).d (n + 1) n), ← (I).comm]
      simp only [Category.assoc]


@[simp]
theorem smallSingularSubdivisionMap_zero : smallSingularSubdivisionMap X U R 0 = 𝟙 _ := by
  have : Mono ((I).f 0) := mono_smallChainMap_f X U R 0
  apply (cancel_mono ((I).f 0)).mp
  rw [smallSingularSubdivisionMap_inclusion, singularSubdivisionMap_zero,
    Category.id_comp, Category.comp_id]


@[simp]
theorem smallSingularSubdivisionHomotopyMap_zero :
    smallSingularSubdivisionHomotopyMap X U R 0 = 0 := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [ι_smallSingularSubdivisionHomotopyMap, barycentricSimplexHomotopyChain_zero,
    zero_comp, comp_zero]


def smallSingularSubdivisionHomotopy : Homotopy (smallSingularSubdivision X U R) (𝟙 (KA)) where
  hom i j := if h : i + 1 = j then
    smallSingularSubdivisionHomotopyMap X U R i ≫ eqToHom (congrArg (KA).X h) else 0
  zero i j hij := by
    change ¬ i + 1 = j at hij
    exact dite_eq_right hij
  comm n := by
    cases n with
    | zero =>
      rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex]
      simp only [dite_eq_left rfl, eqToHom_refl, Category.comp_id,
        smallSingularSubdivisionHomotopyMap_zero, zero_comp, zero_add,
        smallSingularSubdivision_f, smallSingularSubdivisionMap_zero, HomologicalComplex.id_f]
    | succ n =>
      rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex]
      simp only [dite_eq_left rfl, eqToHom_refl, Category.comp_id,
        smallSingularSubdivision_f, HomologicalComplex.id_f]
      exact sub_eq_iff_eq_add.mp (smallSingularSubdivisionHomotopy_comm X U R n)


@[simp]
theorem smallSingularSubdivisionHomotopy_hom (n : ℕ) :
    (smallSingularSubdivisionHomotopy X U R).hom n (n + 1) =
      smallSingularSubdivisionHomotopyMap X U R n := by
  change (if h : n + 1 = n + 1 then
    smallSingularSubdivisionHomotopyMap X U R n ≫ eqToHom (congrArg (KA).X h) else 0) = _
  rw [dite_eq_left rfl, eqToHom_refl, Category.comp_id]

end DifferentialGeometry.Homology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/Subdivision/SingularSupport.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/Algebra/LocallyNilpotent.lean ======
section


set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
noncomputable section
universe u v
namespace DifferentialGeometry.HomologicalComplex
variable {k : Type u} [Ring k] {ι : Type*} {c : ComplexShape ι}
  (K : _root_.HomologicalComplex (ModuleCat.{v} k) c) (B : End K)


theorem homologyMap_pow_eq_id (H : Homotopy B.asHom (𝟙 K)) (N : ℕ) (n : ι) :
    _root_.HomologicalComplex.homologyMap (B ^ N).asHom n = 𝟙 _ := by
  have hB : _root_.HomologicalComplex.homologyMap B.asHom n = 𝟙 _ :=
    (H.homologyMap_eq n).trans (_root_.HomologicalComplex.homologyMap_id K n)
  induction N with
  | zero => exact _root_.HomologicalComplex.homologyMap_id K n
  | succ N hN =>
    rw [pow_succ, End.mul_asHom, _root_.HomologicalComplex.homologyMap_comp, hN, hB,
      Category.id_comp]

theorem isZero_homology_of_locallyNilpotent (H : Homotopy B.asHom (𝟙 K))
    (hnil : ∀ n : ι, ∀ x : K.X n, ∃ N : ℕ, ((B ^ N).asHom.f n) x = 0) (n : ι) :
    IsZero (K.homology n) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  apply subsingleton_of_forall_eq 0
  intro a
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ n)).mp inferInstance a
  obtain ⟨N, hN⟩ := hnil n ((K.iCycles n) z)
  have hz : (_root_.HomologicalComplex.cyclesMap (B ^ N).asHom n) z = 0 := by
    apply (ModuleCat.mono_iff_injective (K.iCycles n)).mp inferInstance
    have hh := ConcreteCategory.congr_hom (_root_.HomologicalComplex.cyclesMap_i (B ^ N).asHom n) z
    change (K.iCycles n) ((_root_.HomologicalComplex.cyclesMap (B ^ N).asHom n) z) =
      ((B ^ N).asHom.f n) ((K.iCycles n) z) at hh
    simpa only [map_zero] using hh.trans hN
  have hh := ConcreteCategory.congr_hom
    (_root_.HomologicalComplex.homologyπ_naturality (B ^ N).asHom n) z
  rw [homologyMap_pow_eq_id K B H N n] at hh
  change (K.homologyπ n) z =
    (K.homologyπ n) ((_root_.HomologicalComplex.cyclesMap (B ^ N).asHom n) z) at hh
  rw [hz, map_zero] at hh
  exact hh

end DifferentialGeometry.HomologicalComplex
end
end
-- ====== end DifferentialGeometry/Topology/Homology/Algebra/LocallyNilpotent.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/Algebra/CokernelHomotopy.lean ======
section


set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
noncomputable section
universe u v
namespace DifferentialGeometry.HomologicalComplex
variable {k : Type u} [Ring k]
  {A K : ChainComplex (ModuleCat.{v} k) ℕ} (i : A ⟶ K)

def cokernelDescAt (n : ℕ) {M : ModuleCat.{v} k} (φ : K.X n ⟶ M) (hφ : i.f n ≫ φ = 0) :
    (cokernel i).X n ⟶ M :=
  (PreservesCokernel.iso (_root_.HomologicalComplex.eval _ _ n) i).hom ≫
    cokernel.desc (i.f n) φ hφ


@[reassoc (attr := simp)]
theorem cokernel_π_descAt (n : ℕ) {M : ModuleCat.{v} k} (φ : K.X n ⟶ M) (hφ : i.f n ≫ φ = 0) :
    (cokernel.π i).f n ≫ cokernelDescAt i n φ hφ = φ := by
  exact (PreservesCokernel.π_iso_hom_assoc (_root_.HomologicalComplex.eval _ _ n) i
    (cokernel.desc ((_root_.HomologicalComplex.eval _ _ n).map i) φ hφ)).trans
      (cokernel.π_desc _ _ _)

variable (a : A ⟶ A) (b : K ⟶ K) (hab : i ≫ b = a ≫ i)


def cokernelEndomorphism : cokernel i ⟶ cokernel i := cokernel.map i i a b hab


@[reassoc (attr := simp)]
theorem cokernel_π_endomorphism :
    cokernel.π i ≫ cokernelEndomorphism i a b hab = b ≫ cokernel.π i :=
  cokernel.π_desc _ _ _

variable (H : Homotopy b (𝟙 K))
  (hA : ∀ n : ℕ, A.X n ⟶ A.X (n + 1))
  (hcompat : ∀ n, i.f n ≫ H.hom n (n + 1) = hA n ≫ i.f (n + 1))

include hcompat in
private theorem desc_condition (n : ℕ) :
    i.f n ≫ (H.hom n (n + 1) ≫ (cokernel.π i).f (n + 1)) = 0 := by
  rw [← Category.assoc, hcompat, Category.assoc]
  have h := _root_.HomologicalComplex.congr_hom (cokernel.condition i) (n + 1)
  simp only [_root_.HomologicalComplex.comp_f, _root_.HomologicalComplex.zero_f_apply] at h
  rw [h, comp_zero]

private def descHom (n : ℕ) : (cokernel i).X n ⟶ (cokernel i).X (n + 1) :=
  cokernelDescAt i n (H.hom n (n + 1) ≫ (cokernel.π i).f (n + 1))
    (desc_condition i b H hA hcompat n)

private theorem projection_descHom (n : ℕ) :
    (cokernel.π i).f n ≫ descHom i b H hA hcompat n =
      H.hom n (n + 1) ≫ (cokernel.π i).f (n + 1) :=
  cokernel_π_descAt _ _ _ _

def cokernelHomotopy : Homotopy (cokernelEndomorphism i a b hab) (𝟙 (cokernel i)) where
  hom n m := if h : n + 1 = m then
    descHom i b H hA hcompat n ≫ eqToHom (congrArg (cokernel i).X h) else 0
  zero n m hnm := by
    change ¬ n + 1 = m at hnm
    exact dite_eq_right hnm
  comm n := by
    have hπ : (cokernel.π i).f n ≫ (cokernelEndomorphism i a b hab).f n =
        b.f n ≫ (cokernel.π i).f n :=
      _root_.HomologicalComplex.congr_hom (cokernel_π_endomorphism i a b hab) n
    have hh := H.comm n
    cases n with
    | zero =>
      rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex] at hh ⊢
      simp only [dite_eq_left rfl, eqToHom_refl, Category.comp_id,
        _root_.HomologicalComplex.id_f, zero_add] at hh ⊢
      apply (cancel_epi ((cokernel.π i).f 0)).mp
      rw [hπ, Preadditive.comp_add, Category.comp_id, ← Category.assoc,
        projection_descHom, Category.assoc, (cokernel.π i).comm, ← Category.assoc]
      exact congrArg (fun f ↦ f ≫ (cokernel.π i).f 0) hh |>.trans (by simp)
    | succ n =>
      rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex] at hh ⊢
      simp only [dite_eq_left rfl, eqToHom_refl, Category.comp_id,
        _root_.HomologicalComplex.id_f] at hh ⊢
      apply (cancel_epi ((cokernel.π i).f (n + 1))).mp
      rw [hπ]
      simp only [Preadditive.comp_add, Category.comp_id]
      rw [← Category.assoc ((cokernel.π i).f (n + 1)), (cokernel.π i).comm]
      rw [Category.assoc, projection_descHom]
      rw [← Category.assoc ((cokernel.π i).f (n + 1)), projection_descHom,
        Category.assoc, (cokernel.π i).comm]
      simpa only [Preadditive.add_comp, Category.assoc, Category.id_comp] using
        congrArg (fun f ↦ f ≫ (cokernel.π i).f (n + 1)) hh

end DifferentialGeometry.HomologicalComplex
end
end
-- ====== end DifferentialGeometry/Topology/Homology/Algebra/CokernelHomotopy.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/Algebra/EventualImage.lean ======
section


set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
noncomputable section
universe u v
namespace DifferentialGeometry.HomologicalComplex
variable {k : Type u} [Ring k]
  {A K : ChainComplex (ModuleCat.{v} k) ℕ} (i : A ⟶ K)


theorem quasiIso_of_isZero_cokernel_homology [Mono i]
    (hQ : ∀ n, IsZero ((cokernel i).homology n)) :
    _root_.QuasiIso i := by
  let S := ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
  have hS : S.ShortExact := {
    exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel i)
    mono_f := inferInstanceAs (Mono i)
    epi_g := inferInstanceAs (Epi (cokernel.π i)) }
  rw [_root_.quasiIso_iff]
  intro n
  rw [_root_.quasiIsoAt_iff_isIso_homologyMap]
  have : Mono (_root_.HomologicalComplex.homologyMap i n) :=
    (hS.homology_exact₁ (n + 1) n rfl).mono_g ((hQ (n + 1)).eq_zero_of_src _)
  have : Epi (_root_.HomologicalComplex.homologyMap i n) :=
    (hS.homology_exact₂ n).epi_f ((hQ n).eq_zero_of_tgt _)
  exact isIso_of_mono_of_epi _

variable (a : A ⟶ A) (b : End K) (hab : i ≫ b.asHom = a ≫ i)


theorem cokernel_π_endomorphism_pow (N : ℕ) :
    cokernel.π i ≫ (End.of (cokernelEndomorphism i a b.asHom hab) ^ N).asHom =
      (b ^ N).asHom ≫ cokernel.π i := by
  induction N with
  | zero => simp
  | succ N hN =>
    rw [pow_succ, End.mul_asHom, ← Category.assoc, cokernel_π_endomorphism,
      Category.assoc, hN, ← Category.assoc, ← End.mul_asHom, ← pow_succ]

theorem cokernelEndomorphism_locallyNilpotent
    (henter : ∀ n, ∀ x : K.X n, ∃ N : ℕ,
      ((b ^ N).asHom.f n) x ∈ LinearMap.range (i.f n).hom) :
    ∀ n, ∀ x : (cokernel i).X n, ∃ N : ℕ,
      ((End.of (cokernelEndomorphism i a b.asHom hab) ^ N).asHom.f n) x = 0 := by
  intro n x
  obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective ((cokernel.π i).f n)).mp inferInstance x
  obtain ⟨N, z, hz⟩ := henter n y
  refine ⟨N, ?_⟩
  have hh := ConcreteCategory.congr_hom
    (_root_.HomologicalComplex.congr_hom (cokernel_π_endomorphism_pow i a b hab N) n) y
  change ((End.of (cokernelEndomorphism i a b.asHom hab) ^ N).asHom.f n) ((cokernel.π i).f n y) =
    (cokernel.π i).f n (((b ^ N).asHom.f n) y) at hh
  rw [← hz] at hh
  have hz0 := ConcreteCategory.congr_hom
    (_root_.HomologicalComplex.congr_hom (cokernel.condition i) n) z
  exact hh.trans hz0

include hab in
theorem quasiIso_of_eventually_in_image [Mono i]
    (H : Homotopy b.asHom (𝟙 K)) (hA : ∀ n : ℕ, A.X n ⟶ A.X (n + 1))
    (hcompat : ∀ n, i.f n ≫ H.hom n (n + 1) = hA n ≫ i.f (n + 1))
    (henter : ∀ n, ∀ x : K.X n, ∃ N : ℕ,
      ((b ^ N).asHom.f n) x ∈ LinearMap.range (i.f n).hom) :
    _root_.QuasiIso i := by
  apply quasiIso_of_isZero_cokernel_homology i
  exact isZero_homology_of_locallyNilpotent (cokernel i)
    (End.of (cokernelEndomorphism i a b.asHom hab)) (cokernelHomotopy i a b.asHom hab H hA hcompat)
    (cokernelEndomorphism_locallyNilpotent i a b hab henter)

end DifferentialGeometry.HomologicalComplex
end
end
-- ====== end DifferentialGeometry/Topology/Homology/Algebra/EventualImage.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/SmallChains/QuasiIso.lean ======
section


set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
noncomputable section
universe u v
namespace DifferentialGeometry.Homology
variable (X : TopCat.{u}) {ι : Type v} (U : ι → Set X)
  {k : Type u} [Ring k] (R : ModuleCat.{u} k)

theorem quasiIso_smallChainMap
    (hopen : ∀ i, IsOpen (U i)) (hcover : ∀ x : X, ∃ i, x ∈ U i) :
    QuasiIso (smallChainMap X U R) := by
  let := mono_smallChainMap X U R
  apply DifferentialGeometry.HomologicalComplex.quasiIso_of_eventually_in_image (smallChainMap X U R)
    (smallSingularSubdivision X U R) (End.of (singularSubdivision R X))
    (smallSingularSubdivision_inclusion X U R).symm
    (singularSubdivisionHomotopy R X) (smallSingularSubdivisionHomotopyMap X U R)
  · intro n
    rw [singularSubdivisionHomotopy_hom]
    exact (smallSingularSubdivisionHomotopyMap_inclusion X U R n).symm
  · exact exists_small_subdivision_power R X U hopen hcover


def smallChainHomologyIso
    (hopen : ∀ i, IsOpen (U i)) (hcover : ∀ x : X, ∃ i, x ∈ U i) (n : ℕ) :
    ((smallSingularSimplices X U : SSet).chainComplex R).homology n ≅
      ((TopCat.toSSet.obj X).chainComplex R).homology n := by
  letI := quasiIso_smallChainMap X U R hopen hcover
  exact isoOfQuasiIsoAt (smallChainMap X U R) n


@[simp]
theorem smallChainHomologyIso_hom
    (hopen : ∀ i, IsOpen (U i)) (hcover : ∀ x : X, ∃ i, x ∈ U i) (n : ℕ) :
    (smallChainHomologyIso X U R hopen hcover n).hom =
      _root_.HomologicalComplex.homologyMap (smallChainMap X U R) n := rfl

end DifferentialGeometry.Homology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/SmallChains/QuasiIso.lean ======
