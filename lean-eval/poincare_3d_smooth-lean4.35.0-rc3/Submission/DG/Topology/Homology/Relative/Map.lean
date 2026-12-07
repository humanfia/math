-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Homology/Relative.lean, DifferentialGeometry/Topology/Homology/Relative/Map.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Category.TopCat.EpiMono
import Submission.DG.Topology.Homology.Algebra.FiniteType
import Submission.DG.Topology.Homology.EulerCharacteristic
import Mathlib.Algebra.Homology.HomologySequenceLemmas

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Homology/Relative.lean ======
section


set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
noncomputable section
universe u

namespace DifferentialGeometry.Homology
variable (X : TopCat.{u}) (s : Set X) {k : Type u} [Ring k] (R : ModuleCat.{u} k)


def relativeInclusion :
    ((singularChainComplexFunctor (ModuleCat.{u} k)).obj R).obj (TopCat.of s) ⟶
      ((singularChainComplexFunctor (ModuleCat.{u} k)).obj R).obj X :=
  ((singularChainComplexFunctor (ModuleCat.{u} k)).obj R).map
    (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(s, X)))

instance : Mono (relativeInclusion X s R) := by
  have : Mono (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(s, X))) :=
    (TopCat.mono_iff_injective _).mpr Subtype.val_injective
  unfold relativeInclusion
  infer_instance


def relativeChainComplex : ChainComplex (ModuleCat.{u} k) ℕ :=
  cokernel (relativeInclusion X s R)


def relativeProjection :
    ((singularChainComplexFunctor (ModuleCat.{u} k)).obj R).obj X ⟶
      relativeChainComplex X s R :=
  cokernel.π (relativeInclusion X s R)


@[reassoc (attr := simp)]
theorem relativeInclusion_projection :
    relativeInclusion X s R ≫ relativeProjection X s R = 0 :=
  cokernel.condition _


def relativeShortComplex : ShortComplex (ChainComplex (ModuleCat.{u} k) ℕ) :=
  ShortComplex.mk (relativeInclusion X s R) (relativeProjection X s R)
    (relativeInclusion_projection X s R)


theorem relativeShortExact : (relativeShortComplex X s R).ShortExact where
  exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
  mono_f := inferInstanceAs (Mono (relativeInclusion X s R))
  epi_g := inferInstanceAs (Epi (cokernel.π (relativeInclusion X s R)))

def relativeChainQuotientIso (n : ℕ) :
    (relativeChainComplex X s R).X n ≅
      ModuleCat.of k
        ((((singularChainComplexFunctor (ModuleCat.{u} k)).obj R).obj X).X n ⧸
          LinearMap.range ((relativeInclusion X s R).f n).hom) :=
  PreservesCokernel.iso (_root_.HomologicalComplex.eval _ _ n) (relativeInclusion X s R) ≪≫
    ModuleCat.cokernelIsoRangeQuotient ((relativeInclusion X s R).f n)

@[reassoc (attr := simp)]
theorem relativeProjection_quotientIso (n : ℕ) :
    (relativeProjection X s R).f n ≫ (relativeChainQuotientIso X s R n).hom =
      ModuleCat.ofHom (LinearMap.range ((relativeInclusion X s R).f n).hom).mkQ := by
  exact (PreservesCokernel.π_iso_hom_assoc
    (_root_.HomologicalComplex.eval _ _ n) (relativeInclusion X s R)
    (ModuleCat.cokernelIsoRangeQuotient
      ((_root_.HomologicalComplex.eval _ _ n).map (relativeInclusion X s R))).hom).trans
        (ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom _)


def relativeHomology (n : ℕ) : ModuleCat.{u} k :=
  (relativeChainComplex X s R).homology n


section CoefficientIso
variable {R' : ModuleCat.{u} k} (φ : R ≅ R')

def singularChainComplexCoefficientIso :
    (singularChainComplexFunctor (ModuleCat.{u} k)).obj R ≅
      (singularChainComplexFunctor (ModuleCat.{u} k)).obj R' :=
  (singularChainComplexFunctor (ModuleCat.{u} k)).mapIso φ

def relativeChainComplexCoefficientIso :
    relativeChainComplex X s R ≅ relativeChainComplex X s R' :=
  cokernel.mapIso (relativeInclusion X s R) (relativeInclusion X s R')
    ((singularChainComplexCoefficientIso (R := R) (R' := R') φ).app (TopCat.of s))
    ((singularChainComplexCoefficientIso (R := R) (R' := R') φ).app X)
    (NatTrans.naturality (singularChainComplexCoefficientIso (R := R) (R' := R') φ).hom
      (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(s, X))))

def relativeHomologyCoefficientIso (n : ℕ) :
    relativeHomology X s R n ≅ relativeHomology X s R' n :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (ComplexShape.down ℕ) n).mapIso
    (relativeChainComplexCoefficientIso (X := X) (s := s) (R := R) (R' := R') φ)

end CoefficientIso


def relativeConnecting (n : ℕ) :
    relativeHomology X s R (n + 1) ⟶
      ((singularHomologyFunctor (ModuleCat.{u} k) n).obj R).obj (TopCat.of s) :=
  (relativeShortExact X s R).δ (n + 1) n rfl


theorem relative_homology_exact_subspace (n : ℕ) :
    (ShortComplex.mk (relativeConnecting X s R n)
      (_root_.HomologicalComplex.homologyMap (relativeInclusion X s R) n)
      ((relativeShortExact X s R).δ_comp (n + 1) n rfl)).Exact :=
  (relativeShortExact X s R).homology_exact₁ (n + 1) n rfl


theorem relative_homology_exact_absolute (n : ℕ) :
    ((relativeShortComplex X s R).map
      (_root_.HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (ComplexShape.down ℕ) n)).Exact :=
  (relativeShortExact X s R).homology_exact₂ n


theorem relative_homology_exact_relative (n : ℕ) :
    (ShortComplex.mk (_root_.HomologicalComplex.homologyMap (relativeProjection X s R) (n + 1))
      (relativeConnecting X s R n)
      ((relativeShortExact X s R).comp_δ (n + 1) n rfl)).Exact :=
  (relativeShortExact X s R).homology_exact₃ (n + 1) n rfl

section Field
variable (k : Type u) [Field k]


theorem finiteHomologyType_relativeChainComplex
    (hs : finiteHomologyType k (TopCat.of s)) (hX : finiteHomologyType k X) :
    DifferentialGeometry.HomologicalComplex.finiteHomologyType (relativeChainComplex X s (ModuleCat.of k k)) :=
  DifferentialGeometry.HomologicalComplex.finiteHomologyType_last
    (relativeShortComplex X s (ModuleCat.of k k)) (relativeShortExact X s (ModuleCat.of k k)) hs hX

def relativeEulerChar : ℤ :=
  (relativeChainComplex X s (ModuleCat.of k k)).homologyEulerChar

theorem relativeEulerChar_eq_sub
    (hs : finiteHomologyType k (TopCat.of s)) (hX : finiteHomologyType k X) :
    relativeEulerChar X s k = eulerChar k X - eulerChar k (TopCat.of s) := by
  let S := relativeShortComplex X s (ModuleCat.of k k)
  have hr := finiteHomologyType_relativeChainComplex X s k hs hX
  have : ∀ n, FiniteDimensional k (S.X₁.homology n) := hs.1
  have : ∀ n, FiniteDimensional k (S.X₂.homology n) := hX.1
  have : ∀ n, FiniteDimensional k (S.X₃.homology n) := hr.1
  have h := DifferentialGeometry.HomologicalComplex.homologyEulerChar_additive S
    (relativeShortExact X s (ModuleCat.of k k)) hs.2 hX.2 hr.2
  change eulerChar k X = eulerChar k (TopCat.of s) + relativeEulerChar X s k at h
  omega

end Field
end DifferentialGeometry.Homology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/Relative.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/Relative/Map.lean ======
section


set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
noncomputable section
universe u

namespace DifferentialGeometry.Homology
variable {X Y Z : TopCat.{u}} {s : Set X} {t : Set Y} {v : Set Z}
  {k : Type u} [Ring k] (R : ModuleCat.{u} k)


def relativeSubspaceMap (f : X ⟶ Y) (hf : Set.MapsTo f s t) :
    TopCat.of s ⟶ TopCat.of t :=
  TopCat.ofHom ⟨fun x ↦ ⟨f x, hf x.property⟩,
    (f.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩


theorem relativeInclusion_naturality (f : X ⟶ Y) (hf : Set.MapsTo f s t) :
    relativeInclusion X s R ≫ ((singularChainComplexFunctor (ModuleCat.{u} k)).obj R).map f =
      ((singularChainComplexFunctor (ModuleCat.{u} k)).obj R).map
        (relativeSubspaceMap f hf) ≫ relativeInclusion Y t R := by
  unfold relativeInclusion
  rw [← Functor.map_comp, ← Functor.map_comp]
  rfl


def relativeChainMap (f : X ⟶ Y) (hf : Set.MapsTo f s t) :
    relativeChainComplex X s R ⟶ relativeChainComplex Y t R :=
  cokernel.map (relativeInclusion X s R) (relativeInclusion Y t R)
    (((singularChainComplexFunctor (ModuleCat.{u} k)).obj R).map (relativeSubspaceMap f hf))
    (((singularChainComplexFunctor (ModuleCat.{u} k)).obj R).map f)
    (relativeInclusion_naturality R f hf)

@[reassoc (attr := simp)]
theorem relativeProjection_chainMap (f : X ⟶ Y) (hf : Set.MapsTo f s t) :
    relativeProjection X s R ≫ relativeChainMap R f hf =
      ((singularChainComplexFunctor (ModuleCat.{u} k)).obj R).map f ≫
        relativeProjection Y t R :=
  cokernel.π_desc _ _ _


@[simp]
theorem relativeChainMap_id :
    relativeChainMap R (𝟙 X) (show Set.MapsTo (𝟙 X) s s from fun _ hx ↦ hx) = 𝟙 _ := by
  have : Epi (relativeProjection X s R) := inferInstanceAs (Epi (cokernel.π _))
  apply (cancel_epi (relativeProjection X s R)).mp
  rw [relativeProjection_chainMap, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]


theorem relativeChainMap_comp (f : X ⟶ Y) (hf : Set.MapsTo f s t)
    (g : Y ⟶ Z) (hg : Set.MapsTo g t v) :
    relativeChainMap R (f ≫ g) (hg.comp hf) =
      relativeChainMap R f hf ≫ relativeChainMap R g hg := by
  have : Epi (relativeProjection X s R) := inferInstanceAs (Epi (cokernel.π _))
  apply (cancel_epi (relativeProjection X s R)).mp
  rw [relativeProjection_chainMap, Functor.map_comp]
  rw [← Category.assoc (relativeProjection X s R), relativeProjection_chainMap]
  simp only [Category.assoc]
  rw [relativeProjection_chainMap]


theorem relativeChainMap_congr {f g : X ⟶ Y} (hf : Set.MapsTo f s t)
    (hg : Set.MapsTo g s t) (h : f = g) :
    relativeChainMap R f hf = relativeChainMap R g hg := by
  cases h
  rfl


def relativeShortComplexMap (f : X ⟶ Y) (hf : Set.MapsTo f s t) :
    relativeShortComplex X s R ⟶ relativeShortComplex Y t R where
  τ₁ := ((singularChainComplexFunctor (ModuleCat.{u} k)).obj R).map (relativeSubspaceMap f hf)
  τ₂ := ((singularChainComplexFunctor (ModuleCat.{u} k)).obj R).map f
  τ₃ := relativeChainMap R f hf
  comm₁₂ := (relativeInclusion_naturality R f hf).symm
  comm₂₃ := (relativeProjection_chainMap R f hf).symm


def relativeHomologyMap (f : X ⟶ Y) (hf : Set.MapsTo f s t) (n : ℕ) :
    relativeHomology X s R n ⟶ relativeHomology Y t R n :=
  _root_.HomologicalComplex.homologyMap (relativeChainMap R f hf) n


@[simp]
theorem relativeHomologyMap_id (n : ℕ) :
    relativeHomologyMap R (𝟙 X) (show Set.MapsTo (𝟙 X) s s from fun _ hx ↦ hx) n = 𝟙 _ := by
  exact (congrArg (_root_.HomologicalComplex.homologyFunctor _ _ n).map
    (relativeChainMap_id (s := s) R)).trans (CategoryTheory.Functor.map_id _ _)


theorem relativeHomologyMap_comp (f : X ⟶ Y) (hf : Set.MapsTo f s t)
    (g : Y ⟶ Z) (hg : Set.MapsTo g t v) (n : ℕ) :
    relativeHomologyMap R (f ≫ g) (hg.comp hf) n =
      relativeHomologyMap R f hf n ≫ relativeHomologyMap R g hg n := by
  exact (congrArg (_root_.HomologicalComplex.homologyFunctor _ _ n).map
    (relativeChainMap_comp R f hf g hg)).trans (CategoryTheory.Functor.map_comp _ _ _)


@[reassoc]
theorem relativeConnecting_naturality (f : X ⟶ Y) (hf : Set.MapsTo f s t) (n : ℕ) :
    relativeConnecting X s R n ≫
        ((singularHomologyFunctor (ModuleCat.{u} k) n).obj R).map (relativeSubspaceMap f hf) =
      relativeHomologyMap R f hf (n + 1) ≫ relativeConnecting Y t R n :=
  _root_.HomologicalComplex.HomologySequence.δ_naturality (relativeShortComplexMap R f hf)
    (relativeShortExact X s R) (relativeShortExact Y t R) (n + 1) n rfl

def relativeChainIso (e : X ≃ₜ Y) (he : ∀ x, x ∈ s ↔ e x ∈ t) :
    relativeChainComplex X s R ≅ relativeChainComplex Y t R where
  hom := relativeChainMap R (TopCat.ofHom ⟨e, e.continuous⟩) (fun x hx ↦ (he x).mp hx)
  inv := relativeChainMap R (TopCat.ofHom ⟨e.symm, e.symm.continuous⟩)
    (fun y hy ↦ (he (e.symm y)).mpr (by simpa using hy))
  hom_inv_id := by
    erw [← relativeChainMap_comp]
    have hh : TopCat.ofHom (⟨e, e.continuous⟩ : C(X, Y)) ≫
        TopCat.ofHom (⟨e.symm, e.symm.continuous⟩ : C(Y, X)) = 𝟙 X := by
      ext x
      exact e.symm_apply_apply x
    exact (relativeChainMap_congr R _ (fun _ hx ↦ hx) hh).trans (relativeChainMap_id R)
  inv_hom_id := by
    erw [← relativeChainMap_comp]
    have hh : TopCat.ofHom (⟨e.symm, e.symm.continuous⟩ : C(Y, X)) ≫
        TopCat.ofHom (⟨e, e.continuous⟩ : C(X, Y)) = 𝟙 Y := by
      ext y
      exact e.apply_symm_apply y
    exact (relativeChainMap_congr R _ (fun _ hx ↦ hx) hh).trans (relativeChainMap_id R)


def relativeHomologyIso (e : X ≃ₜ Y) (he : ∀ x, x ∈ s ↔ e x ∈ t) (n : ℕ) :
    relativeHomology X s R n ≅ relativeHomology Y t R n :=
  (_root_.HomologicalComplex.homologyFunctor _ _ n).mapIso (relativeChainIso R e he)


@[simp]
theorem relativeHomologyIso_hom (e : X ≃ₜ Y) (he : ∀ x, x ∈ s ↔ e x ∈ t) (n : ℕ) :
    (relativeHomologyIso R e he n).hom = relativeHomologyMap R
      (TopCat.ofHom ⟨e, e.continuous⟩) (fun x hx ↦ (he x).mp hx) n := rfl

section Field
variable (k : Type u) [Field k]


theorem relativeEulerChar_eq_of_homeomorph (e : X ≃ₜ Y) (he : ∀ x, x ∈ s ↔ e x ∈ t) :
    relativeEulerChar X s k = relativeEulerChar Y t k := by
  apply finsum_congr
  intro n
  exact congrArg (fun d : ℕ ↦ ((ComplexShape.down ℕ).χ n : ℤ) * (d : ℤ))
    (relativeHomologyIso (ModuleCat.of k k) e he n).toLinearEquiv.finrank_eq

end Field
end DifferentialGeometry.Homology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/Relative/Map.lean ======
