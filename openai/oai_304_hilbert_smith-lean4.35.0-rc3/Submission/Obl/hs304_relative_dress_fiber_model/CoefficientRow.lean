import Submission.Obl.hs304_relative_dress_fiber_model.SectionHomology
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero

namespace Submission.Obl.hs304_relative_dress_fiber_model.CoefficientRow

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

universe v u

abbrev simplex (n : SimplexCategory) := SimplexCategory.toTop₀.obj n

local instance simplexLocallyCompact (n : SimplexCategory) : LocallyCompactSpace (simplex n) :=
  inferInstanceAs (LocallyCompactSpace (Convexity.StdSimplex ℝ (Fin (n.len + 1))))

def point (n : SimplexCategory) : simplex n := Convexity.StdSimplex.single 0

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B]

/-- Singular simplices presented without universe lifts. -/
def smallSingular (B : Type) [TopologicalSpace B] : SSet.{0} where
  obj n := C(simplex n.unop, B)
  map f := TypeCat.ofHom (fun σ => σ.comp (SimplexCategory.toTop₀.map f.unop).hom)
  map_id n := by ext σ x; simp
  map_comp f g := by
    ext σ x
    change σ ((SimplexCategory.toTop₀.map (g.unop ≫ f.unop)) x) =
      σ ((SimplexCategory.toTop₀.map f.unop) ((SimplexCategory.toTop₀.map g.unop) x))
    rw [CategoryTheory.Functor.map_comp]
    rfl

/-- The small presentation is naturally the actual singular simplicial set. -/
def smallSingularIso (B : Type) [TopologicalSpace B] :
    smallSingular B ≅ TopCat.toSSet.obj (TopCat.of B) :=
  NatIso.ofComponents
    (fun n => (TopCat.toSSetObjEquiv (TopCat.of B) n).symm.toIso)
    (fun {n m} f => by
      ext σ
      exact (TopCat.toSSetObjEquiv_symm_naturality (X := TopCat.of B) f.unop σ).symm)

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasCoproducts.{0} C] [CategoryWithHomology C]

abbrev homology (M : C) (q : ℕ) : TopCat.{0} ⥤ C :=
  (AlgebraicTopology.singularHomologyFunctor C q).obj M

/-- The coproduct component of restriction along a continuous source map. -/
def precompComponent {A A' : Type} [TopologicalSpace A] [TopologicalSpace A']
    (p : C(E, B)) (M : C) (q : ℕ) (σ : C(A, B)) (f : C(A', A)) :
    (homology M q).obj (TopCat.of (SectionSpace p σ)) ⟶
      ∐ (fun τ : C(A', B) => (homology M q).obj (TopCat.of (SectionSpace p τ))) :=
  (homology M q).map (TopCat.ofHom (sectionPrecomp p σ f)) ≫
    Sigma.ι (fun τ : C(A', B) => (homology M q).obj (TopCat.of (SectionSpace p τ))) (σ.comp f)

private theorem precompComponent_id {A : Type} [TopologicalSpace A]
    (p : C(E, B)) (M : C) (q : ℕ) (σ : C(A, B)) :
    precompComponent p M q σ (ContinuousMap.id A) =
      Sigma.ι (fun τ : C(A, B) => (homology M q).obj (TopCat.of (SectionSpace p τ))) σ := by
  change (homology M q).map (𝟙 (TopCat.of (SectionSpace p σ))) ≫ _ = _
  simp
  rfl

private theorem precompComponent_comp {A A' A'' : Type}
    [TopologicalSpace A] [TopologicalSpace A'] [TopologicalSpace A'']
    (p : C(E, B)) (M : C) (q : ℕ) (σ : C(A, B)) (f : C(A', A)) (g : C(A'', A')) :
    precompComponent p M q σ (f.comp g) =
      precompComponent p M q σ f ≫ Sigma.desc (fun τ : C(A', B) =>
        precompComponent p M q τ g) := by
  simp only [precompComponent, Category.assoc, Sigma.ι_comp_desc]
  rw [← Category.assoc, ← CategoryTheory.Functor.map_comp]
  rfl

/-- The fiber-homology coefficient simplicial object of the Dress construction. -/
def sectionModules (p : C(E, B)) (M : C) (q : ℕ) : SimplicialObject C where
  obj n := ∐ (fun σ : C(simplex n.unop, B) =>
    (homology M q).obj (TopCat.of (SectionSpace p σ)))
  map {n m} f := Sigma.desc fun σ : C(simplex n.unop, B) =>
    precompComponent p M q σ (SimplexCategory.toTop₀.map f.unop).hom
  map_id n := by
    apply Sigma.hom_ext
    intro σ
    simp only [Sigma.ι_comp_desc, Category.comp_id]
    have hI : (SimplexCategory.toTop₀.map (𝟙 n).unop).hom =
        ContinuousMap.id (simplex n.unop) := by
      change (SimplexCategory.toTop₀.map (𝟙 n.unop)).hom = _
      rw [SimplexCategory.toTop₀.map_id]
      rfl
    exact (congrArg (precompComponent p M q σ) hI).trans (precompComponent_id p M q σ)
  map_comp f g := by
    apply Sigma.hom_ext
    intro σ
    simp only [Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc]
    have hC : (SimplexCategory.toTop₀.map (f ≫ g).unop).hom =
        (SimplexCategory.toTop₀.map f.unop).hom.comp
          (SimplexCategory.toTop₀.map g.unop).hom := by
      change (SimplexCategory.toTop₀.map (g.unop ≫ f.unop)).hom = _
      rw [SimplexCategory.toTop₀.map_comp]
      rfl
    exact (congrArg (precompComponent p M q σ) hC).trans
      (precompComponent_comp p M q σ _ _)

def coefficient (p : C(E, B)) (M : C) (q : ℕ) (b : B) : C :=
  (homology M q).obj (TopCat.of (Fiber p b))

/-- One component of normalization to a fixed strict fiber. -/
def normalization [SimplyConnectedSpace B] (p : C(E, B)) (hp : HasFullHLP p)
    (M : C) (q : ℕ) (b : B) (n : SimplexCategoryᵒᵖ) (σ : C(simplex n.unop, B)) :
    (homology M q).obj (TopCat.of (SectionSpace p σ)) ⟶ coefficient p M q b :=
  (homology M q).map (TopCat.ofHom (hp.pathLifting.normalizedSectionMap σ (point n.unop)
    (PathConnectedSpace.somePath (σ (point n.unop)) b)))

theorem normalization_isIso [SimplyConnectedSpace B] (p : C(E, B)) (hp : HasFullHLP p)
    (M : C) (q : ℕ) (b : B) (n : SimplexCategoryᵒᵖ) (σ : C(simplex n.unop, B)) :
    IsIso (normalization p hp M q b n σ) :=
  normalizedSection_homology_isIso M q hp hp.pathLifting σ (point n.unop)
    (simplexContraction _) (simplexContraction_fixed _)
    (PathConnectedSpace.somePath (σ (point n.unop)) b)

def normalizationIso [SimplyConnectedSpace B] (p : C(E, B)) (hp : HasFullHLP p)
    (M : C) (q : ℕ) (b : B) (n : SimplexCategoryᵒᵖ) (σ : C(simplex n.unop, B)) :
    (homology M q).obj (TopCat.of (SectionSpace p σ)) ≅ coefficient p M q b := by
  have := normalization_isIso p hp M q b n σ
  exact asIso (normalization p hp M q b n σ)

/-- All fiber-homology coefficients become constant over a simply connected
base, with compatibility for every face and degeneracy. -/
def normalizedIso [SimplyConnectedSpace B] (p : C(E, B)) (hp : HasFullHLP p)
    (M : C) (q : ℕ) (b : B) :
    sectionModules p M q ≅ smallSingular B ⋙ (sigmaConst.obj (coefficient p M q b)) :=
  NatIso.ofComponents
    (fun n => Sigma.mapIso (fun σ => normalizationIso p hp M q b n σ))
    (fun {n m} f => by
      apply Sigma.hom_ext
      intro σ
      have h := normalizedSection_homology_naturality M q hp.pathLifting σ
        (SimplexCategory.toTop₀.map f.unop).hom (point m.unop) (point n.unop)
        (PathConnectedSpace.somePath _ b) (PathConnectedSpace.somePath _ b)
      simpa [sectionModules, precompComponent, smallSingular, sigmaConst, normalizationIso, normalization,
        Category.assoc] using congrArg
          (fun k => k ≫ Sigma.ι (fun _ : C(simplex m.unop, B) => coefficient p M q b)
            (σ.comp (SimplexCategory.toTop₀.map f.unop).hom)) h)

/-- The entire coefficient row is the singular chain complex of the base,
with the actual strict-fiber homology as coefficient object. -/
def constantChainIso [SimplyConnectedSpace B] (p : C(E, B)) (hp : HasFullHLP p)
    (M : C) (q : ℕ) (b : B) :
    (AlgebraicTopology.alternatingFaceMapComplex C).obj (sectionModules p M q) ≅
      ((AlgebraicTopology.singularChainComplexFunctor C).obj (coefficient p M q b)).obj
        (TopCat.of B) :=
  (AlgebraicTopology.alternatingFaceMapComplex C).mapIso
    (normalizedIso p hp M q b ≪≫
      ((SimplicialObject.whiskering (Type 0) C).obj
        (sigmaConst.obj (coefficient p M q b))).mapIso (smallSingularIso B))

/-- The horizontal zeroth homology of the section-homology coefficient
row is the homology of the chosen actual strict fiber. -/
def homologyZeroIso [SimplyConnectedSpace B] (p : C(E, B)) (hp : HasFullHLP p)
    (M : C) (q : ℕ) (b : B) :
    ((AlgebraicTopology.alternatingFaceMapComplex C).obj (sectionModules p M q)).homology 0 ≅
      coefficient p M q b :=
  (HomologicalComplex.homologyFunctor C (ComplexShape.down ℕ) 0).mapIso
    (constantChainIso p hp M q b) ≪≫
      asIso ((TopCat.of B).singularHomology₀ε (coefficient p M q b))

end

end Submission.Obl.hs304_relative_dress_fiber_model.CoefficientRow
