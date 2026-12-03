import Submission.Obl.hs304_dress_column_homology_chains.SectionGeometry
import Submission.Obl.hs304_dress_row_homology_chains.Rows

open CategoryTheory AlgebraicTopology Convexity
open scoped Simplicial

namespace Submission.Obl.hs304_dress_column_homology_chains

noncomputable section

/-- The distinguished first vertex of the literal topological simplex. -/
abbrev simplexVertex (n : SimplexCategory) : SimplexCategory.toTop.{0}.obj n :=
  ULift.up (StdSimplex.single (0 : Fin (n.len + 1)))

local instance simplexLocallyCompact (n : SimplexCategory) :
    LocallyCompactSpace (SimplexCategory.toTop.{0}.obj n) :=
  hs304_dress_row_homology_chains.simplexLocallyCompact n

local instance simplexContractible (n : SimplexCategory) :
    ContractibleSpace (SimplexCategory.toTop.{0}.obj n) :=
  hs304_dress_row_homology_chains.simplexContractible n

/-- The accepted simplex contraction fixes the first vertex. -/
theorem simplexContraction_fixed (n : SimplexCategory) (t : unitInterval) :
    hs304_dress_row_homology_chains.simplexContraction n (t, simplexVertex n) =
      simplexVertex n := by
  apply ULift.ext
  change convexCombPair (R := ℝ) (X := StdSimplex ℝ (Fin (n.len + 1)))
    (unitInterval.symm t) t (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp)
    (StdSimplex.single 0) (StdSimplex.single 0) = StdSimplex.single 0
  exact convexCombPair_same (R := ℝ) (X := StdSimplex ℝ (Fin (n.len + 1)))
    (unitInterval.nonneg (unitInterval.symm t)) (unitInterval.nonneg t) (by simp)

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  [SimplyConnectedSpace X]

/-- Homology coordinates on section spaces over simplices, with one common
based-loop coefficient module. -/
def simplexSectionHomologyIso (f : C(X, B)) (x : X) (b : B) (hx : f x = b)
    (n : SimplexCategory) (σ : C(SimplexCategory.toTop.{0}.obj n, X)) (q : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (SectionGeometry.Sections (f.comp σ) b)) ≅
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (Path b b)) := by
  subst b
  exact SectionGeometry.vertexHomologyIso ℤ ℤ (simplexVertex n)
    (hs304_dress_row_homology_chains.simplexContraction n)
    (simplexContraction_fixed n) f (f x) σ
    (PathConnectedSpace.somePath x (σ (simplexVertex n))) q

/-- The chosen section homology coordinates commute with every simplex
restriction when the base is simply connected. -/
theorem simplexSectionHomologyIso_naturality
    (f : C(X, B)) (x : X) (b : B) (hx : f x = b)
    (n m : SimplexCategory) (g : m ⟶ n)
    (σ : C(SimplexCategory.toTop.{0}.obj n, X)) (q : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom (SectionGeometry.precomp (f.comp σ) b
          (SimplexCategory.toTop.map g).hom)) ≫
      (simplexSectionHomologyIso f x b hx m
        (σ.comp (SimplexCategory.toTop.map g).hom) q).hom =
    (simplexSectionHomologyIso f x b hx n σ q).hom := by
  subst b
  exact (SectionGeometry.vertexCoordinate_homology_naturality ℤ ℤ f (f x) σ
    (SimplexCategory.toTop.map g).hom (simplexVertex n) (simplexVertex m)
    (PathConnectedSpace.somePath (simplexVertex n)
      ((SimplexCategory.toTop.map g) (simplexVertex m)))
    (PathConnectedSpace.somePath x (σ (simplexVertex n)))
    (PathConnectedSpace.somePath x (σ ((SimplexCategory.toTop.map g) (simplexVertex m)))) q).symm

/-- Restriction on the literal pullback-section subtype. -/
def pullbackSectionsRestrict (f : C(X, B)) (b : B)
    (n m : SimplexCategory) (g : m ⟶ n)
    (σ : C(SimplexCategory.toTop.{0}.obj n, X)) :
    C(SectionGeometry.PullbackSections f b σ,
      SectionGeometry.PullbackSections f b (σ.comp (SimplexCategory.toTop.map g).hom)) where
  toFun s := ⟨s.val.comp (SimplexCategory.toTop.map g).hom,
    fun t ↦ s.property ((SimplexCategory.toTop.map g) t)⟩
  continuous_toFun :=
    ((ContinuousMap.continuous_precomp (SimplexCategory.toTop.map g).hom).comp
      continuous_subtype_val).subtype_mk _

/-- The coordinates apply to actual sections of the concrete mapping-path
projection, with its frozen subtype topology. -/
def simplexPullbackHomologyIso (f : C(X, B)) (x : X) (b : B) (hx : f x = b)
    (n : SimplexCategory) (σ : C(SimplexCategory.toTop.{0}.obj n, X)) (q : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (SectionGeometry.PullbackSections f b σ)) ≅
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (Path b b)) :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).mapIso
    (TopCat.isoOfHomeo (SectionGeometry.pullbackSectionsHomeomorph f b σ)) ≪≫
    simplexSectionHomologyIso f x b hx n σ q

/-- Actual pullback-section homology has the same compatible constant
coordinates for every simplex operator. -/
theorem simplexPullbackHomologyIso_naturality
    (f : C(X, B)) (x : X) (b : B) (hx : f x = b)
    (n m : SimplexCategory) (g : m ⟶ n)
    (σ : C(SimplexCategory.toTop.{0}.obj n, X)) (q : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom (pullbackSectionsRestrict f b n m g σ)) ≫
      (simplexPullbackHomologyIso f x b hx m
        (σ.comp (SimplexCategory.toTop.map g).hom) q).hom =
    (simplexPullbackHomologyIso f x b hx n σ q).hom := by
  let H := (singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)
  have square : TopCat.ofHom (pullbackSectionsRestrict f b n m g σ) ≫
      (TopCat.isoOfHomeo (SectionGeometry.pullbackSectionsHomeomorph f b
        (σ.comp (SimplexCategory.toTop.map g).hom))).hom =
    (TopCat.isoOfHomeo (SectionGeometry.pullbackSectionsHomeomorph f b σ)).hom ≫
      TopCat.ofHom (SectionGeometry.precomp (f.comp σ) b
        (SimplexCategory.toTop.map g).hom) := by
    ext s t r
    rfl
  change H.map _ ≫ (H.map _ ≫ _) = H.map _ ≫ _
  rw [← Category.assoc, ← H.map_comp, square, H.map_comp, Category.assoc,
    simplexSectionHomologyIso_naturality]

/-- The same compatibility is independent of how the continuous restriction
map is packaged, provided its pointwise formula is precomposition. -/
theorem simplexPullbackHomologyIso_naturality_of_formula
    (f : C(X, B)) (x : X) (b : B) (hx : f x = b)
    (n m : SimplexCategory) (g : m ⟶ n)
    (σ : C(SimplexCategory.toTop.{0}.obj n, X)) (q : ℕ)
    (r : C(SectionGeometry.PullbackSections f b σ,
      SectionGeometry.PullbackSections f b (σ.comp (SimplexCategory.toTop.map g).hom)))
    (hr : ∀ u t, (r u).val t = u.val ((SimplexCategory.toTop.map g) t)) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom r) ≫
      (simplexPullbackHomologyIso f x b hx m
        (σ.comp (SimplexCategory.toTop.map g).hom) q).hom =
    (simplexPullbackHomologyIso f x b hx n σ q).hom := by
  have heq : r = pullbackSectionsRestrict f b n m g σ := by
    apply ContinuousMap.ext
    intro u
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    exact hr u t
  rw [heq]
  exact simplexPullbackHomologyIso_naturality f x b hx n m g σ q

end

end Submission.Obl.hs304_dress_column_homology_chains
