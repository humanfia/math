-- Adapted from LOT obligation o099, session x0499, commit beed149:
-- Submission/Obl/hs304_mapping_path_dress_bicomplex/ColumnModel.lean
import Submission.Obl.hs304_dress_row_homology_chains.Dress
import Submission.Obl.hs304_dress_column_homology_chains.SectionTranspose

/-!
# The columns of the Dress double complex

Adapted from the o062 desk of the same session (x0213, now x0499), files
`Submission/Obl/hs304_homotopy_fiber_finite_type/Dress/{Spaces,Bisimplicial}.lean`
(refs/merged/o062/x0213), now phrased for `fiberwiseSimplicial π` of `Dress.lean`.

A `q`-simplex of the space of sections over the singular `n`-simplices of `X` and an
`n`-simplex of `FiberwiseMap π Δ^q` are the same thing: a map `Δ^n × Δ^q → E` over a map
`Δ^n → X`. Hence the Dress double complex `dressComplex π` is isomorphic to the double complex
whose `n`-th column is the singular chain complex of `secSpace π n`, the disjoint union over the
singular `n`-simplices `σ` of `X` of the spaces of sections of `π` over `σ`.
-/

namespace Submission.Obl.hs304_dress_column_homology_chains.ColumnModel

open Submission.Obl.hs304_dress_row_homology_chains

open CategoryTheory Opposite Simplicial AlgebraicTopology

noncomputable section

/-- The topological `n`-simplex. -/
abbrev Δt (n : SimplexCategory) : TopCat.{0} := SimplexCategory.toTop.obj n

local instance (k : ℕ) : T2Space (Convexity.StdSimplex ℝ (Fin k)) :=
  (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin k)).t2Space

local instance (n : SimplexCategory) : CompactSpace (Δt n) :=
  inferInstanceAs (CompactSpace (ULift (Convexity.StdSimplex ℝ (Fin (n.len + 1)))))

local instance (n : SimplexCategory) : T2Space (Δt n) :=
  inferInstanceAs (T2Space (ULift (Convexity.StdSimplex ℝ (Fin (n.len + 1)))))

/-- The first vertex of the topological simplex. -/
def Δt.v0 (n : SimplexCategory) : Δt n := ULift.up (Convexity.StdSimplex.single 0)

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X] (π : C(E, X))

/-- Sections of the projection over one map. -/
abbrev Sec (K : Type) [TopologicalSpace K] (σ : C(K, X)) :=
  Submission.Obl.hs304_dress_column_homology_chains.Sections π σ

/-- The continuous map underlying a singular simplex. -/
def sMap {n : SimplexCategory} (σ : (TopCat.toSSet.obj (TopCat.of X)).obj (op n)) :
    C(Δt n, X) :=
  (show Δt n ⟶ TopCat.of X from σ.down).hom

@[simp]
lemma sMap_map {n n' : SimplexCategory} (θ : n' ⟶ n)
    (σ : (TopCat.toSSet.obj (TopCat.of X)).obj (op n)) :
    sMap ((TopCat.toSSet.obj (TopCat.of X)).map θ.op σ) =
      (sMap σ).comp (SimplexCategory.toTop.map θ).hom :=
  rfl

/-- The disjoint union of the spaces of sections of `π` over all singular `n`-simplices of `X`. -/
abbrev SecSpace (n : SimplexCategory) : Type :=
  Σ σ : (TopCat.toSSet.obj (TopCat.of X)).obj (op n), Sec π (Δt n) (sMap σ)

/-- The underlying map of a point of `SecSpace`. -/
def SecSpace.val {n : SimplexCategory} (x : SecSpace π n) : C(Δt n, E) := x.2.1

lemma SecSpace.val_spec {n : SimplexCategory} (x : SecSpace π n) (t : Δt n) :
    π (x.val π t) = sMap x.1 t :=
  x.2.2 t

lemma SecSpace.continuous_val (n : SimplexCategory) :
    Continuous (SecSpace.val π (n := n)) :=
  continuous_sigma_iff.2 fun _ => continuous_subtype_val

lemma SecSpace.ext {n : SimplexCategory} {x y : SecSpace π n} (h₁ : x.1 = y.1)
    (h₂ : x.val π = y.val π) : x = y :=
  Sigma.subtype_ext h₁ h₂

/-- Restriction of sections along a simplicial operator. -/
def SecSpace.map {n n' : SimplexCategory} (θ : n' ⟶ n) : C(SecSpace π n, SecSpace π n') where
  toFun x := ⟨(TopCat.toSSet.obj (TopCat.of X)).map θ.op x.1,
    ⟨x.2.1.comp (SimplexCategory.toTop.map θ).hom, fun _ => x.2.2 _⟩⟩
  continuous_toFun := by
    apply continuous_sigma_iff.2
    intro σ
    have h : Continuous fun s : Sec π (Δt n) (sMap σ) =>
        (⟨s.1.comp (SimplexCategory.toTop.map θ).hom, fun _ => s.2 _⟩ :
          Sec π (Δt n') (sMap ((TopCat.toSSet.obj (TopCat.of X)).map θ.op σ))) :=
      ((ContinuousMap.continuous_precomp _).comp continuous_subtype_val).subtype_mk _
    exact (continuous_sigmaMk (σ := fun τ => Sec π (Δt n') (sMap τ))).comp h

@[simp]
lemma SecSpace.map_fst {n n' : SimplexCategory} (θ : n' ⟶ n) (x : SecSpace π n) :
    (SecSpace.map π θ x).1 = (TopCat.toSSet.obj (TopCat.of X)).map θ.op x.1 := rfl

@[simp]
lemma SecSpace.map_val {n n' : SimplexCategory} (θ : n' ⟶ n) (x : SecSpace π n) :
    (SecSpace.map π θ x).val π = (x.val π).comp (SimplexCategory.toTop.map θ).hom := rfl

/-- The simplicial space `n ↦ SecSpace π n`. -/
def secFunctor : SimplexCategoryᵒᵖ ⥤ TopCat.{0} where
  obj n := TopCat.of (SecSpace π n.unop)
  map θ := TopCat.ofHom (SecSpace.map π θ.unop)
  map_id n := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    apply SecSpace.ext
    · change (TopCat.toSSet.obj (TopCat.of X)).map (𝟙 n.unop).op x.1 = x.1
      rw [op_id, CategoryTheory.Functor.map_id]
      rfl
    · ext t
      change (x.val π) ((SimplexCategory.toTop.map (𝟙 n.unop)).hom t) = (x.val π) t
      rw [CategoryTheory.Functor.map_id]
      rfl
  map_comp θ θ' := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    apply SecSpace.ext
    · change (TopCat.toSSet.obj (TopCat.of X)).map (θ'.unop ≫ θ.unop).op x.1 =
        (TopCat.toSSet.obj (TopCat.of X)).map θ'.unop.op
          ((TopCat.toSSet.obj (TopCat.of X)).map θ.unop.op x.1)
      rw [op_comp, CategoryTheory.Functor.map_comp]
      rfl
    · ext t
      change (x.val π) ((SimplexCategory.toTop.map (θ'.unop ≫ θ.unop)).hom t) =
        (x.val π) ((SimplexCategory.toTop.map θ.unop).hom
          ((SimplexCategory.toTop.map θ'.unop).hom t))
      rw [CategoryTheory.Functor.map_comp]
      rfl

/-! ### The bisimplicial bijection -/

/-- A continuous map from a simplex to `SecSpace` stays over a single base simplex. -/
lemma SecSpace.fst_const {n q : SimplexCategory} (g : C(Δt q, SecSpace π n)) (t t' : Δt q) :
    (g t).1 = (g t').1 := by
  obtain ⟨i, g', hg⟩ := ContinuousMap.exists_lift_sigma g
  rw [hg]
  rfl

/-- Swapping the two arguments of a family of maps. -/
def swapFamily {A B Z : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Z]
    [LocallyCompactSpace B] [LocallyCompactSpace A] (G : C(A, C(B, Z))) : C(B, C(A, Z)) :=
  (G.uncurry.comp ContinuousMap.prodSwap).curry

@[simp]
lemma swapFamily_apply {A B Z : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace Z] [LocallyCompactSpace B] [LocallyCompactSpace A] (G : C(A, C(B, Z)))
    (b : B) (a : A) : swapFamily G b a = G a b := rfl

/-- The sections underlying a `q`-simplex of `SecSpace π n`, as a family over `Δ^q`. -/
def SecSpace.family {n q : SimplexCategory} (g : C(Δt q, SecSpace π n)) :
    C(Δt q, C(Δt n, E)) :=
  ⟨fun t => (g t).val π, (SecSpace.continuous_val π n).comp g.continuous⟩

/-- From a `q`-simplex of `SecSpace π n` to an `n`-simplex of `FiberwiseMap π Δ^q`. -/
def secToFib {n q : SimplexCategory} (g : C(Δt q, SecSpace π n)) :
    C(Δt n, FiberwiseMap π (Δt q)) where
  toFun u := ⟨(sMap (g (Δt.v0 q)).1 u, swapFamily (SecSpace.family π g) u), fun t => by
    change π ((g t).val π u) = sMap (g (Δt.v0 q)).1 u
    rw [SecSpace.val_spec, SecSpace.fst_const π g t (Δt.v0 q)]⟩
  continuous_toFun :=
    ((sMap (g (Δt.v0 q)).1).continuous.prodMk
      (swapFamily (SecSpace.family π g)).continuous).subtype_mk _

@[simp]
lemma secToFib_apply_fst {n q : SimplexCategory} (g : C(Δt q, SecSpace π n)) (u : Δt n) :
    (secToFib π g u).1.1 = sMap (g (Δt.v0 q)).1 u := rfl

@[simp]
lemma secToFib_apply_snd_apply {n q : SimplexCategory} (g : C(Δt q, SecSpace π n)) (u : Δt n)
    (t : Δt q) : (secToFib π g u).1.2 t = (g t).val π u := rfl

/-- The base simplex of an `n`-simplex of `FiberwiseMap π Δ^q`. -/
def fibBase {n q : SimplexCategory} (h : C(Δt n, FiberwiseMap π (Δt q))) :
    (TopCat.toSSet.obj (TopCat.of X)).obj (op n) :=
  ULift.up (TopCat.ofHom ⟨fun u => (h u).1.1,
    continuous_fst.comp (continuous_subtype_val.comp h.continuous)⟩)

lemma sMap_fibBase {n q : SimplexCategory} (h : C(Δt n, FiberwiseMap π (Δt q))) (u : Δt n) :
    sMap (fibBase π h) u = (h u).1.1 := rfl

/-- The underlying family of an `n`-simplex of `FiberwiseMap π Δ^q`. -/
def fibFamily {n q : SimplexCategory} (h : C(Δt n, FiberwiseMap π (Δt q))) :
    C(Δt n, C(Δt q, E)) :=
  ⟨fun u => (h u).1.2, continuous_snd.comp (continuous_subtype_val.comp h.continuous)⟩

/-- From an `n`-simplex of `FiberwiseMap π Δ^q` to a `q`-simplex of `SecSpace π n`. -/
def fibToSec {n q : SimplexCategory} (h : C(Δt n, FiberwiseMap π (Δt q))) :
    C(Δt q, SecSpace π n) where
  toFun t := ⟨fibBase π h, ⟨swapFamily (fibFamily π h) t, fun u => (h u).2 t⟩⟩
  continuous_toFun := by
    have h' : Continuous fun t : Δt q =>
        (⟨swapFamily (fibFamily π h) t, fun u => (h u).2 t⟩ : Sec π (Δt n) (sMap (fibBase π h))) :=
      (swapFamily (fibFamily π h)).continuous.subtype_mk _
    exact (continuous_sigmaMk (σ := fun τ => Sec π (Δt n) (sMap τ))).comp h'

@[simp]
lemma fibToSec_apply_fst {n q : SimplexCategory} (h : C(Δt n, FiberwiseMap π (Δt q)))
    (t : Δt q) : (fibToSec π h t).1 = fibBase π h := rfl

@[simp]
lemma fibToSec_apply_val_apply {n q : SimplexCategory} (h : C(Δt n, FiberwiseMap π (Δt q)))
    (t : Δt q) (u : Δt n) : (fibToSec π h t).val π u = (h u).1.2 t := rfl

lemma fibToSec_secToFib {n q : SimplexCategory} (g : C(Δt q, SecSpace π n)) :
    fibToSec π (secToFib π g) = g := by
  ext t : 1
  apply SecSpace.ext
  · rw [fibToSec_apply_fst, SecSpace.fst_const π g t (Δt.v0 q)]
    apply ULift.ext
    apply ConcreteCategory.hom_ext
    intro u
    rfl
  · ext u
    rfl

lemma secToFib_fibToSec {n q : SimplexCategory} (h : C(Δt n, FiberwiseMap π (Δt q))) :
    secToFib π (fibToSec π h) = h := by
  ext u : 1
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · ext t
    rfl

/-- The bijection between the `q`-simplices of `SecSpace π n` and the `n`-simplices of
`FiberwiseMap π Δ^q`. -/
def bisimplicialEquiv (n q : SimplexCategory) :
    (TopCat.toSSet.obj ((secFunctor π).obj (op n))).obj (op q) ≃
      (TopCat.toSSet.obj ((fiberwiseSimplicial π).obj (op q))).obj (op n) where
  toFun g := ULift.up (TopCat.ofHom (secToFib π (n := n) (q := q) g.down.hom))
  invFun h := ULift.up (TopCat.ofHom (fibToSec π (n := n) (q := q) h.down.hom))
  left_inv g := by
    apply ULift.ext
    apply ConcreteCategory.hom_ext
    intro t
    exact congrFun (congrArg DFunLike.coe (fibToSec_secToFib π g.down.hom)) t
  right_inv h := by
    apply ULift.ext
    apply ConcreteCategory.hom_ext
    intro u
    exact congrFun (congrArg DFunLike.coe (secToFib_fibToSec π h.down.hom)) u

/-- The isomorphism of bisimplicial sets underlying the Dress double complex. -/
def bisimplicialIso :
    (secFunctor π ⋙ TopCat.toSSet).flip ≅ fiberwiseSimplicial π ⋙ TopCat.toSSet :=
  NatIso.ofComponents
    (fun q => NatIso.ofComponents (fun n => (bisimplicialEquiv π n.unop q.unop).toIso)
      (by
        intro n n' θ
        ext g
        apply ULift.ext
        apply ConcreteCategory.hom_ext
        intro u
        apply Subtype.ext
        apply Prod.ext
        · change sMap (g.down.hom (Δt.v0 q.unop)).1 ((SimplexCategory.toTop.map θ.unop) u) = _
          rfl
        · ext t
          rfl))
    (by
      intro q q' θ
      ext n g
      apply ULift.ext
      apply ConcreteCategory.hom_ext
      intro u
      apply Subtype.ext
      apply Prod.ext
      · have hg : ∀ t t' : Δt q.unop, sMap (n := n.unop)
            ((show Δt q.unop ⟶ (secFunctor π).obj n from g.down).hom t).1 u =
            sMap ((show Δt q.unop ⟶ (secFunctor π).obj n from g.down).hom t').1 u :=
          fun t t' => congrArg (fun σ => sMap σ u) (SecSpace.fst_const π _ t t')
        exact hg _ _
      · ext t
        rfl)

end

end Submission.Obl.hs304_dress_column_homology_chains.ColumnModel
