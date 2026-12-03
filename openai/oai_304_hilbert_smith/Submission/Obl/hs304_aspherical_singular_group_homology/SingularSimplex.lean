import Submission.Obl.hs304_aspherical_singular_group_homology.SingularNerve
import Submission.Obl.hs304_aspherical_singular_group_homology.TopologyTools

/-! Continuous simplex maps and the singular edge-class map. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_aspherical_singular_group_homology

open CategoryTheory Convexity Opposite
open scoped Simplicial

/-- A continuous standard simplex as a map from the representable simplicial set. -/
def singularSimplexMap {X : TopCat.{0}} {n : ℕ}
    (σ : C(StdSimplex ℝ (Fin (n + 1)), X)) : Δ[n] ⟶ TopCat.toSSet.obj X :=
  SSet.yonedaEquiv.symm ((TopCat.toSSetObjEquiv X _).symm σ)

/-- Evaluate a singular simplex on its standard topological simplex. -/
def evaluateSingularSimplex {X : TopCat.{0}} {n : ℕ}
    (f : (Δ[n] : SSet.{0}) ⟶ TopCat.toSSet.obj X) :
    C(StdSimplex ℝ (Fin (n + 1)), X) :=
  (TopCat.toSSetObjEquiv X _) (SSet.yonedaEquiv f)

@[simp] theorem singularSimplexMap_evaluate {X : TopCat.{0}} {n : ℕ}
    (f : (Δ[n] : SSet.{0}) ⟶ TopCat.toSSet.obj X) :
    singularSimplexMap (evaluateSingularSimplex f) = f := by
  simp [singularSimplexMap, evaluateSingularSimplex]

@[simp] theorem evaluate_singularSimplexMap {X : TopCat.{0}} {n : ℕ}
    (σ : C(StdSimplex ℝ (Fin (n + 1)), X)) :
    evaluateSingularSimplex (singularSimplexMap σ) = σ := by
  simp [singularSimplexMap, evaluateSingularSimplex]

theorem singularSimplexMap_injective {X : TopCat.{0}} {n : ℕ} :
    Function.Injective (singularSimplexMap (X := X) (n := n)) :=
  SSet.yonedaEquiv.symm.injective.comp (TopCat.toSSetObjEquiv X _).symm.injective

@[simp] theorem singularSimplexMap_face {X : TopCat.{0}} {n : ℕ}
    (σ : C(StdSimplex ℝ (Fin (n + 2)), X)) (i : Fin (n + 2)) :
    SSet.stdSimplex.δ i ≫ singularSimplexMap σ =
      singularSimplexMap (σ.comp (simplexFaceMap n i)) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp]
  simp only [singularSimplexMap, Equiv.apply_symm_apply]
  exact TopCat.toSSetObjEquiv_symm_naturality (SimplexCategory.δ i) σ

/-- The nerve simplex determined by a continuous simplex, in explicit coordinates. -/
def simplexNerve {X : TopCat.{0}} {n : ℕ}
    (σ : C(StdSimplex ℝ (Fin (n + 1)), X)) :
    ComposableArrows (FundamentalGroupoid X) n :=
  simplexVertexFunctor ⦋n⦌ ⋙
    FundamentalGroupoid.map
      ⟨fun z : SimplexCategory.toTop.{0}.obj ⦋n⦌ => σ z.down,
        σ.continuous.comp continuous_uliftDown⟩

@[simp] theorem yoneda_singularNerve {X : TopCat.{0}} {n : ℕ}
    (σ : C(StdSimplex ℝ (Fin (n + 1)), X)) :
    SSet.yonedaEquiv (singularSimplexMap σ ≫ singularNerve X) = simplexNerve σ := by
  rw [SSet.yonedaEquiv_comp]
  simp only [singularSimplexMap, Equiv.apply_symm_apply]
  rfl

@[simp] theorem singularNerve_vertex {X : TopCat.{0}} {n : ℕ}
    (σ : C(StdSimplex ℝ (Fin (n + 1)), X)) (i : Fin (n + 1)) :
    ((SSet.yonedaEquiv (singularSimplexMap σ ≫ singularNerve X)).obj i).as =
      σ (StdSimplex.single i) := by
  rw [yoneda_singularNerve]
  rfl

/-- The path underlying a continuous singular one-simplex. -/
def simplexPathMap {X : Type} [TopologicalSpace X]
    (σ : C(StdSimplex ℝ (Fin 2), X)) :
    Path (σ (StdSimplex.single 0)) (σ (StdSimplex.single 1)) where
  toContinuousMap := σ.comp (StdSimplex.homeomorphI.symm : C(_, _))
  source' := by simp
  target' := by simp

@[simp] theorem pathSimplexMap_simplexPathMap {X : Type} [TopologicalSpace X]
    (σ : C(StdSimplex ℝ (Fin 2), X)) : pathSimplexMap (simplexPathMap σ) = σ := by
  apply ContinuousMap.ext
  intro s
  change σ (StdSimplex.homeomorphI.symm (StdSimplex.homeomorphI s)) = σ s
  rw [StdSimplex.homeomorphI.symm_apply_apply]

@[simp] theorem pathSimplexMap_cast {X : Type} [TopologicalSpace X] {a b a' b' : X}
    (p : Path a b) (ha : a' = a) (hb : b' = b) :
    pathSimplexMap (p.cast ha hb) = pathSimplexMap p := rfl

private def intervalSimplexPath :
    Path (ULift.up (StdSimplex.single 0) : SimplexCategory.toTop.{0}.obj ⦋1⦌)
      (ULift.up (StdSimplex.single 1)) where
  toFun t := ULift.up (StdSimplex.homeomorphI.symm t)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- On one-simplices the nerve map is the homotopy class of the represented path. -/
theorem simplexNerve_edge {X : TopCat.{0}}
    (σ : C(StdSimplex ℝ (Fin 2), X)) :
    (simplexNerve σ).map
      (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) =
      Path.Homotopic.Quotient.mk (simplexPathMap σ) := by
  have h : (simplexVertexFunctor ⦋1⦌).map
      (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) =
      Path.Homotopic.Quotient.mk intervalSimplexPath := by
    exact @Subsingleton.elim _ (simplexPathSubsingleton ⦋1⦌ _ _) _ _
  change (FundamentalGroupoid.map
    (⟨fun z : SimplexCategory.toTop.{0}.obj ⦋1⦌ => σ z.down,
      σ.continuous.comp continuous_uliftDown⟩ : C(_, X))).map
    ((simplexVertexFunctor ⦋1⦌).map (homOfLE (show (0 : Fin 2) ≤ 1 by decide))) = _
  rw [h]
  change Path.Homotopic.Quotient.mk (intervalSimplexPath.map
    (show Continuous (fun z : SimplexCategory.toTop.{0}.obj ⦋1⦌ => σ z.down) from
      σ.continuous.comp continuous_uliftDown)) =
    Path.Homotopic.Quotient.mk (simplexPathMap σ)
  rfl

theorem simplexNerve_eq_mk₁ {X : TopCat.{0}}
    (σ : C(StdSimplex ℝ (Fin 2), X)) :
    simplexNerve σ = ComposableArrows.mk₁ (Path.Homotopic.Quotient.mk (simplexPathMap σ)) := by
  apply ComposableArrows.ext₁ (F := simplexNerve σ)
    (G := ComposableArrows.mk₁ (Path.Homotopic.Quotient.mk (simplexPathMap σ))) rfl rfl
  simpa using simplexNerve_edge σ

/-- Read a path with the endpoints of a specified nerve edge. -/
def pathOfSimplexNerveEq {X : TopCat.{0}}
    (σ : C(StdSimplex ℝ (Fin 2), X)) (t : ComposableArrows (FundamentalGroupoid X) 1)
    (h : simplexNerve σ = t) : Path (t.obj 0).as (t.obj 1).as :=
  (simplexPathMap σ).cast
    (congrArg (fun F : ComposableArrows (FundamentalGroupoid X) 1 => (F.obj 0).as) h).symm
    (congrArg (fun F : ComposableArrows (FundamentalGroupoid X) 1 => (F.obj 1).as) h).symm

@[simp] theorem pathSimplexMap_pathOfSimplexNerveEq {X : TopCat.{0}}
    (σ : C(StdSimplex ℝ (Fin 2), X)) (t : ComposableArrows (FundamentalGroupoid X) 1)
    (h : simplexNerve σ = t) : pathSimplexMap (pathOfSimplexNerveEq σ t h) = σ := by
  cases h
  change pathSimplexMap (simplexPathMap σ) = σ
  exact pathSimplexMap_simplexPathMap σ

theorem pathOfSimplexNerveEq_class {X : TopCat.{0}}
    (σ : C(StdSimplex ℝ (Fin 2), X)) (t : ComposableArrows (FundamentalGroupoid X) 1)
    (h : simplexNerve σ = t) :
    Path.Homotopic.Quotient.mk (pathOfSimplexNerveEq σ t h) = t.hom := by
  cases h
  change Path.Homotopic.Quotient.mk (simplexPathMap σ) = (simplexNerve σ).hom
  exact (simplexNerve_edge σ).symm

theorem simplexNerve_pathSimplexMap {X : TopCat.{0}} {a b : X} (p : Path a b) :
    simplexNerve (pathSimplexMap p) = ComposableArrows.mk₁ (Path.Homotopic.Quotient.mk p) := by
  have hx : pathSimplexMap p (StdSimplex.single 0) = a := by
    change p (StdSimplex.homeomorphI (StdSimplex.single 0)) = a
    rw [StdSimplex.homeomorphI_single_zero]
    exact p.source
  have hy : pathSimplexMap p (StdSimplex.single 1) = b := by
    change p (StdSimplex.homeomorphI (StdSimplex.single 1)) = b
    rw [StdSimplex.homeomorphI_single_one]
    exact p.target
  apply ComposableArrows.ext₁
    (F := simplexNerve (pathSimplexMap p))
    (G := ComposableArrows.mk₁ (Path.Homotopic.Quotient.mk p))
    (congrArg FundamentalGroupoid.mk hx)
    (congrArg FundamentalGroupoid.mk hy)
  rw [show (simplexNerve (pathSimplexMap p)).hom =
    Path.Homotopic.Quotient.mk (simplexPathMap (pathSimplexMap p)) from
      simplexNerve_edge (pathSimplexMap p)]
  change Path.Homotopic.Quotient.mk (simplexPathMap (pathSimplexMap p)) =
    eqToHom (congrArg FundamentalGroupoid.mk hx) ≫
      Path.Homotopic.Quotient.mk p ≫ eqToHom (congrArg FundamentalGroupoid.mk hy).symm
  rw [FundamentalGroupoid.conj_eqToHom hx hy]
  change Path.Homotopic.Quotient.mk (simplexPathMap (pathSimplexMap p)) =
    Path.Homotopic.Quotient.mk (p.cast hx hy)
  congr 1
  apply Path.ext
  funext t
  change p (StdSimplex.homeomorphI (StdSimplex.homeomorphI.symm t)) = p t
  rw [StdSimplex.homeomorphI.apply_symm_apply]

/-- A nerve simplex of dimension at least two is determined by its boundary. -/
theorem nerve_map_ext_of_boundary {C : Type} [SmallCategory C] {n : ℕ} (hn : 1 < n)
    {f g : (Δ[n] : SSet.{0}) ⟶ nerve C}
    (h : (SSet.boundary n).ι ≫ f = (SSet.boundary n).ι ≫ g) : f = g := by
  apply NatTrans.ext
  funext m
  have ht : (SSet.truncation (m.unop.len + 1)).map f =
      (SSet.truncation (m.unop.len + 1)).map g := by
    apply SSet.Truncated.IsStrictSegal.hom_ext
    intro s
    change f.app (op ⦋1⦌) s = g.app (op ⦋1⦌) s
    have hs : s ∈ (SSet.boundary n).obj (op ⦋1⦌) := by
      rw [SSet.boundary_obj_eq_univ 1 n hn]
      trivial
    exact congrArg (fun k : (SSet.boundary n : SSet) ⟶ nerve C =>
      k.app (op ⦋1⦌) ⟨s, hs⟩) h
  exact congr_app ht (op ⟨m.unop, by simp⟩)

/-- The singular nerve map is injective on vertices. -/
theorem singularNerve_zero_injective {X : TopCat.{0}}
    {f g : (Δ[0] : SSet.{0}) ⟶ TopCat.toSSet.obj X}
    (h : f ≫ singularNerve X = g ≫ singularNerve X) : f = g := by
  let σ := evaluateSingularSimplex f
  let τ := evaluateSingularSimplex g
  have hN : simplexNerve σ = simplexNerve τ := by
    rw [← yoneda_singularNerve, ← yoneda_singularNerve]
    rw [singularSimplexMap_evaluate, singularSimplexMap_evaluate]
    exact congrArg SSet.yonedaEquiv h
  have hv : σ (StdSimplex.single 0) = τ (StdSimplex.single 0) :=
    congrArg (fun F : ComposableArrows (FundamentalGroupoid X) 0 => (F.obj 0).as) hN
  have hστ : σ = τ := by
    apply ContinuousMap.ext
    intro s
    rw [Subsingleton.elim s (StdSimplex.single 0)]
    exact hv
  calc
    f = singularSimplexMap σ := (singularSimplexMap_evaluate f).symm
    _ = singularSimplexMap τ := congrArg singularSimplexMap hστ
    _ = g := singularSimplexMap_evaluate g

end Submission.Obl.hs304_aspherical_singular_group_homology
