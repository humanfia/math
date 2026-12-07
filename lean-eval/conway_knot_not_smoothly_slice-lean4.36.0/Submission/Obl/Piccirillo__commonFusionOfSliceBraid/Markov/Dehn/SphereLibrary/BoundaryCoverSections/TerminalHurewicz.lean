-- Adapted from this LOT tree, o022/x0272 at 891cb6e, Submission/Lib/BoundaryCoverSections/TerminalHurewicz.lean.
-- Adapted from: here:o022
/-
Copyright (c) 2026 Boris Alexeev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Boris Alexeev
-/
module
public import Mathlib
import all LeanPool.HopfProblem.HomologyTheory.FirstHurewicz1
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all LeanPool.HopfProblem.HomologyTheory.SphereHomology1
import all LeanPool.HopfProblem.HomologyTheory.SphereHomology3

/-! Adapted from LeanPool.HopfProblem, LeanPool/HopfProblem/HomologyTheory/FirstHurewicz2.lean
and LeanPool/HopfProblem/HomologyTheory/FirstHurewicz3.lean. These modules are
not prebuilt. We need the abelianization isomorphism and the realization of
every one-dimensional homology class by a based loop. -/

open Set Function Filter Manifold Topology
open scoped BigOperators CategoryTheory Fin.NatCast
open Mathoverflow1973 Mathoverflow1973.FirstHurewicz
noncomputable section

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections.TerminalHurewicz

private theorem simplexFace_vertex (n : ℕ) (i : Fin (n + 2)) (k : Fin (n + 1)) :
    simplexFace n i (SimplexSet.vertex (S := ℝ) k) = SimplexSet.vertex (S := ℝ) (i.succAbove k) :=
  by rw [simplexFace_apply, SimplexSet.map_vertex]

private theorem simplex_contractible (n : ℕ) : ContractibleSpace (Simplex n) :=
  (SimplexSet.convex ℝ (Fin (n + 1))).contractibleSpace
    ⟨(SimplexSet.vertex (S := ℝ) (0 : Fin (n + 1))).val,
      (SimplexSet.vertex (S := ℝ) (0 : Fin (n + 1))).property⟩

private theorem
    simplex_simplyConnected (n : ℕ) : SimplyConnectedSpace (Simplex n) := by
  let _ := simplex_contractible n
  infer_instance

private def triangleFacePath {X : Type*} [TopologicalSpace X] (σ : C(Simplex 2, X))
    (i : Fin 3) :
    Path (σ (SimplexSet.vertex (S := ℝ) (i.succAbove (0 : Fin 2))))
      (σ (SimplexSet.vertex (S := ℝ) (i.succAbove (1 : Fin 2)))) :=
  (simplexPath (σ.comp (simplexFace 1 i))).cast (congrArg σ (simplexFace_vertex 1 i 0)).symm
    (congrArg σ (simplexFace_vertex 1 i 1)).symm

private abbrev triangleEdge01 {X : Type*} [TopologicalSpace X] (σ : C(Simplex 2, X)) :
    Path (σ (SimplexSet.vertex (S := ℝ) (0 : Fin 3)))
      (σ (SimplexSet.vertex (S := ℝ) (1 : Fin 3))) :=
  triangleFacePath σ 2

private abbrev triangleEdge12 {X : Type*} [TopologicalSpace X] (σ : C(Simplex 2, X)) :
    Path (σ (SimplexSet.vertex (S := ℝ) (1 : Fin 3)))
      (σ (SimplexSet.vertex (S := ℝ) (2 : Fin 3))) :=
  triangleFacePath σ 0

private abbrev triangleEdge02 {X : Type*} [TopologicalSpace X] (σ : C(Simplex 2, X)) :
    Path (σ (SimplexSet.vertex (S := ℝ) (0 : Fin 3)))
      (σ (SimplexSet.vertex (S := ℝ) (2 : Fin 3))) :=
  triangleFacePath σ 1

private theorem triangleEdges_homotopic {X : Type*} [TopologicalSpace X]
    (σ : C(Simplex 2, X)) :
    ((triangleEdge01 σ).trans (triangleEdge12 σ)).Homotopic (triangleEdge02 σ) := by
  let _ := simplex_simplyConnected 2
  have h :=
    SimplyConnectedSpace.paths_homotopic
      ((triangleEdge01 (ContinuousMap.id (Simplex 2))).trans
        (triangleEdge12 (ContinuousMap.id (Simplex 2))))
      (triangleEdge02 (ContinuousMap.id (Simplex 2)))
  have hmap := h.map σ
  rw [Path.map_trans] at hmap
  exact hmap

private abbrev AbelianPi1 (X : Type*) [TopologicalSpace X] (b : X) :=
  Additive (Group.Abelianization (FundamentalGroup X b))

private def loopQuotient {X : Type*} [TopologicalSpace X] {b : X} (p : Path b b) :
    FundamentalGroup X b :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)

private theorem loopQuotient_surjective {X : Type*} [TopologicalSpace X] {b : X} :
    Surjective (loopQuotient (b := b)) := by
  intro g
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  exact ⟨p, congrArg FundamentalGroup.fromPath hp⟩

private def loopClass {X : Type*} [TopologicalSpace X] {b : X} (p : Path b b) :
    AbelianPi1 X b :=
  Additive.ofMul (Group.Abelianization.of (loopQuotient p))

private theorem loopClass_surjective {X : Type*} [TopologicalSpace X] {b : X} :
    Function.Surjective (loopClass (b := b)) := by
  intro a
  obtain ⟨g, hg⟩ := Quotient.exists_rep a.toMul
  change Group.Abelianization.of g = a.toMul at hg
  obtain ⟨p, hp⟩ := loopQuotient_surjective g
  have hp' : loopQuotient p = g := hp
  refine ⟨p, ?_⟩
  rw [loopClass, hp', hg]
  rfl

private theorem loopQuotient_trans {X : Type*} [TopologicalSpace X] {b : X}
    (p q : Path b b) : loopQuotient (p.trans q) = loopQuotient q * loopQuotient p :=
  rfl

private theorem
    loopQuotient_symm {X : Type*} [TopologicalSpace X] {b : X} (p : Path b b) :
    loopQuotient p.symm = (loopQuotient p)⁻¹ :=
  rfl

private theorem loopClass_homotopic {X : Type*} [TopologicalSpace X] {b : X}
    {p q : Path b b} (h : p.Homotopic q) : loopClass p = loopClass q :=
  congrArg (fun g : FundamentalGroup X b => Additive.ofMul (Group.Abelianization.of g))
    (congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr h))

private theorem
    loopClass_trans {X : Type*} [TopologicalSpace X] {b : X} (p q : Path b b) :
    loopClass (p.trans q) = loopClass p + loopClass q := by
  rw [loopClass, loopQuotient_trans, map_mul, ofMul_mul, add_comm]
  rfl

@[local simp]
private theorem
    loopClass_symm {X : Type*} [TopologicalSpace X] {b : X} (p : Path b b) :
    loopClass p.symm = -loopClass p := by
  rw [loopClass, loopQuotient_symm, map_inv, ofMul_inv]
  rfl

private def
    basedLoop {X : Type*} [TopologicalSpace X] {b x y : X} (r : ∀ x : X, Path b x)
    (p : Path x y) : Path b b :=
  (r x).trans (p.trans (r y).symm)

private def basedLoopQuotient {X : Type*} [TopologicalSpace X] {b x y : X}
    (r : ∀ x : X, Path b x) (p : Path x y) : FundamentalGroup X b :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (basedLoop r p))

private def basedLoopClass {X : Type*} [TopologicalSpace X] {b x y : X}
    (r : ∀ x : X, Path b x) (p : Path x y) : AbelianPi1 X b :=
  loopClass (basedLoop r p)

private theorem basedLoopClass_eq {X : Type*} [TopologicalSpace X] {b x y : X}
    (r : ∀ x : X, Path b x) (p : Path x y) :
    basedLoopClass r p = Additive.ofMul (Group.Abelianization.of (basedLoopQuotient r p)) :=
  rfl

private theorem basedLoop_homotopic {X : Type*} [TopologicalSpace X] {b x y : X}
    (r : ∀ x : X, Path b x) {p q : Path x y} (h : p.Homotopic q) :
    (basedLoop r p).Homotopic (basedLoop r q) :=
  (Path.Homotopic.refl (r x)).hcomp (h.hcomp (Path.Homotopic.refl (r y).symm))

private theorem basedLoopClass_homotopic {X : Type*} [TopologicalSpace X] {b x y : X}
    (r : ∀ x : X, Path b x) {p q : Path x y} (h : p.Homotopic q) :
    basedLoopClass r p = basedLoopClass r q :=
  loopClass_homotopic (basedLoop_homotopic r h)

private theorem basedLoopQuotient_trans {X : Type*} [TopologicalSpace X] {b x y z : X}
    (r : ∀ x : X, Path b x) (p : Path x y) (q : Path y z) :
    basedLoopQuotient r (p.trans q) = basedLoopQuotient r q * basedLoopQuotient r p := by
  apply congrArg FundamentalGroup.fromPath
  change Path.Homotopic.Quotient.mk (basedLoop r (p.trans q)) =
    (Path.Homotopic.Quotient.mk (basedLoop r p)).trans (Path.Homotopic.Quotient.mk (basedLoop r q))
  simp only [basedLoop, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]
  rw [←
    Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (r y)).symm
      (Path.Homotopic.Quotient.mk (r y)),
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

private theorem basedLoopClass_trans {X : Type*} [TopologicalSpace X] {b x y z : X}
    (r : ∀ x : X, Path b x) (p : Path x y) (q : Path y z) :
    basedLoopClass r (p.trans q) = basedLoopClass r p + basedLoopClass r q := by
  rw [basedLoopClass_eq, basedLoopQuotient_trans, map_mul, ofMul_mul, add_comm, ←
    basedLoopClass_eq, ← basedLoopClass_eq]

@[local simp]
private theorem basedLoopClass_loop {X : Type*} [TopologicalSpace X] {b : X}
    (r : ∀ x : X, Path b x) (p : Path b b) : basedLoopClass r p = loopClass p := by
  rw [basedLoopClass, basedLoop, loopClass_trans, loopClass_trans, loopClass_symm]
  abel

private theorem basedLoopClass_triangle {X : Type*} [TopologicalSpace X] {b x y z : X}
    (r : ∀ x : X, Path b x) (p₀₁ : Path x y) (p₁₂ : Path y z) (p₀₂ : Path x z)
    (h : (p₀₁.trans p₁₂).Homotopic p₀₂) :
    basedLoopClass r p₀₁ + basedLoopClass r p₁₂ = basedLoopClass r p₀₂ := by
  rw [← basedLoopClass_trans]
  exact basedLoopClass_homotopic r h

private theorem basedLoopClass_triangle_boundary {X : Type*} [TopologicalSpace X]
    {b x y z : X} (r : ∀ x : X, Path b x) (p₀₁ : Path x y) (p₁₂ : Path y z) (p₀₂ : Path x z)
    (h : (p₀₁.trans p₁₂).Homotopic p₀₂) :
    basedLoopClass r p₁₂ - basedLoopClass r p₀₂ + basedLoopClass r p₀₁ = 0 := by
  rw [← basedLoopClass_triangle r p₀₁ p₁₂ p₀₂ h]
  abel

private def pathClass {X : Type} [TopologicalSpace X] {x y : X} (p : Path x y) :
    Opchains X :=
  chainClass X (pathChain p)

private theorem pathClass_homotopy {X : Type} [TopologicalSpace X] {x y : X}
    {p q : Path x y} (H : p.Homotopy q) : pathClass p = pathClass q :=
  (chainClass_eq_iff X _ _).mpr ⟨correctedHomotopyChain H, boundaryTwo_correctedHomotopyChain H⟩

private theorem pathClass_homotopic {X : Type} [TopologicalSpace X] {x y : X}
    {p q : Path x y} (h : p.Homotopic q) : pathClass p = pathClass q := by
  obtain ⟨H⟩ := h
  exact pathClass_homotopy H

@[local simp]
private theorem pathClass_refl {X : Type} [TopologicalSpace X] (x : X) :
    pathClass (Path.refl x) = 0 := by
  change chainClass X (pathChain (Path.refl x)) = 0
  rw [pathChain_refl, ← boundaryTwo_constantTriangleChain]
  exact chainClass_boundary X _

private theorem
    pathClass_trans {X : Type} [TopologicalSpace X] {x y z : X} (p : Path x y)
    (q : Path y z) : pathClass (p.trans q) = pathClass p + pathClass q := by
  have h := chainClass_boundary X (concatChain p q)
  rw [boundaryTwo_concatChain, map_add, map_sub] at h
  change pathClass q - pathClass (p.trans q) + pathClass p = 0 at h
  apply sub_eq_zero.mp
  calc
    pathClass (p.trans q) - (pathClass p + pathClass q) =
        -(pathClass q - pathClass (p.trans q) + pathClass p) := by abel
    _ = 0 := by rw [h, neg_zero]

@[local simp]
private theorem
    pathClass_symm {X : Type} [TopologicalSpace X] {x y : X} (p : Path x y) :
    pathClass p.symm = -pathClass p := by
  have h := pathClass_homotopic (Path.Homotopic.trans_symm p)
  rw [pathClass_trans, pathClass_refl] at h
  exact eq_neg_of_add_eq_zero_right h

@[local simp]
private theorem
    pathClass_cast {X : Type} [TopologicalSpace X] {x y : X} (p : Path x y)
    {x' y' : X} (hx : x' = x) (hy : y' = y) : pathClass (p.cast hx hy) = pathClass p :=
  rfl

/-- The singular one-cycle represented by a based loop. -/
def
    loopCycle {X : Type} [TopologicalSpace X] {x : X} (p : Path x x) : Cycles1 X :=
  mkCycle1 X (pathChain p) (boundaryOne_loop p)

@[local simp]
private theorem loopCycle_val {X : Type} [TopologicalSpace X] {x : X} (p : Path x x) :
    (loopCycle p).1 = pathChain p :=
  rfl

/-- The first singular-homology class represented by a based loop. -/
def loopHomologyClass {X : Type} [TopologicalSpace X] {x : X} (p : Path x x) :
    SingularH1 X :=
  cycleClass X (loopCycle p)

@[local simp]
private theorem homologyToChainClass_loopHomologyClass {X : Type} [TopologicalSpace X]
    {x : X} (p : Path x x) : homologyToChainClass X (loopHomologyClass p) = pathClass p := by
  rw [loopHomologyClass, homologyToChainClass_cycleClass]
  rfl

private theorem loopHomologyClass_homotopic {X : Type} [TopologicalSpace X] {x : X}
    {p q : Path x x} (h : p.Homotopic q) : loopHomologyClass p = loopHomologyClass q := by
  apply homologyToChainClass_injective X
  rw [homologyToChainClass_loopHomologyClass, homologyToChainClass_loopHomologyClass]
  exact pathClass_homotopic h

@[local simp]
private theorem loopHomologyClass_refl {X : Type} [TopologicalSpace X] (x : X) :
    loopHomologyClass (Path.refl x) = 0 := by
  apply homologyToChainClass_injective X
  rw [homologyToChainClass_loopHomologyClass, pathClass_refl, map_zero]

private theorem loopHomologyClass_trans {X : Type} [TopologicalSpace X] {x : X}
    (p q : Path x x) :
    loopHomologyClass (p.trans q) = loopHomologyClass p + loopHomologyClass q := by
  apply homologyToChainClass_injective X
  rw [homologyToChainClass_loopHomologyClass, map_add, homologyToChainClass_loopHomologyClass,
    homologyToChainClass_loopHomologyClass, pathClass_trans]

private def hurewiczFunction {X : Type} [TopologicalSpace X] (b : X) :
    FundamentalGroup X b → SingularH1 X :=
  fun g => Quotient.lift (fun p : Path b b => loopHomologyClass p)
    (fun _ _ h => loopHomologyClass_homotopic h) g.toPath

private def hurewiczPi1 {X : Type} [TopologicalSpace X] (b : X) :
    FundamentalGroup X b →* Multiplicative (SingularH1 X)
    where
  toFun g := Multiplicative.ofAdd (hurewiczFunction b g)
  map_one' := congrArg Multiplicative.ofAdd (loopHomologyClass_refl b)
  map_mul' g
    h := by
    obtain ⟨p, rfl⟩ := loopQuotient_surjective g
    obtain ⟨q, rfl⟩ := loopQuotient_surjective h
    change
      Multiplicative.ofAdd (loopHomologyClass (q.trans p)) =
        Multiplicative.ofAdd (loopHomologyClass p + loopHomologyClass q)
    rw [loopHomologyClass_trans, add_comm]

private def hurewiczMap {X : Type} [TopologicalSpace X] (b : X) :
    AbelianPi1 X b →ₗ[ℤ] SingularH1 X
    where
  toFun := (Group.Abelianization.lift (hurewiczPi1 b)).toAdditiveLeft
  map_add' := (Group.Abelianization.lift (hurewiczPi1 b)).toAdditiveLeft.map_add
  map_smul' n
    a := by
    simpa using map_intCast_smul (Group.Abelianization.lift (hurewiczPi1 b)).toAdditiveLeft ℤ ℤ n a

@[local simp]
private theorem hurewiczMap_loopClass {X : Type} [TopologicalSpace X] (b : X)
    (p : Path b b) : hurewiczMap b (loopClass p) = loopHomologyClass p :=
  rfl

private theorem
    homologyToChainClass_hurewiczMap_loopClass {X : Type} [TopologicalSpace X]
    (b : X) (p : Path b b) : homologyToChainClass X (hurewiczMap b (loopClass p)) = pathClass p :=
  by rw [hurewiczMap_loopClass, homologyToChainClass_loopHomologyClass]

private theorem
    hurewiczMap_basedLoopClass {X : Type} [TopologicalSpace X] {x y : X} (b : X)
    (r : ∀ a : X, Path b a) (p : Path x y) :
    homologyToChainClass X (hurewiczMap b (basedLoopClass r p)) =
      pathClass (r x) + pathClass p - pathClass (r y) := by
  change homologyToChainClass X (hurewiczMap b (loopClass (basedLoop r p))) = _
  rw [homologyToChainClass_hurewiczMap_loopClass]
  change pathClass ((r x).trans (p.trans (r y).symm)) = _
  rw [pathClass_trans, pathClass_trans, pathClass_symm]
  abel

private theorem basedLoopClass_cast {X : Type} [TopologicalSpace X] {b x y : X}
    (r : ∀ x : X, Path b x) (p : Path x y) {x' y' : X} (hx : x' = x) (hy : y' = y) :
    basedLoopClass r (p.cast hx hy) = basedLoopClass r p := by
  cases hx
  cases hy
  rfl

private theorem simplexPath_pathSimplex_cast {X : Type} [TopologicalSpace X] {x y : X}
    (p : Path x y) :
    simplexPath (pathSimplex p) = p.cast (pathSimplex_vertex_zero p) (pathSimplex_vertex_one p) :=
  by
  apply Path.ext
  funext t
  change p (SimplexSet.homeomorphUnitInterval (SimplexSet.homeomorphUnitInterval.symm t)) = p t
  rw [Homeomorph.apply_symm_apply]

@[local simp]
private theorem basedLoopClass_simplexPath_pathSimplex {X : Type} [TopologicalSpace X]
    {b x y : X} (r : ∀ x : X, Path b x) (p : Path x y) :
    basedLoopClass r (simplexPath (pathSimplex p)) = basedLoopClass r p := by
  rw [simplexPath_pathSimplex_cast, basedLoopClass_cast]

private theorem
    basedLoopClass_triangleFacePath {X : Type} [TopologicalSpace X] {b : X}
    (r : ∀ x : X, Path b x) (σ : SingularSimplex X 2) (i : Fin 3) :
    basedLoopClass r (triangleFacePath σ i) =
      basedLoopClass r (simplexPath (σ.comp (simplexFace 1 i))) :=
  basedLoopClass_cast r (simplexPath (σ.comp (simplexFace 1 i))) _ _

private def edgeLoopCochain {X : Type} [TopologicalSpace X] {b : X}
    (r : ∀ x : X, Path b x) : Chains X 1 →ₗ[ℤ] AbelianPi1 X b :=
  chainLift X 1 (fun σ => basedLoopClass r (simplexPath σ))

@[local simp]
private theorem edgeLoopCochain_simplex {X : Type} [TopologicalSpace X] {b : X}
    (r : ∀ x : X, Path b x) (σ : SingularSimplex X 1) :
    edgeLoopCochain r (simplexChain X 1 σ) = basedLoopClass r (simplexPath σ) :=
  chainLift_simplex X 1 (fun σ => basedLoopClass r (simplexPath σ)) σ

private theorem
    edgeLoopCochain_pathSimplex {X : Type} [TopologicalSpace X] {b x y : X}
    (r : ∀ x : X, Path b x) (p : Path x y) :
    edgeLoopCochain r (simplexChain X 1 (pathSimplex p)) = basedLoopClass r p := by
  rw [edgeLoopCochain_simplex, basedLoopClass_simplexPath_pathSimplex]

private theorem edgeLoopCochain_loopSimplex {X : Type} [TopologicalSpace X] {b : X}
    (r : ∀ x : X, Path b x) (p : Path b b) :
    edgeLoopCochain r (simplexChain X 1 (pathSimplex p)) = loopClass p := by
  rw [edgeLoopCochain_pathSimplex, basedLoopClass_loop]

private theorem
    edgeLoopCochain_boundaryTwo_simplex {X : Type} [TopologicalSpace X] {b : X}
    (r : ∀ x : X, Path b x) (σ : SingularSimplex X 2) :
    edgeLoopCochain r (boundaryTwo X (simplexChain X 2 σ)) = 0 := by
  simp only [boundaryTwo_simplex, map_add, map_sub, edgeLoopCochain_simplex]
  change
    basedLoopClass r (simplexPath (σ.comp (simplexFace 1 0))) -
          basedLoopClass r (simplexPath (σ.comp (simplexFace 1 1))) +
        basedLoopClass r (simplexPath (σ.comp (simplexFace 1 2))) =
      0
  have he :=
    congrArg₂ (fun a c : AbelianPi1 X b => a + c)
      (congrArg₂ (fun a c : AbelianPi1 X b => a - c) (basedLoopClass_triangleFacePath r σ 0)
        (basedLoopClass_triangleFacePath r σ 1))
      (basedLoopClass_triangleFacePath r σ 2)
  exact
    he.symm.trans
      (basedLoopClass_triangle_boundary r (triangleEdge01 σ) (triangleEdge12 σ) (triangleEdge02 σ)
        (triangleEdges_homotopic σ))

private theorem
    edgeLoopCochain_comp_boundaryTwo {X : Type} [TopologicalSpace X] {b : X}
    (r : ∀ x : X, Path b x) : (edgeLoopCochain r).comp (boundaryTwo X) = 0 := by
  apply chainMap_ext X 2
  intro σ
  exact edgeLoopCochain_boundaryTwo_simplex r σ

private theorem edgeLoopCochain_boundaryTwo {X : Type} [TopologicalSpace X] {b : X}
    (r : ∀ x : X, Path b x) (c : Chains X 2) : edgeLoopCochain r (boundaryTwo X c) = 0 :=
  LinearMap.congr_fun (edgeLoopCochain_comp_boundaryTwo r) c

private def inverseHurewiczMap {X : Type} [TopologicalSpace X] {b : X}
    (r : ∀ x : X, Path b x) : SingularH1 X →ₗ[ℤ] AbelianPi1 X b :=
  homologyDescOfChain X (edgeLoopCochain r) (edgeLoopCochain_boundaryTwo r)

@[local simp]
private theorem inverseHurewiczMap_cycleClass {X : Type} [TopologicalSpace X] {b : X}
    (r : ∀ x : X, Path b x) (c : Cycles1 X) :
    inverseHurewiczMap r (cycleClass X c) = edgeLoopCochain r c.1 :=
  homologyDescOfChain_cycleClass X (edgeLoopCochain r) (edgeLoopCochain_boundaryTwo r) c

private def
    basePathChain {X : Type} [TopologicalSpace X] {b : X} (r : ∀ x : X, Path b x) :
    Chains X 0 →ₗ[ℤ] Chains X 1 :=
  chainLift X 0 (fun σ => pathChain (r (σ (SimplexSet.vertex (S := ℝ) (0 : Fin 1)))))

@[local simp]
private theorem basePathChain_pointChain {X : Type} [TopologicalSpace X] {b : X}
    (r : ∀ x : X, Path b x) (x : X) : basePathChain r (pointChain x) = pathChain (r x) :=
  chainLift_simplex X 0 _ (ContinuousMap.const (Simplex 0) x)

private theorem edgeClosure_pathChain {X : Type} [TopologicalSpace X] {b x y : X}
    (r : ∀ x : X, Path b x) (p : Path x y) :
    homologyToChainClass X (hurewiczMap b (edgeLoopCochain r (pathChain p))) =
      chainClass X (pathChain p) - chainClass X (basePathChain r (boundaryOne X (pathChain p))) :=
  by
  have he : edgeLoopCochain r (pathChain p) = basedLoopClass r p :=
    edgeLoopCochain_pathSimplex r p
  rw [he, hurewiczMap_basedLoopClass, boundaryOne_pathChain, map_sub, basePathChain_pointChain,
    basePathChain_pointChain, map_sub]
  change
    pathClass (r x) + pathClass p - pathClass (r y) =
      pathClass p - (pathClass (r y) - pathClass (r x))
  abel

private theorem edgeClosure_chain_identity {X : Type} [TopologicalSpace X] {b : X}
    (r : ∀ x : X, Path b x) :
    (homologyToChainClass X).comp ((hurewiczMap b).comp (edgeLoopCochain r)) =
      chainClass X - (chainClass X).comp ((basePathChain r).comp (boundaryOne X)) := by
  apply chainMap_ext X 1
  intro σ
  have h := edgeClosure_pathChain r (simplexPath σ)
  simpa only [pathChain, pathSimplex_simplexPath, LinearMap.comp_apply, LinearMap.sub_apply] using
    h

private theorem edgeClosure_cycle {X : Type} [TopologicalSpace X] {b : X}
    (r : ∀ x : X, Path b x) (c : Cycles1 X) :
    homologyToChainClass X (hurewiczMap b (edgeLoopCochain r c.1)) = chainClass X c.1 := by
  have h := LinearMap.congr_fun (edgeClosure_chain_identity r) c.1
  change
    homologyToChainClass X (hurewiczMap b (edgeLoopCochain r c.1)) =
      chainClass X c.1 - chainClass X (basePathChain r (boundaryOne X c.1)) at h
  simpa only [cycles1_boundary, map_zero, sub_zero] using h

@[local simp]
private theorem
    inverseHurewiczMap_loopHomologyClass {X : Type} [TopologicalSpace X] {b : X}
    (r : ∀ x : X, Path b x) (p : Path b b) :
    inverseHurewiczMap r (loopHomologyClass p) = loopClass p := by
  rw [loopHomologyClass, inverseHurewiczMap_cycleClass, loopCycle_val]
  exact edgeLoopCochain_loopSimplex r p

private theorem inverseHurewiczMap_hurewiczMap {X : Type} [TopologicalSpace X] {b : X}
    (r : ∀ x : X, Path b x) (a : AbelianPi1 X b) : inverseHurewiczMap r (hurewiczMap b a) = a := by
  obtain ⟨p, rfl⟩ := loopClass_surjective a
  rw [hurewiczMap_loopClass, inverseHurewiczMap_loopHomologyClass]

private theorem hurewiczMap_inverseHurewiczMap {X : Type} [TopologicalSpace X] {b : X}
    (r : ∀ x : X, Path b x) (a : SingularH1 X) : hurewiczMap b (inverseHurewiczMap r a) = a := by
  obtain ⟨c, rfl⟩ := cycleClass_surjective X a
  apply homologyToChainClass_injective X
  rw [inverseHurewiczMap_cycleClass, homologyToChainClass_cycleClass]
  exact edgeClosure_cycle r c

private def firstHurewiczEquivOfPaths {X : Type} [TopologicalSpace X] {b : X}
    (r : ∀ x : X, Path b x) : AbelianPi1 X b ≃ₗ[ℤ] SingularH1 X
    where
  toLinearMap := hurewiczMap b
  invFun := inverseHurewiczMap r
  left_inv := inverseHurewiczMap_hurewiczMap r
  right_inv := hurewiczMap_inverseHurewiczMap r

private def firstHurewiczEquiv {X : Type} [TopologicalSpace X] (b : X)
    [PathConnectedSpace X] : AbelianPi1 X b ≃ₗ[ℤ] SingularH1 X :=
  firstHurewiczEquivOfPaths (PathConnectedSpace.somePath b)

@[local simp]
private theorem firstHurewiczEquiv_loopClass {X : Type} [TopologicalSpace X] (b : X)
    [PathConnectedSpace X] (p : Path b b) :
    firstHurewiczEquiv b (loopClass p) = loopHomologyClass p :=
  hurewiczMap_loopClass b p

private theorem loopHomologyClass_surjective {X : Type} [TopologicalSpace X] (b : X)
    [PathConnectedSpace X] : Function.Surjective (loopHomologyClass (x := b)) := by
  intro a
  obtain ⟨c, hc⟩ := (firstHurewiczEquiv b).surjective a
  obtain ⟨p, hp⟩ := loopClass_surjective c
  refine ⟨p, ?_⟩
  rw [← firstHurewiczEquiv_loopClass, hp, hc]

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections.TerminalHurewicz
end
