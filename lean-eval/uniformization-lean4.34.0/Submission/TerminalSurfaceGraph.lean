/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in `Submission/ThirdParty/LeanPool/LICENSE`.
-/
import Submission.RelativeSurfaceCollapse
import Submission.ThirdParty.LeanPool.FiniteGraphFundamentalGroup.TopologicalComparison
import Mathlib.Combinatorics.Quiver.ConnectedComponent
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# The terminal relative-collapse stage as a finite graph

The rooted triangle collapse in `RelativeSurfaceCollapse` ends in the union of the retained
one-simplices and vertices.  This file equips that union with the literal finite-quiver
realization used by the graph fundamental-group computation.
-/

open scoped Manifold
open Set Function
open LeanEval.Topology.ClassificationOfSurfaces
open LeanEval.Topology.ClassificationOfSurfaces.Moise
open FiniteGraphFreeGroup

namespace LeanEval.Topology.ClassificationOfSurfaces.TriangleFamily.RootedCollapseData

variable {V : Type} [Fintype V] [DecidableEq V]
  {F : Finset (Finset V)}
  (D : _root_.LeanEval.Topology.ClassificationOfSurfaces.TriangleFamily.RootedCollapseData F)

/-- Number of elementary triangle collapses. -/
noncomputable abbrev terminalIndex : ℕ :=
  (_root_.LeanEval.Topology.ClassificationOfSurfaces.TriangleFamily.collapseOrder D.root).length

/-- Vertices of the terminal graph.  A named wrapper makes the collapse datum recoverable by
typeclass inference when installing its quiver. -/
def TerminalVertex := D.toIntrinsic.UsedVertex

/-- Retained edges after every two-simplex and its paired free edge have been removed. -/
def TerminalEdge := D.ActiveEdge D.terminalIndex

def terminalVertexIntrinsic (v : D.TerminalVertex) : D.toIntrinsic.UsedVertex := v

def terminalVertexOfIntrinsic (v : D.toIntrinsic.UsedVertex) : D.TerminalVertex := v

def terminalEdgeActive (e : D.TerminalEdge) : D.ActiveEdge D.terminalIndex := e

/-- A canonical (choice-based) vertex of the root triangle.  Vertices are never deleted by the
relative collapse, so this is also a vertex of the terminal graph. -/
noncomputable def terminalBaseVertex : D.TerminalVertex := by
  have hcard : D.root.1.card = 3 := D.face_card D.root.1 D.root.2
  have hnonempty : D.root.1.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    rw [hempty, Finset.card_empty] at hcard
    omega
  let v := Classical.choose hnonempty
  exact D.terminalVertexOfIntrinsic
    ⟨v, D.root.1, D.root.2, Classical.choose_spec hnonempty⟩

noncomputable def terminalVertexEquiv :
    D.TerminalVertex ≃ D.toIntrinsic.UsedVertex where
  toFun := D.terminalVertexIntrinsic
  invFun := D.terminalVertexOfIntrinsic
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def terminalEdgeEquiv :
    D.TerminalEdge ≃ D.ActiveEdge D.terminalIndex where
  toFun := D.terminalEdgeActive
  invFun := fun e => e
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance terminalVertexFintype : Fintype D.TerminalVertex :=
  Fintype.ofEquiv D.toIntrinsic.UsedVertex D.terminalVertexEquiv.symm

noncomputable instance terminalEdgeFintype : Fintype D.TerminalEdge :=
  Fintype.ofEquiv (D.ActiveEdge D.terminalIndex) D.terminalEdgeEquiv.symm

/-- A retained edge, regarded as an edge of the original intrinsic complex. -/
def terminalEdgeIntrinsic (e : D.TerminalEdge) : D.toIntrinsic.Edge :=
  ⟨(D.terminalEdgeActive e).1, (D.terminalEdgeActive e).2.1⟩

/-- First endpoint of a retained edge. -/
noncomputable def terminalEdgeFirst (e : D.TerminalEdge) : D.TerminalVertex :=
  D.terminalVertexOfIntrinsic
    (D.toIntrinsic.edgeFirstUsed (D.terminalEdgeIntrinsic e))

/-- Second endpoint of a retained edge. -/
noncomputable def terminalEdgeSecond (e : D.TerminalEdge) : D.TerminalVertex :=
  D.terminalVertexOfIntrinsic
    (D.toIntrinsic.edgeSecondUsed (D.terminalEdgeIntrinsic e))

theorem terminalEdgeFirst_ne_second (e : D.TerminalEdge) :
    D.terminalEdgeFirst e ≠ D.terminalEdgeSecond e :=
  fun h => D.toIntrinsic.edgeFirstUsed_ne_edgeSecondUsed
    (D.terminalEdgeIntrinsic e)
    (congrArg D.terminalVertexIntrinsic h)

/-- Orient every retained unoriented edge by the canonical endpoint ordering already chosen by
the intrinsic complex. -/
noncomputable instance terminalQuiver : Quiver D.TerminalVertex where
  Hom a b := {e : D.TerminalEdge //
    D.terminalEdgeFirst e = a ∧ D.terminalEdgeSecond e = b}

noncomputable instance terminalFiniteQuiver : FiniteQuiver D.TerminalVertex where
  finiteHom a b := by
    classical
    letI : Fintype D.TerminalEdge := D.terminalEdgeFintype
    exact Fintype.ofFinset
      (Finset.univ.filter fun e =>
        D.terminalEdgeFirst e = a ∧ D.terminalEdgeSecond e = b) (by
          intro e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          change (D.terminalEdgeFirst e = a ∧ D.terminalEdgeSecond e = b) ↔
            (D.terminalEdgeFirst e = a ∧ D.terminalEdgeSecond e = b)
          rfl)

/-- Forgetting endpoints identifies the total arrows of the terminal quiver with retained
unoriented edges. -/
noncomputable def terminalTotalEdgeEquiv :
    Quiver.Total D.TerminalVertex ≃ D.TerminalEdge where
  toFun e := e.hom.1
  invFun e := ⟨D.terminalEdgeFirst e, D.terminalEdgeSecond e, ⟨e, rfl, rfl⟩⟩
  left_inv e := by
    rcases e with ⟨a, b, e⟩
    rcases e with ⟨e, hea, heb⟩
    subst a
    subst b
    rfl
  right_inv _ := rfl

theorem terminalVertexIntrinsic_injective :
    Function.Injective D.terminalVertexIntrinsic :=
  D.terminalVertexEquiv.injective

theorem terminalEdgeIntrinsic_injective :
    Function.Injective D.terminalEdgeIntrinsic := by
  intro e f hef
  have hval : (D.terminalEdgeIntrinsic e).1 =
      (D.terminalEdgeIntrinsic f).1 :=
    congrArg (fun z : D.toIntrinsic.Edge => z.1) hef
  change D.terminalEdgeActive e = D.terminalEdgeActive f
  exact Subtype.ext hval

theorem terminalTotal_left_intrinsic (e : Quiver.Total D.TerminalVertex) :
    D.terminalVertexIntrinsic e.left =
      D.toIntrinsic.edgeFirstUsed
        (D.terminalEdgeIntrinsic (D.terminalTotalEdgeEquiv e)) := by
  exact (congrArg D.terminalVertexIntrinsic e.hom.2.1).symm

theorem terminalTotal_right_intrinsic (e : Quiver.Total D.TerminalVertex) :
    D.terminalVertexIntrinsic e.right =
      D.toIntrinsic.edgeSecondUsed
        (D.terminalEdgeIntrinsic (D.terminalTotalEdgeEquiv e)) := by
  exact (congrArg D.terminalVertexIntrinsic e.hom.2.2).symm

/-- The terminal closed stage as a named topological space. -/
def TerminalStage := D.stage D.terminalIndex

theorem vertexPoint_mem_terminalStage (v : D.TerminalVertex) :
    D.toIntrinsic.vertexPoint (D.terminalVertexIntrinsic v) ∈
      D.stage D.terminalIndex := by
  refine Or.inr (Set.mem_iUnion.mpr ⟨D.terminalVertexIntrinsic v, ?_⟩)
  exact (D.toIntrinsic.vertexPoint_mem_faceCarrier_iff
    (D.terminalVertexIntrinsic v) {(D.terminalVertexIntrinsic v).1}).mpr (by simp)

theorem edgePath_mem_terminalStage (e : D.TerminalEdge) (r : Set.Icc (0 : ℝ) 1) :
    D.toIntrinsic.edgePath (D.terminalEdgeIntrinsic e) r ∈ D.stage D.terminalIndex := by
  refine Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨e, ?_⟩))
  change D.toIntrinsic.edgePath (D.terminalEdgeIntrinsic e) r ∈
    D.toIntrinsic.faceCarrier (D.terminalEdgeIntrinsic e).1
  rw [← D.toIntrinsic.range_edgePath (D.terminalEdgeIntrinsic e)]
  exact ⟨r, rfl⟩

/-- Cellwise map from the prequotient finite graph to the terminal barycentric one-skeleton. -/
noncomputable def terminalGraphPreMap :
    graphRealizationPre D.TerminalVertex → D.TerminalStage :=
  Sum.elim (fun v =>
      ⟨D.toIntrinsic.vertexPoint
          (D.terminalVertexIntrinsic (graphVertexUnderlying v)),
        D.vertexPoint_mem_terminalStage (graphVertexUnderlying v)⟩)
    (fun z =>
      let e := D.terminalTotalEdgeEquiv (graphEdgeUnderlying z.1)
      ⟨D.toIntrinsic.edgePath (D.terminalEdgeIntrinsic e) z.2,
        D.edgePath_mem_terminalStage e z.2⟩)

theorem continuous_terminalGraphPreMap : Continuous D.terminalGraphPreMap := by
  unfold terminalGraphPreMap
  change Continuous (Sum.elim
    (fun v : WithDiscreteTopology D.TerminalVertex =>
      (⟨D.toIntrinsic.vertexPoint
          (D.terminalVertexIntrinsic (graphVertexUnderlying v)),
        D.vertexPoint_mem_terminalStage (graphVertexUnderlying v)⟩ : D.TerminalStage))
    (fun z : Σ _e : WithDiscreteTopology (Quiver.Total D.TerminalVertex),
        Set.Icc (0 : ℝ) 1 =>
      let e := D.terminalTotalEdgeEquiv (graphEdgeUnderlying z.1)
      (⟨D.toIntrinsic.edgePath (D.terminalEdgeIntrinsic e) z.2,
        D.edgePath_mem_terminalStage e z.2⟩ : D.TerminalStage)))
  apply continuous_sumElim.mpr
  constructor
  · exact continuous_of_discreteTopology
  · apply continuous_sigma
    intro e
    apply Continuous.subtype_mk
    change Continuous fun r =>
      D.toIntrinsic.edgePath
        (D.terminalEdgeIntrinsic
          (D.terminalTotalEdgeEquiv (graphEdgeUnderlying e))) r
    exact D.toIntrinsic.continuous_edgePath _

theorem terminalGraphPreMap_generator
    {x y : graphRealizationPre D.TerminalVertex}
    (h : graphRealizationGenerator x y) :
    D.terminalGraphPreMap x = D.terminalGraphPreMap y := by
  cases h with
  | source e =>
      apply Subtype.ext
      let d := D.terminalEdgeIntrinsic (D.terminalTotalEdgeEquiv e)
      calc
        D.toIntrinsic.edgePath d 0 = D.toIntrinsic.edgeFirstPoint d := by
          simpa using D.toIntrinsic.edgePath_zero d
        _ = D.toIntrinsic.vertexPoint (D.toIntrinsic.edgeFirstUsed d) :=
          (D.toIntrinsic.vertexPoint_edgeFirstUsed d).symm
        _ = D.toIntrinsic.vertexPoint (D.terminalVertexIntrinsic e.left) :=
          congrArg D.toIntrinsic.vertexPoint
            (congrArg D.terminalVertexIntrinsic e.hom.2.1)
  | target e =>
      apply Subtype.ext
      let d := D.terminalEdgeIntrinsic (D.terminalTotalEdgeEquiv e)
      calc
        D.toIntrinsic.edgePath d 1 = D.toIntrinsic.edgeSecondPoint d := by
          simpa using D.toIntrinsic.edgePath_one d
        _ = D.toIntrinsic.vertexPoint (D.toIntrinsic.edgeSecondUsed d) :=
          (D.toIntrinsic.vertexPoint_edgeSecondUsed d).symm
        _ = D.toIntrinsic.vertexPoint (D.terminalVertexIntrinsic e.right) :=
          congrArg D.toIntrinsic.vertexPoint
            (congrArg D.terminalVertexIntrinsic e.hom.2.2)

theorem terminalGraphPreMap_eqvGen
    {x y : graphRealizationPre D.TerminalVertex}
    (h : Relation.EqvGen
      (graphRealizationGenerator (V := D.TerminalVertex)) x y) :
    D.terminalGraphPreMap x = D.terminalGraphPreMap y := by
  induction h with
  | rel _ _ h => exact D.terminalGraphPreMap_generator h
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Continuous cellwise map from the abstract graph realization onto the terminal stage. -/
noncomputable def terminalGraphMap :
    graphRealization D.TerminalVertex → D.TerminalStage :=
  Quotient.lift D.terminalGraphPreMap
    (fun _ _ h => D.terminalGraphPreMap_eqvGen h)

theorem continuous_terminalGraphMap : Continuous D.terminalGraphMap :=
  D.continuous_terminalGraphPreMap.quotient_lift
    (fun _ _ h => D.terminalGraphPreMap_eqvGen h)

@[simp]
theorem terminalGraphMap_vertex (v : D.TerminalVertex) :
    D.terminalGraphMap (graphVertex v) =
      ⟨D.toIntrinsic.vertexPoint (D.terminalVertexIntrinsic v),
        D.vertexPoint_mem_terminalStage v⟩ := rfl

@[simp]
theorem terminalGraphMap_edge (e : Quiver.Total D.TerminalVertex)
    (r : Set.Icc (0 : ℝ) 1) :
    D.terminalGraphMap (graphEdgePath e r) =
      ⟨D.toIntrinsic.edgePath
          (D.terminalEdgeIntrinsic (D.terminalTotalEdgeEquiv e)) r,
        D.edgePath_mem_terminalStage (D.terminalTotalEdgeEquiv e) r⟩ := rfl

/-- Every point of the terminal stage lies on a retained edge or is a retained vertex. -/
theorem terminalGraphMap_surjective : Function.Surjective D.terminalGraphMap := by
  intro y
  have hy : y.1 ∈ D.stage D.terminalIndex := y.2
  rw [D.terminalStage_eq_edges_vertices] at hy
  rcases hy with hyEdge | hyVertex
  · rcases Set.mem_iUnion.mp hyEdge with ⟨e, hye⟩
    let e' : D.TerminalEdge := e
    have hye' : y.1 ∈ D.toIntrinsic.faceCarrier (D.terminalEdgeIntrinsic e') := by
      exact hye
    rw [← D.toIntrinsic.range_edgePath (D.terminalEdgeIntrinsic e')] at hye'
    obtain ⟨r, hyr⟩ := hye'
    let q : Quiver.Total D.TerminalVertex := D.terminalTotalEdgeEquiv.symm e'
    refine ⟨graphEdgePath q r, ?_⟩
    apply Subtype.ext
    change D.toIntrinsic.edgePath
      (D.terminalEdgeIntrinsic (D.terminalTotalEdgeEquiv q)) r = y.1
    rw [show D.terminalTotalEdgeEquiv q = e' by
      exact D.terminalTotalEdgeEquiv.apply_symm_apply e']
    exact hyr
  · rcases Set.mem_iUnion.mp hyVertex with ⟨v, hyv⟩
    have hyv' : y.1 = D.toIntrinsic.vertexPoint v :=
      D.toIntrinsic.eq_vertexPoint_of_mem_faceCarrier_singleton v y.1 hyv
    let v' : D.TerminalVertex := D.terminalVertexOfIntrinsic v
    refine ⟨graphVertex v', ?_⟩
    apply Subtype.ext
    change D.toIntrinsic.vertexPoint (D.terminalVertexIntrinsic v') = y.1
    exact hyv'.symm

theorem unitInterval_eq_zero_or_eq_one_or_mem_Ioo (r : Set.Icc (0 : ℝ) 1) :
    r = 0 ∨ r = 1 ∨ (0 < r.1 ∧ r.1 < 1) := by
  rcases r.2 with ⟨hr0, hr1⟩
  rcases hr0.eq_or_lt with h0 | h0
  · left
    exact Subtype.ext h0.symm
  rcases hr1.eq_or_lt with h1 | h1
  · right
    left
    exact Subtype.ext h1
  · exact Or.inr (Or.inr ⟨h0, h1⟩)

/-- An intrinsic edge meets the vertex set only at its two canonical endpoints. -/
theorem edgePath_eq_vertexPoint_iff
    (e : D.toIntrinsic.Edge) (r : Set.Icc (0 : ℝ) 1)
    (v : D.toIntrinsic.UsedVertex) :
    D.toIntrinsic.edgePath e r = D.toIntrinsic.vertexPoint v ↔
      (r = 0 ∧ v = D.toIntrinsic.edgeFirstUsed e) ∨
        (r = 1 ∧ v = D.toIntrinsic.edgeSecondUsed e) := by
  constructor
  · intro h
    have hrange : D.toIntrinsic.edgePath e r ∈
        D.toIntrinsic.faceCarrier e.1 := by
      rw [← D.toIntrinsic.range_edgePath e]
      exact ⟨r, rfl⟩
    have hvCarrier : D.toIntrinsic.vertexPoint v ∈
        D.toIntrinsic.faceCarrier e.1 := h ▸ hrange
    have hvEdge : v.1 ∈ e.1 :=
      (D.toIntrinsic.vertexPoint_mem_faceCarrier_iff v e.1).mp hvCarrier
    rw [D.toIntrinsic.edge_eq_pair e] at hvEdge
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvEdge
    rcases hvEdge with hvFirst | hvSecond
    · have hv : v = D.toIntrinsic.edgeFirstUsed e := by
        apply Subtype.ext
        exact hvFirst
      left
      refine ⟨D.toIntrinsic.injective_edgePath e ?_, hv⟩
      calc
        D.toIntrinsic.edgePath e r = D.toIntrinsic.vertexPoint v := h
        _ = D.toIntrinsic.vertexPoint (D.toIntrinsic.edgeFirstUsed e) :=
          congrArg D.toIntrinsic.vertexPoint hv
        _ = D.toIntrinsic.edgeFirstPoint e :=
          D.toIntrinsic.vertexPoint_edgeFirstUsed e
        _ = D.toIntrinsic.edgePath e 0 :=
          (D.toIntrinsic.edgePath_zero e).symm
    · have hv : v = D.toIntrinsic.edgeSecondUsed e := by
        apply Subtype.ext
        exact hvSecond
      right
      refine ⟨D.toIntrinsic.injective_edgePath e ?_, hv⟩
      calc
        D.toIntrinsic.edgePath e r = D.toIntrinsic.vertexPoint v := h
        _ = D.toIntrinsic.vertexPoint (D.toIntrinsic.edgeSecondUsed e) :=
          congrArg D.toIntrinsic.vertexPoint hv
        _ = D.toIntrinsic.edgeSecondPoint e :=
          D.toIntrinsic.vertexPoint_edgeSecondUsed e
        _ = D.toIntrinsic.edgePath e 1 :=
          (D.toIntrinsic.edgePath_one e).symm
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact (D.toIntrinsic.edgePath_zero e).trans
        (D.toIntrinsic.vertexPoint_edgeFirstUsed e).symm
    · exact (D.toIntrinsic.edgePath_one e).trans
        (D.toIntrinsic.vertexPoint_edgeSecondUsed e).symm

/-- Distinct abstract graph points have distinct barycentric images.  The proof uses the exact
endpoint classification above and disjointness of open barycentric edge carriers. -/
theorem terminalGraphMap_injective : Function.Injective D.terminalGraphMap := by
  intro a b hab
  revert b hab
  refine Quotient.inductionOn a ?_
  intro x b hab
  revert hab
  refine Quotient.inductionOn b ?_
  intro y hab
  change Quotient.mk' x = Quotient.mk' y
  change D.terminalGraphPreMap x = D.terminalGraphPreMap y at hab
  rcases x with v | ⟨e, r⟩
  · rcases y with w | ⟨f, s⟩
    · have hval := congrArg Subtype.val hab
      change D.toIntrinsic.vertexPoint
          (D.terminalVertexIntrinsic (graphVertexUnderlying v)) =
        D.toIntrinsic.vertexPoint
          (D.terminalVertexIntrinsic (graphVertexUnderlying w)) at hval
      have hvwIntrinsic := D.toIntrinsic.injective_vertexPoint hval
      have hvw : graphVertexUnderlying v = graphVertexUnderlying w :=
        D.terminalVertexIntrinsic_injective hvwIntrinsic
      have hvw' : v = w :=
        WithTopology.ofTopology_injective
          (⊥ : TopologicalSpace D.TerminalVertex) hvw
      subst w
      rfl
    · let q := graphEdgeUnderlying f
      let d := D.terminalEdgeIntrinsic (D.terminalTotalEdgeEquiv q)
      have hval := congrArg Subtype.val hab
      change D.toIntrinsic.vertexPoint
          (D.terminalVertexIntrinsic (graphVertexUnderlying v)) =
        D.toIntrinsic.edgePath d s at hval
      rcases (D.edgePath_eq_vertexPoint_iff d s
          (D.terminalVertexIntrinsic (graphVertexUnderlying v))).mp hval.symm with
        ⟨hs, hv⟩ | ⟨hs, hv⟩
      · have hvq : graphVertexUnderlying v = q.left :=
          D.terminalVertexIntrinsic_injective
            (hv.trans (D.terminalTotal_left_intrinsic q).symm)
        subst s
        change graphVertex (graphVertexUnderlying v) = graphEdgePath q 0
        rw [graphEdgePath_zero, hvq]
      · have hvq : graphVertexUnderlying v = q.right :=
          D.terminalVertexIntrinsic_injective
            (hv.trans (D.terminalTotal_right_intrinsic q).symm)
        subst s
        change graphVertex (graphVertexUnderlying v) = graphEdgePath q 1
        rw [graphEdgePath_one, hvq]
  · rcases y with w | ⟨f, s⟩
    · let q := graphEdgeUnderlying e
      let d := D.terminalEdgeIntrinsic (D.terminalTotalEdgeEquiv q)
      have hval := congrArg Subtype.val hab
      change D.toIntrinsic.edgePath d r =
        D.toIntrinsic.vertexPoint
          (D.terminalVertexIntrinsic (graphVertexUnderlying w)) at hval
      rcases (D.edgePath_eq_vertexPoint_iff d r
          (D.terminalVertexIntrinsic (graphVertexUnderlying w))).mp hval with
        ⟨hr, hw⟩ | ⟨hr, hw⟩
      · have hqw : q.left = graphVertexUnderlying w :=
          D.terminalVertexIntrinsic_injective
            ((D.terminalTotal_left_intrinsic q).trans hw.symm)
        subst r
        change graphEdgePath q 0 = graphVertex (graphVertexUnderlying w)
        rw [graphEdgePath_zero, hqw]
      · have hqw : q.right = graphVertexUnderlying w :=
          D.terminalVertexIntrinsic_injective
            ((D.terminalTotal_right_intrinsic q).trans hw.symm)
        subst r
        change graphEdgePath q 1 = graphVertex (graphVertexUnderlying w)
        rw [graphEdgePath_one, hqw]
    · let q := graphEdgeUnderlying e
      let p := graphEdgeUnderlying f
      let d := D.terminalEdgeIntrinsic (D.terminalTotalEdgeEquiv q)
      let k := D.terminalEdgeIntrinsic (D.terminalTotalEdgeEquiv p)
      have hval := congrArg Subtype.val hab
      change D.toIntrinsic.edgePath d r = D.toIntrinsic.edgePath k s at hval
      by_cases hdk : d = k
      · have hqp : q = p := D.terminalTotalEdgeEquiv.injective
          (D.terminalEdgeIntrinsic_injective hdk)
        have hef : e = f :=
          WithTopology.ofTopology_injective
            (⊥ : TopologicalSpace (Quiver.Total D.TerminalVertex)) hqp
        subst f
        have hrs : r = s := D.toIntrinsic.injective_edgePath d (by
          simpa [q, p, d, k] using hval)
        subst s
        rfl
      · rcases unitInterval_eq_zero_or_eq_one_or_mem_Ioo r with
          hr | hr | hrInterior
        · subst r
          have hsVertex : D.toIntrinsic.edgePath k s =
              D.toIntrinsic.vertexPoint (D.toIntrinsic.edgeFirstUsed d) := by
            calc
              D.toIntrinsic.edgePath k s = D.toIntrinsic.edgePath d 0 := hval.symm
              _ = D.toIntrinsic.edgeFirstPoint d := D.toIntrinsic.edgePath_zero d
              _ = D.toIntrinsic.vertexPoint (D.toIntrinsic.edgeFirstUsed d) :=
                (D.toIntrinsic.vertexPoint_edgeFirstUsed d).symm
          rcases (D.edgePath_eq_vertexPoint_iff k s
              (D.toIntrinsic.edgeFirstUsed d)).mp hsVertex with
            ⟨hs, hv⟩ | ⟨hs, hv⟩
          · have hqp : q.left = p.left := D.terminalVertexIntrinsic_injective
              ((D.terminalTotal_left_intrinsic q).trans
                (hv.trans (D.terminalTotal_left_intrinsic p).symm))
            subst s
            change graphEdgePath q 0 = graphEdgePath p 0
            rw [graphEdgePath_zero, graphEdgePath_zero, hqp]
          · have hqp : q.left = p.right := D.terminalVertexIntrinsic_injective
              ((D.terminalTotal_left_intrinsic q).trans
                (hv.trans (D.terminalTotal_right_intrinsic p).symm))
            subst s
            change graphEdgePath q 0 = graphEdgePath p 1
            rw [graphEdgePath_zero, graphEdgePath_one, hqp]
        · subst r
          have hsVertex : D.toIntrinsic.edgePath k s =
              D.toIntrinsic.vertexPoint (D.toIntrinsic.edgeSecondUsed d) := by
            calc
              D.toIntrinsic.edgePath k s = D.toIntrinsic.edgePath d 1 := hval.symm
              _ = D.toIntrinsic.edgeSecondPoint d := D.toIntrinsic.edgePath_one d
              _ = D.toIntrinsic.vertexPoint (D.toIntrinsic.edgeSecondUsed d) :=
                (D.toIntrinsic.vertexPoint_edgeSecondUsed d).symm
          rcases (D.edgePath_eq_vertexPoint_iff k s
              (D.toIntrinsic.edgeSecondUsed d)).mp hsVertex with
            ⟨hs, hv⟩ | ⟨hs, hv⟩
          · have hqp : q.right = p.left := D.terminalVertexIntrinsic_injective
              ((D.terminalTotal_right_intrinsic q).trans
                (hv.trans (D.terminalTotal_left_intrinsic p).symm))
            subst s
            change graphEdgePath q 1 = graphEdgePath p 0
            rw [graphEdgePath_one, graphEdgePath_zero, hqp]
          · have hqp : q.right = p.right := D.terminalVertexIntrinsic_injective
              ((D.terminalTotal_right_intrinsic q).trans
                (hv.trans (D.terminalTotal_right_intrinsic p).symm))
            subst s
            change graphEdgePath q 1 = graphEdgePath p 1
            rw [graphEdgePath_one, graphEdgePath_one, hqp]
        · rcases unitInterval_eq_zero_or_eq_one_or_mem_Ioo s with
            hs | hs | hsInterior
          · subst s
            have hrVertex : D.toIntrinsic.edgePath d r =
                D.toIntrinsic.vertexPoint (D.toIntrinsic.edgeFirstUsed k) := by
              calc
                D.toIntrinsic.edgePath d r = D.toIntrinsic.edgePath k 0 := hval
                _ = D.toIntrinsic.edgeFirstPoint k := D.toIntrinsic.edgePath_zero k
                _ = D.toIntrinsic.vertexPoint (D.toIntrinsic.edgeFirstUsed k) :=
                  (D.toIntrinsic.vertexPoint_edgeFirstUsed k).symm
            rcases (D.edgePath_eq_vertexPoint_iff d r
                (D.toIntrinsic.edgeFirstUsed k)).mp hrVertex with
              ⟨hr, hv⟩ | ⟨hr, hv⟩
            · have hz : ¬(0 : ℝ) < 0 := lt_irrefl _
              exact (hz (by simpa [hr] using hrInterior.1)).elim
            · have hz : ¬(1 : ℝ) < 1 := lt_irrefl _
              exact (hz (by simpa [hr] using hrInterior.2)).elim
          · subst s
            have hrVertex : D.toIntrinsic.edgePath d r =
                D.toIntrinsic.vertexPoint (D.toIntrinsic.edgeSecondUsed k) := by
              calc
                D.toIntrinsic.edgePath d r = D.toIntrinsic.edgePath k 1 := hval
                _ = D.toIntrinsic.edgeSecondPoint k := D.toIntrinsic.edgePath_one k
                _ = D.toIntrinsic.vertexPoint (D.toIntrinsic.edgeSecondUsed k) :=
                  (D.toIntrinsic.vertexPoint_edgeSecondUsed k).symm
            rcases (D.edgePath_eq_vertexPoint_iff d r
                (D.toIntrinsic.edgeSecondUsed k)).mp hrVertex with
              ⟨hr, hv⟩ | ⟨hr, hv⟩
            · have hz : ¬(0 : ℝ) < 0 := lt_irrefl _
              exact (hz (by simpa [hr] using hrInterior.1)).elim
            · have hz : ¬(1 : ℝ) < 1 := lt_irrefl _
              exact (hz (by simpa [hr] using hrInterior.2)).elim
          · have hdisjoint := D.toIntrinsic.disjoint_edgePath_image_Ioo hdk
            rw [Set.disjoint_left] at hdisjoint
            exact (hdisjoint ⟨r, hrInterior, rfl⟩
              ⟨s, hsInterior, hval.symm⟩).elim

/-- The terminal barycentric one-skeleton is literally homeomorphic to the realization of its
finite retained-edge quiver. -/
noncomputable def terminalGraphHomeomorph :
    graphRealization D.TerminalVertex ≃ₜ D.TerminalStage := by
  letI : CompactSpace (graphRealization D.TerminalVertex) :=
    graphRealization_compact
  exact IsHomeomorph.homeomorph D.terminalGraphMap
    (isHomeomorph_iff_continuous_bijective.mpr
      ⟨D.continuous_terminalGraphMap,
        D.terminalGraphMap_injective, D.terminalGraphMap_surjective⟩)

@[simp]
theorem terminalGraphHomeomorph_apply (z : graphRealization D.TerminalVertex) :
    D.terminalGraphHomeomorph z = D.terminalGraphMap z := rfl

/-- Component label on graph cells.  It is constant along every interval cell. -/
noncomputable def terminalComponentPreMap :
    graphRealizationPre D.TerminalVertex →
      WithDiscreteTopology (Quiver.WeaklyConnectedComponent D.TerminalVertex) :=
  Sum.elim
    (fun v => WithTopology.toTopology ⊥
      (Quiver.WeaklyConnectedComponent.mk (graphVertexUnderlying v)))
    (fun z => WithTopology.toTopology ⊥
      (Quiver.WeaklyConnectedComponent.mk (graphEdgeUnderlying z.1).left))

theorem continuous_terminalComponentPreMap :
    Continuous D.terminalComponentPreMap := by
  unfold terminalComponentPreMap
  apply continuous_sumElim.mpr
  constructor
  · exact continuous_of_discreteTopology
  · apply continuous_sigma
    intro e
    change Continuous fun _ : Set.Icc (0 : ℝ) 1 =>
      WithTopology.toTopology (⊥ : TopologicalSpace
        (Quiver.WeaklyConnectedComponent D.TerminalVertex))
          (Quiver.WeaklyConnectedComponent.mk (graphEdgeUnderlying e).left)
    exact continuous_const

theorem terminalComponentPreMap_generator
    {x y : graphRealizationPre D.TerminalVertex}
    (h : graphRealizationGenerator x y) :
    D.terminalComponentPreMap x = D.terminalComponentPreMap y := by
  cases h with
  | source _ => rfl
  | target e =>
      change WithTopology.toTopology (⊥ : TopologicalSpace
          (Quiver.WeaklyConnectedComponent D.TerminalVertex))
          (Quiver.WeaklyConnectedComponent.mk e.left) =
        WithTopology.toTopology ⊥
          (Quiver.WeaklyConnectedComponent.mk e.right)
      exact congrArg (WithTopology.toTopology (⊥ : TopologicalSpace
        (Quiver.WeaklyConnectedComponent D.TerminalVertex)))
          ((Quiver.WeaklyConnectedComponent.eq e.left e.right).mpr
            ⟨Quiver.Path.nil.cons (Sum.inl e.hom)⟩)

theorem terminalComponentPreMap_eqvGen
    {x y : graphRealizationPre D.TerminalVertex}
    (h : Relation.EqvGen
      (graphRealizationGenerator (V := D.TerminalVertex)) x y) :
    D.terminalComponentPreMap x = D.terminalComponentPreMap y := by
  induction h with
  | rel _ _ h => exact D.terminalComponentPreMap_generator h
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Continuous weak-component label on the graph realization. -/
noncomputable def terminalComponentMap :
    graphRealization D.TerminalVertex →
      WithDiscreteTopology (Quiver.WeaklyConnectedComponent D.TerminalVertex) :=
  Quotient.lift D.terminalComponentPreMap
    (fun _ _ h => D.terminalComponentPreMap_eqvGen h)

theorem continuous_terminalComponentMap : Continuous D.terminalComponentMap :=
  D.continuous_terminalComponentPreMap.quotient_lift
    (fun _ _ h => D.terminalComponentPreMap_eqvGen h)

@[simp]
theorem terminalComponentMap_vertex (v : D.TerminalVertex) :
    D.terminalComponentMap (graphVertex v) = WithTopology.toTopology ⊥
      (Quiver.WeaklyConnectedComponent.mk v) := rfl

/-- A preconnected terminal stage forces all retained graph vertices into one combinatorial
weak component. -/
theorem terminalWeaklyConnected
    [PreconnectedSpace D.TerminalStage] :
    WeaklyConnected D.TerminalVertex := by
  have hpre : IsPreconnected
      (Set.univ : Set (graphRealization D.TerminalVertex)) := by
    have himage := (isPreconnected_univ :
      IsPreconnected (Set.univ : Set D.TerminalStage)).image
        D.terminalGraphHomeomorph.symm
        D.terminalGraphHomeomorph.symm.continuous.continuousOn
    simpa using himage
  let _ : PreconnectedSpace (graphRealization D.TerminalVertex) := ⟨hpre⟩
  refine ⟨fun a b => ?_⟩
  have heq := TotallyDisconnectedSpace.eq_of_continuous
    D.terminalComponentMap D.continuous_terminalComponentMap
      (graphVertex a) (graphVertex b)
  have heq' : Quiver.WeaklyConnectedComponent.mk a =
      Quiver.WeaklyConnectedComponent.mk b :=
    WithTopology.toTopology_injective (⊥ : TopologicalSpace
      (Quiver.WeaklyConnectedComponent D.TerminalVertex)) (by
        simpa using heq)
  exact (Quiver.WeaklyConnectedComponent.eq a b).mp heq'

end LeanEval.Topology.ClassificationOfSurfaces.TriangleFamily.RootedCollapseData
