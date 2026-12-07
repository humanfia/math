-- Adapted from: here:o004
import Submission.Lib.RelativeGraphBraiding.DiagramPerturbation
import Submission.Lib.RelativeGraphBraiding.SwingPaths

namespace Submission.Lib.RelativeGraphBraiding

open LeanEval.KnotTheory Set Function AffineMap
open Submission.Lib.KnotTrace (Plane)
open GraphPerturbation GenericShadow

noncomputable section

universe u

def ForwardEdge (x y : R3) : Prop := 0 < turn (horizontal x) (horizontal y)

def carrier {ι : Type*} (a b : ι → R3) := ⋃ i, segment ℝ (a i) (b i)

/-- The protected set lies on already forward edges with fixed endpoints.
It can be a single saddle vertex together with any prescribed short branches. -/
structure MarkedGraph {ι : Type*} (a b : ι → R3) (F P : Set R3) : Prop where
  embedded : EmbeddedEdges a b
  vertices_fixed : F ⊆ vertices a b
  injective : InjOn horizontal F
  offAxis : (0:Plane) ∉ horizontal '' F
  regular : Regular (insert 0 (horizontal '' F))
  compact : IsCompact P
  supported : P ⊆ carrier a b
  touches : ∀ i x, x ∈ P → x ∈ segment ℝ (a i) (b i) → a i ∈ F ∧ b i ∈ F ∧ ForwardEdge (a i) (b i)

/-- The ambient image of each directed edge has a finite forward polygonal
parameter path, with a neighborhood of the marked saddle unchanged. -/
def Braided {ι : Type*} (a b : ι → R3) (F P : Set R3) : Prop :=
  ∃ (Φ : TopAmbientIsotopy) (U : Set R3), IsOpen U ∧ P ⊆ U ∧
    (∀ t : unitInterval, EqOn (Φ.H t) id U) ∧ (∀ t : unitInterval, EqOn (Φ.H t) id F) ∧
    (∀ t : unitInterval, ∀ i, ForwardEdge (a i) (b i) → a i ∈ F → b i ∈ F →
      EqOn (Φ.H t) id (segment ℝ (a i) (b i))) ∧
    ∀ i, PositivePath (Φ.H 1 (a i)) (Φ.H 1 (b i)) (Φ.H 1 '' segment ℝ (a i) (b i))

/-- One ambient refinement, with the edge directions and fixed geometry recorded. -/
structure GraphMove {ι κ : Type*} (a b : ι → R3) (c d : κ → R3) (F P : Set R3) where
  isotopy : TopAmbientIsotopy
  neighborhood : ∃ U : Set R3, IsOpen U ∧ P ⊆ U ∧ ∀ t : unitInterval, EqOn (isotopy.H t) id U
  fixed : ∀ t : unitInterval, EqOn (isotopy.H t) id F
  stationary : ∀ i, ForwardEdge (a i) (b i) → a i ∈ F → b i ∈ F →
    ∃ j, c j = a i ∧ d j = b i ∧ ∀ t : unitInterval, EqOn (isotopy.H t) id (segment ℝ (a i) (b i))
  paths : ∀ i, DirectedPath (GraphEdge c d) (isotopy.H 1 (a i)) (isotopy.H 1 (b i))
    (isotopy.H 1 '' segment ℝ (a i) (b i))

theorem GraphMove.pull {ι κ : Type*} {a b : ι → R3} {c d : κ → R3} {F P : Set R3}
    (M : GraphMove a b c d F P) (endpoints : Braided c d F P) : Braided a b F P := by
  obtain ⟨G,V,hV,pV,gV,gF,gseg,paths⟩ := endpoints
  obtain ⟨U,hU,pU,fix⟩ := M.neighborhood
  refine ⟨Lib.MarkedHandles.compIsotopy G M.isotopy,U ∩ V,hU.inter hV,fun _ h => ⟨pU h,pV h⟩,
    ?_,?_,?_,?_⟩
  · intro t x hx
    exact (congrArg (G.H t) (fix t hx.1)).trans (gV t hx.2)
  · intro t x hx
    exact (congrArg (G.H t) (M.fixed t hx)).trans (gF t hx)
  · intro t i hi ha hb x hx
    obtain ⟨j,hc,hd,stays⟩ := M.stationary i hi ha hb
    have eq := gseg t j (hc ▸ hd ▸ hi) (hc ▸ ha) (hd ▸ hb)
    rw [hc,hd] at eq
    exact (congrArg (G.H t) (stays t hx)).trans (eq hx)
  · intro i
    change PositivePath _ _ ((G.H 1 ∘ M.isotopy.H 1) '' _)
    rw [image_comp]
    exact (M.paths i).map (G.H 1) (by rintro _ _ _ ⟨k,rfl,rfl,rfl⟩; exact paths k)

abbrev BadEdges {ι : Type*} (a b : ι → R3) := {i : ι // ¬ ForwardEdge (a i) (b i)}

theorem fewer_after_swing {ι : Type*} [Finite ι] {a b : ι → R3} {i : ι} {C : CutsAt a b i}
    (M : Swing C) (neg : turn (horizontal (a i)) (horizontal (b i)) < 0) :
    Nat.card (BadEdges M.first M.last) < Nat.card (BadEdges a b) := by
  classical
  let prev (k : BadEdges M.first M.last) : Others i := match k with
    | ⟨.inl j,_⟩ => j
    | ⟨.inr j,h⟩ => (h (M.side_positive j)).elim
  have rep (k : BadEdges M.first M.last) : k.val = .inl (prev k) := by
    rcases k with ⟨j|j,h⟩
    · rfl
    · exact (h (M.side_positive j)).elim
  let f (k : BadEdges M.first M.last) : BadEdges a b := ⟨(prev k).val,fun h => k.property
    (by rw [rep k]; exact h)⟩
  have hinj : Injective f := by
    intro j k eq
    have hprev : prev j = prev k := Subtype.ext (congrArg (fun s : BadEdges a b => s.val) eq)
    exact Subtype.ext ((rep j).trans ((congrArg Sum.inl hprev).trans (rep k).symm))
  have miss : ¬ Surjective f := by
    intro all
    obtain ⟨k,eq⟩ := all ⟨i,not_lt_of_ge neg.le⟩
    exact (prev k).property (congrArg Subtype.val eq)
  let := Fintype.ofFinite (BadEdges M.first M.last)
  let := Fintype.ofFinite (BadEdges a b)
  simpa only [Nat.card_eq_fintype_card] using Fintype.card_lt_of_injective_not_surjective f hinj miss

theorem MarkedGraph.to_regular {ι : Type*} [Finite ι] {a b : ι → R3} {F P : Set R3} (G : MarkedGraph a b F P) :
    ∃ c d : ι → R3, Nonempty (GraphMove a b c d F P) ∧ MarkedGraph c d F P ∧ RegularDiagram c d ∧
      Nat.card (BadEdges c d) ≤ Nat.card (BadEdges a b) := by
  obtain ⟨Φ,U,hU,cover,uFix,fFix,segFix,imgs,E,R,positive⟩ :=
    regularize G.embedded G.vertices_fixed G.injective G.offAxis G.regular G.compact (fun i x hx he =>
      ⟨(G.touches i x hx he).1,(G.touches i x hx he).2.1⟩)
  let f := Φ.H 1
  have fixP {x} (hx : x ∈ P) : f x = x := uFix 1 (cover hx)
  have fixF {x} (hx : x ∈ F) : f x = x := fFix 1 hx
  have inverse : LeftInverse (Φ.Hinv 1) f := Φ.inv_left 1
  refine ⟨f ∘ a,f ∘ b,⟨⟨Φ,⟨U,hU,cover,uFix⟩,fFix,fun i _ ha hb =>
    ⟨i,fixF ha,fixF hb,fun t => segFix t i ha hb⟩,fun i => ?_⟩⟩,?_,R,?_⟩
  · rw [imgs]
    exact DirectedPath.onEdge (f ∘ a) (f ∘ b) i
  · refine ⟨E,?_,G.injective,G.offAxis,G.regular,G.compact,?_,?_⟩
    · intro x hx
      have eq := fixF hx
      rcases G.vertices_fixed hx with ⟨i,h⟩ | ⟨i,h⟩
      · exact Or.inl ⟨i,(congrArg f h).trans eq⟩
      · exact Or.inr ⟨i,(congrArg f h).trans eq⟩
    · intro x hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp (G.supported hx)
      exact mem_iUnion.mpr ⟨i,imgs i ▸ (show x ∈ f '' segment ℝ (a i) (b i) from ⟨x,hi,fixP hx⟩)⟩
    · intro i x hx he
      obtain ⟨y,hy,eq⟩ := (imgs i).symm ▸ he
      obtain rfl := inverse.injective (eq.trans (fixP hx).symm)
      obtain ⟨ha,hb,pos⟩ := G.touches i y hx hy
      exact ⟨show f (a i) ∈ F from by rwa [fixF ha],show f (b i) ∈ F from by rwa [fixF hb],positive i pos⟩
  · exact Nat.card_le_card_of_injective (fun k : BadEdges (f ∘ a) (f ∘ b) =>
      (⟨k.val,fun h => k.property (positive _ h)⟩ : BadEdges a b)) (fun _ _ eq => Subtype.ext (congrArg (fun s : BadEdges a b => s.val) eq))

theorem MarkedGraph.remove_negative {ι : Type*} [Finite ι] {a b : ι → R3} {F P : Set R3}
    (G : MarkedGraph a b F P) (R : RegularDiagram a b) (i : ι)
    (neg : turn (horizontal (a i)) (horizontal (b i)) < 0) :
    ∃ (C : CutsAt a b i) (M : Swing C), Nonempty (GraphMove a b M.first M.last F P) ∧
      MarkedGraph M.first M.last F P ∧ Nat.card (BadEdges M.first M.last) < Nat.card (BadEdges a b) := by
  have disj : Disjoint P (segment ℝ (a i) (b i)) :=
    Set.disjoint_left.mpr (fun {x} hx he => neg.not_gt (G.touches i x hx he).2.2)
  have rest : P ⊆ ⋃ j : Others i, segment ℝ (a j) (b j) := by
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp (G.supported hx)
    exact mem_iUnion.mpr ⟨⟨j,fun eq => Set.disjoint_left.mp disj hx (eq ▸ hj)⟩,hj⟩
  obtain ⟨C,M,U,hU,cover,fix⟩ := Swing.exists_near R G.embedded neg G.compact rest disj
  have mv : GraphMove a b M.first M.last F P :=
    ⟨M.isotopy,⟨U,hU,cover,fun t => fix t⟩,(fun t => (M.fixes_vertices t).mono G.vertices_fixed),by
      intro j pos _ _
      have h : j ≠ i := fun eq => neg.not_gt (eq ▸ pos)
      exact ⟨.inl ⟨j,h⟩,rfl,rfl,fun t => M.obstacles t ⟨j,h⟩⟩,M.paths⟩
  refine ⟨C,M,⟨mv⟩,⟨M.embedded G.embedded neg,G.vertices_fixed.trans M.old_vertices,
    G.injective,G.offAxis,G.regular,G.compact,?_,?_⟩,fewer_after_swing M neg⟩
  · intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp (rest hx)
    exact mem_iUnion.mpr ⟨.inl j,hj⟩
  · rintro (j|k) x hx he
    · exact G.touches j x hx he
    · obtain ⟨z,hz,eq⟩ := M.side_subset k he
      have left : LeftInverse (M.isotopy.Hinv 1) (M.isotopy.H 1) := M.isotopy.inv_left 1
      exact (Set.disjoint_left.mp disj hx (left.injective (eq.trans (fix 1 (cover hx)).symm) ▸ hz)).elim

/-- Relative polygonal Alexander braiding of an entire finite directed graph.
The conclusion keeps a common neighborhood of the protected saddle and takes
each original oriented edge to an explicitly forward-directed polygonal path. -/
theorem braid_marked_graph {ι : Type u} [Finite ι] {a b : ι → R3} {F P : Set R3}
    (G : MarkedGraph a b F P) : Braided a b F P := by
  classical
  suffices aux : ∀ n : ℕ, ∀ {κ : Type u} [Finite κ] {c d : κ → R3}, MarkedGraph c d F P →
      Nat.card (BadEdges c d) = n → Braided c d F P by exact aux _ G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro κ _ c d marked count
    obtain ⟨a',b',⟨regularMove⟩,good,regular,le⟩ := marked.to_regular
    apply regularMove.pull
    by_cases forward : ∀ j, ForwardEdge (a' j) (b' j)
    · refine ⟨Lib.PolygonRounding.identityIsotopy,univ,isOpen_univ,subset_univ _,
        fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ _ _ _ _ => rfl,fun j => ?_⟩
      change PositivePath (a' j) (b' j) (id '' _)
      rw [image_id]
      exact .step ⟨forward j,rfl⟩
    · obtain ⟨j,hj⟩ := not_forall.mp forward
      have neg := lt_of_le_of_ne (le_of_not_gt hj) (regular.turn_ne_zero good.embedded j)
      obtain ⟨C,M,⟨move⟩,next,lt⟩ := good.remove_negative regular j neg
      exact move.pull (ih _ ((lt_of_lt_of_le lt le).trans_eq count) next rfl)

/-- With no marked subgraph, an arbitrary finite oriented embedded polygonal
graph admits a simultaneous positive angular braiding of all of its edges. -/
theorem braid_graph {ι : Type*} [Finite ι] {a b : ι → R3} (E : EmbeddedEdges a b) :
    ∃ Φ : TopAmbientIsotopy, ∀ i, PositivePath (Φ.H 1 (a i)) (Φ.H 1 (b i)) (Φ.H 1 '' segment ℝ (a i) (b i)) := by
  have one : Regular ({0} : Set Plane) := by
    constructor
    · simp
    · intro p hp A hA B hB C hC _ _ _
      have singleton (L : Flat) (h : L ∈ secants ({0} : Set Plane)) : L = line[ℝ,(0:Plane),0] := by
        obtain ⟨x,hx,y,hy,rfl⟩ := mem_secants.mp h
        rw [mem_singleton_iff.mp hx,mem_singleton_iff.mp hy]
      exact Or.inl ((singleton _ hA).trans (singleton _ hB).symm)
  have marked : MarkedGraph a b ∅ ∅ :=
    ⟨E,empty_subset _,by simp,by simp,by simpa using one,isCompact_empty,empty_subset _,by simp⟩
  obtain ⟨Φ,_,_,_,_,_,_,result⟩ := braid_marked_graph marked
  exact ⟨Φ,result⟩


end
end Submission.Lib.RelativeGraphBraiding
