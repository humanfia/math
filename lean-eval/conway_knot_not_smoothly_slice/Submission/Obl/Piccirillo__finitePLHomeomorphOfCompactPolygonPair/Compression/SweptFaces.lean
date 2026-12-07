-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/SweptFaces.lean.
import Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL.Expansion
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.TriangleMoves

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open LeanEval.KnotTheory Function Set AffineMap
open Submission.Lib.KnotMotion Submission.Lib.PolygonalMoves
open Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL

/-- The closed triangles of a move certificate may also be segments or points. -/
def TriangleFamily (F : Finset (Set R3)) : Prop :=
  ∀ D ∈ F, ∃ a b c, D = disk a b c

def faceUnion (F : Finset (Set R3)) : Set R3 := ⋃ D ∈ F, D

theorem subset_faceUnion {D : Set R3} {F : Finset (Set R3)} (h : D ∈ F) : D ⊆ faceUnion F :=
  fun _ hx => mem_iUnion₂.mpr ⟨D,h,hx⟩

theorem faceUnion_mono {F G : Finset (Set R3)} (h : F ⊆ G) : faceUnion F ⊆ faceUnion G := by
  intro x hx
  obtain ⟨D,hD,hxD⟩ := mem_iUnion₂.mp hx
  exact subset_faceUnion (h hD) hxD

theorem TriangleFamily.union {F G : Finset (Set R3)} (h : TriangleFamily F) (g : TriangleFamily G) :
    TriangleFamily (F ∪ G) := by
  classical
  intro D hD
  exact (Finset.mem_union.mp hD).elim (h D) (g D)

/-- The complement of the active triangle only has to stay a polygonal arc. -/
theorem map_of_affine_triangle {f : R3 → R3} {a b c : R3} {C : Set R3}
    (hi : Independent a b c) (hc : Attached C a b c)
    (hinj : InjOn f (disk a b c ∪ C))
    (hpoly : PolyArc (f b) (f a) (f '' C))
    (hface : ∃ A : R3 →ᵃ[ℝ] R3, EqOn f A (disk a b c)) :
    TriangleMove (f '' (side a b ∪ C)) (f '' ((side a c ∪ side c b) ∪ C)) := by
  obtain ⟨A,hA⟩ := hface
  obtain ⟨ha,hb,hcc⟩ := disk_vertices a b c
  obtain ⟨hab,hac,hcb⟩ := disk_sides a b c
  have eqside {x y : R3} (hm : side x y ⊆ disk a b c) : f '' side x y = side (f x) (f y) := by
    rw [image_congr (hA.mono hm), side, image_segment,
      ← hA (hm (left_mem_segment ..)), ← hA (hm (right_mem_segment ..))]
  have eqface : f '' disk a b c = disk (f a) (f b) (f c) := by
    rw [image_congr hA]
    simp [disk,A.image_convexHull,hA ha,hA hb,hA hcc]
  have inj := hinj.mono (subset_union_left (t := C))
  rw [image_union,image_union,image_union,eqside hab,eqside hac,eqside hcb]
  refine move_of_arc hpoly ?_ (fun e => hi.ne (inj ha hb e)) ?_
  · intro y hy hf
    obtain ⟨u,hu,rfl⟩ := hy
    rw [← eqface] at hf
    obtain ⟨v,hv,he⟩ := hf
    have evu := hinj (Or.inl hv) (Or.inr hu) he
    exact (hc u hu (evu ▸ hv)).imp (congrArg f) (congrArg f)
  · apply (embedded_append [f a] [f c] (f b)).2
    refine ⟨embedded_single (fun h => hi.rotate.rotate.ne ((inj ha hcc h).symm)),
      embedded_single (fun h => hi.rotate.ne ((inj hcc hb h).symm)), ?_⟩
    simp only [List.headD_cons, trace_single]
    intro x hx hy
    change x ∈ side (f a) (f c) at hx
    change x ∈ side (f c) (f b) at hy
    rw [← eqside hac] at hx
    rw [← eqside hcb] at hy
    obtain ⟨u,hu,rfl⟩ := hx
    obtain ⟨v,hv,he⟩ := hy
    exact congrArg f (hi.corner u hu (inj (hcb hv) (hac hu) he ▸ hv))

/-- An embedded polygonal arc has a finite list of straight sides. Any map
injective on the arc that carries each of these sides to a polygonal arc
with the same endpoints carries their union to a polygonal arc. -/
theorem polyArc_segment_cover {a b : R3} {C : Set R3} (h : PolyArc a b C) :
    ∃ E : Finset (R3 × R3), (C = ⋃ e ∈ E, side e.1 e.2) ∧ (∀ e ∈ E, e.1 ≠ e.2) ∧
      ∀ f : R3 → R3, InjOn f C →
        (∀ e ∈ E, PolyArc (f e.1) (f e.2) (f '' side e.1 e.2)) →
        PolyArc (f a) (f b) (f '' C) := by
  classical
  induction h with
  | @edge a b hn =>
    exact ⟨{(a,b)},by simp,by simpa using hn,fun f _ hf => hf (a,b) (by simp)⟩
  | @join a b c S T _ _ hmeet hs ht =>
    obtain ⟨F,hF,hnF,hs⟩ := hs
    obtain ⟨G,hG,hnG,ht⟩ := ht
    refine ⟨F ∪ G, ?_, fun e he => (Finset.mem_union.mp he).elim (hnF e) (hnG e), fun f hf he => ?_⟩
    · rw [hF,hG]
      apply Subset.antisymm
      · apply union_subset <;> apply iUnion₂_subset
        · intro e he x hx
          exact mem_iUnion₂.mpr ⟨e,Finset.mem_union_left _ he,hx⟩
        · intro e he x hx
          exact mem_iUnion₂.mpr ⟨e,Finset.mem_union_right _ he,hx⟩
      · apply iUnion₂_subset
        intro e he x hx
        rcases Finset.mem_union.mp he with h | h
        · exact Or.inl (mem_iUnion₂.mpr ⟨e,h,hx⟩)
        · exact Or.inr (mem_iUnion₂.mpr ⟨e,h,hx⟩)
    · rw [image_union]
      apply (hs f (hf.mono subset_union_left) (fun e h => he e (Finset.mem_union_left _ h))).join
        (ht f (hf.mono subset_union_right) (fun e h => he e (Finset.mem_union_right _ h)))
      rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,heq⟩
      exact congrArg f (hmeet x hx (hf (Or.inr hy) (Or.inl hx) heq ▸ hy))

/-- A single move needs one triangular disk and finitely many complementary
edges. The map is only tested for injectivity on their union. -/
theorem triangleMove_faces {S T : Set R3} (h : TriangleMove S T) :
    ∃ F : Finset (Set R3), TriangleFamily F ∧
      ∀ f : R3 → R3, InjOn f (faceUnion F) →
        (∀ D ∈ F, ∃ A : R3 →ᵃ[ℝ] R3, EqOn f A D) →
        Relation.EqvGen TriangleMove (f '' S) (f '' T) := by
  classical
  rcases move_data h with rfl | ⟨a,b,c,C,hi,hC,hatt,rfl,rfl⟩
  · exact ⟨∅,by simp [TriangleFamily],fun _ _ _ => .refl _⟩
  obtain ⟨E,hE,hne,hpoly⟩ := polyArc_segment_cover hC
  let F := insert (disk a b c) (E.image fun e => side e.1 e.2)
  have hd : disk a b c ∈ F := Finset.mem_insert_self ..
  have hedge {e : R3 × R3} (he : e ∈ E) : side e.1 e.2 ∈ F :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ he)
  have hCF : C ⊆ faceUnion F := by
    rw [hE]
    exact iUnion₂_subset fun e he => subset_faceUnion (hedge he)
  refine ⟨F, ?_, fun f hinj hform => .rel _ _ (map_of_affine_triangle hi hatt
    (hinj.mono (union_subset (subset_faceUnion hd) hCF)) (hpoly f (hinj.mono hCF) ?_) (hform _ hd))⟩
  · intro D hD
    rcases Finset.mem_insert.mp hD with rfl | hD
    · exact ⟨a,b,c,rfl⟩
    · obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hD
      exact ⟨e.1,e.2,e.2,by simp [disk,side,convexHull_pair]⟩
  · intro e he
    have hsub := subset_faceUnion (hedge he)
    obtain ⟨A,hA⟩ := hform _ (hedge he)
    have hleft := left_mem_segment ℝ e.1 e.2
    have hright := right_mem_segment ℝ e.1 e.2
    rw [image_congr hA, side, image_segment, ← hA hleft, ← hA hright]
    apply PolyArc.edge
    intro eq
    have eEq := hinj (hsub hleft) (hsub hright) eq
    exact hne e he eEq

/-- Finitely many two-dimensional faces carry an entire chain of triangle
moves. A simplicial injection on the marked faces transports the chain. -/
theorem triangleChain_faces {S T : Set R3} (h : Relation.EqvGen TriangleMove S T) :
    ∃ F : Finset (Set R3), TriangleFamily F ∧
      ∀ f : R3 → R3, InjOn f (faceUnion F) →
        (∀ D ∈ F, ∃ A : R3 →ᵃ[ℝ] R3, EqOn f A D) →
        Relation.EqvGen TriangleMove (f '' S) (f '' T) := by
  classical
  induction h with
  | rel _ _ h => exact triangleMove_faces h
  | refl _ => exact ⟨∅,by simp [TriangleFamily],fun _ _ _ => .refl _⟩
  | symm _ _ _ ih =>
    obtain ⟨F,hF,h⟩ := ih
    exact ⟨F,hF,fun f hi ha => .symm _ _ (h f hi ha)⟩
  | trans _ _ _ _ _ ih₁ ih₂ =>
    obtain ⟨F,hF,h⟩ := ih₁
    obtain ⟨G,hG,g⟩ := ih₂
    have left : F ⊆ F ∪ G := Finset.subset_union_left
    have right : G ⊆ F ∪ G := Finset.subset_union_right
    exact ⟨F ∪ G,hF.union hG,fun f hi ha => .trans _ _ _
      (h f (hi.mono (faceUnion_mono left)) (fun D hD => ha D (left hD)))
      (g f (hi.mono (faceUnion_mono right)) (fun D hD => ha D (right hD)))⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
