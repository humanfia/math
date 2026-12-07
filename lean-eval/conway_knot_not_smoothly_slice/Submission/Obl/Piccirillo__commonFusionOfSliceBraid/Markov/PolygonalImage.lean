import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.MotionSubdivision
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.PolygonalEquivalence

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks

open Set Function AffineMap LeanEval.KnotTheory Lib.PolygonalMoves Lib.OrientedPolygonMoves Lib.OrientedBraidClosure
open Piccirillo__mapTriangleMoveThroughFinitePL (trace trace_single trace_append image_eq_trace)
open Piccirillo__triangleMovesOfFinitePLLinkMap (WalkMap subdivideEdge carrier component_subset carries_simple image_carries
  WalkMap.closed WalkMap.comp WalkMap.append WalkMap.affineEdge carries_cancel)
open Piccirillo__rectangularLinkOfGridReading (finitePL_refl)

/-- Read a polygonal walk wherever the given function has finite affine
subdivisions. Only the image of that walk is prescribed. -/
theorem mapped_walk_on {f : R3 → R3} {D : Set R3} (h : ScaledDisplacementOn f D)
    (v : List R3) (b : R3) (inside : trace v b ⊆ D) :
    ∃ w, v.length ≤ w.length ∧ WalkMap f v b w := by
  have edge : ∀ a b : R3, segment ℝ a b ⊆ D → ∃ w : List R3, 1 ≤ w.length ∧ WalkMap f [a] b w := by
    apply h.segment_induction
    · intro a b _ A eq
      exact ⟨[f a],by simp,.affineEdge eq⟩
    · rintro a b p hp ⟨l,hl,el⟩ ⟨r,hr,er⟩
      exact ⟨l++r,by simp only [List.length_append]; omega,(subdivideEdge hp).comp (el.append (v' := [p]) er)⟩
  induction v with
  | nil => exact ⟨[],le_rfl,OrderIso.refl _,rfl,rfl,fun _ _ => rfl⟩
  | cons a v ih =>
    rw [show a::v = [a]++v from rfl,trace_append,trace_single,union_subset_iff] at inside
    obtain ⟨l,hl,el⟩ := edge a (v.headD b) inside.1
    obtain ⟨r,hr,er⟩ := ih inside.2
    exact ⟨l++r,by simp only [List.length_append,List.length_cons]; omega,el.append (v' := v) er⟩

/-- The image of an oriented link on which an ambient map has finite affine
germs admits an oriented polygonal presentation. -/
theorem polygonal_image_of_germs (f : R3 ≃ₜ R3) {L : Set PLKnot} (hL : IsLink L)
    (germs : ∀ x ∈ carrier L, AffineGerm f x) : ∃ M : Set PLKnot, IsLink M ∧ CarriesLink f L M := by
  classical
  have disp := scaled_displacement_of_germs f f.continuous (carrier_isCompact hL.1) germs
  have chooseP (p : L) : ∃ Q : PLKnot, Carries f (loop p.val) (loop Q) := by
    obtain ⟨w,len,eq⟩ := mapped_walk_on disp p.val.vertices (p.val.vertices.headD 0)
      ((image_eq_trace p.val) ▸ component_subset p.2)
    exact ⟨⟨w,p.val.three_le.trans len⟩,WalkMap.closed eq⟩
  choose Q maps using chooseP
  let _ := hL.1.fintype
  refine ⟨range Q,⟨finite_range _,?_,?_⟩,fun p hp => ⟨Q ⟨p,hp⟩,mem_range_self _,maps ⟨p,hp⟩⟩,?_⟩
  · rintro _ ⟨p,rfl⟩
    exact carries_simple f.injective (maps p) (hL.2.1 p.val p.2)
  · rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩ ne
    rw [←image_carries (maps p),←image_carries (maps q)]
    exact disjoint_image_of_injective f.injective (hL.2.2 p.2 q.2 (fun eq => ne (congrArg Q (Subtype.ext eq))))
  · rintro _ ⟨p,rfl⟩
    exact ⟨p.val,p.2,maps p⟩

/-- Two positive polygonal readings of the same ambient image differ by a
reparametrization and hence define the same oriented polygonal class. -/
theorem same_polygonal_reading {f : R3 → R3} {L X Y : Set PLKnot} (hx : CarriesLink f L X) (hy : CarriesLink f L Y) :
    PolygonalEquivalence X Y := by
  refine ⟨Homeomorph.refl _,finitePL_refl,?_,?_⟩
  · intro p hp
    obtain ⟨u,hu,pu⟩ := hx.2 p hp
    obtain ⟨q,hq,uq⟩ := hy.1 u hu
    exact ⟨q,hq,carries_cancel pu uq⟩
  · intro q hq
    obtain ⟨u,hu,uq⟩ := hy.2 q hq
    obtain ⟨p,hp,pu⟩ := hx.1 u hu
    exact ⟨p,hp,carries_cancel pu uq⟩

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks
