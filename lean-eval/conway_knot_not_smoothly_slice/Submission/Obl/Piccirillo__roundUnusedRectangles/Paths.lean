-- From o045, branch x0112 at 1ed384f, Submission/Obl/Piccirillo__matchSplitRims/Paths.lean.
import Submission.Obl.Piccirillo__exciseMinimaOfMorseDisk.Projection
import Submission.Lib.PolygonPresentations

namespace Submission.Obl.Piccirillo__roundUnusedRectangles

open LeanEval.KnotTheory Function Set MeasureTheory Metric
open Submission.Lib.PolygonMotion
open scoped Topology

/-- All the lines through a point and a given subset of three-space. -/
def sightLines (x : R3) (S : Set R3) : Set R3 := {p | ∃ z ∈ S, ∃ t : ℝ, p = x + t • (z-x)}

/-- The directions from any point to a smooth curve sweep out a null set in three-space. -/
def NullCones (S : Set R3) : Prop := ∀ x, volume (sightLines x S) = 0

theorem NullCones.mono {S T : Set R3} (ht : NullCones T) (hs : S ⊆ T) : NullCones S := by
  intro x
  apply measure_mono_null _ (ht x)
  rintro _ ⟨z,hz,t,e⟩
  exact ⟨z,hs hz,t,e⟩

theorem NullCones.iUnion {ι : Type*} [Countable ι] {S : ι → Set R3}
    (h : ∀ i, NullCones (S i)) : NullCones (⋃ i, S i) := by
  intro x
  apply measure_mono_null _ (measure_iUnion_null (fun i => h i x))
  rintro _ ⟨z,hz,t,e⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hz
  exact mem_iUnion.mpr ⟨i,z,hi,t,e⟩

theorem nullCones_range {u : ℝ → R3} (h : Differentiable ℝ u) : NullCones (range u) := by
  intro x
  let F (z : ℝ × ℝ) := x + z.1 • (u z.2 - x)
  have hf : Differentiable ℝ F := by dsimp [F]; fun_prop
  apply measure_mono_null _ (Piccirillo__exciseMinimaOfMorseDisk.null_planar_image
    (s := univ) (fun z _ => hf z))
  rintro _ ⟨_,⟨s,rfl⟩,t,rfl⟩
  exact ⟨(t,s),mem_univ _,rfl⟩

theorem nullCones_polygon (P : PLKnot) : NullCones P.image := by
  let e (i : ℤ) (s : ℝ) := vertex P i + s • edgeVelocity P i
  apply (NullCones.iUnion (S := fun i => range (e i))
    (fun i => nullCones_range (by dsimp [e]; fun_prop))).mono
  rintro _ ⟨s,_,rfl⟩
  exact mem_iUnion.mpr ⟨⌊s⌋,Int.fract s,(pl_floor P s).symm⟩

private theorem segment_avoids {x z : R3} {S : Set R3}
    (hx : x ∉ S) (hz : z ∉ sightLines x S) : segment ℝ x z ⊆ Sᶜ := by
  rw [segment_eq_image']
  rintro _ ⟨t,_,rfl⟩ h
  by_cases ht : t = 0
  · exact hx (by simpa [ht] using h)
  · apply hz
    exact ⟨_,h,t⁻¹,by simp [smul_smul, ht]⟩

private theorem joinedIn_convex_diff {B S : Set R3} (hB : IsOpen B) (hcv : Convex ℝ B)
    (hS : NullCones S) {x y : R3} (hx : x ∈ B \ S) (hy : y ∈ B \ S) :
    JoinedIn (B \ S) x y := by
  have hn := measure_union_null (hS x) (hS y)
  have hd : Dense (sightLines x S ∪ sightLines y S)ᶜ :=
    interior_eq_empty_iff_dense_compl.mp (volume.interior_eq_empty_of_null hn)
  obtain ⟨z,hzB,hz⟩ := hd.inter_open_nonempty B hB ⟨x,hx.1⟩
  have hseg {w : R3} (hw : w ∈ B \ S) (hz' : z ∉ sightLines w S) :
      JoinedIn (B \ S) w z :=
    JoinedIn.of_segment_subset (subset_inter (hcv.segment_subset hw.1 hzB) (segment_avoids hw.2 hz'))
  exact (hseg hx (fun h => hz (Or.inl h))).trans (hseg hy (fun h => hz (Or.inr h))).symm

/-- Removing a countable union of smooth curves preserves paths between points of a connected
open set. Inside a small ball two segments suffice, by choosing their common endpoint off the
two null cones. -/
theorem joinedIn_diff {U S : Set R3} (hU : IsOpen U) (hu : IsPreconnected U)
    (hS : NullCones S) {x y : R3} (hx : x ∈ U \ S) (hy : y ∈ U \ S) : JoinedIn (U \ S) x y := by
  let C := pathComponentIn (U \ S) x
  have hd : Dense Sᶜ := by
    apply interior_eq_empty_iff_dense_compl.mp
    apply volume.interior_eq_empty_of_null (measure_mono_null _ (hS 0))
    intro p hp
    exact ⟨p,hp,1,by simp⟩
  have loc {p : R3} (h : p ∈ U ∩ closure C) :
      ∃ r > 0, ball p r ⊆ U ∧ ball p r \ S ⊆ C := by
    obtain ⟨r,hr,hrU⟩ := isOpen_iff.mp hU p h.1
    obtain ⟨a,ha,haC⟩ := mem_closure_iff.mp h.2 _ isOpen_ball (mem_ball_self hr)
    refine ⟨r,hr,hrU,?_⟩
    intro b hb
    have hxb : JoinedIn (U \ S) x a := haC
    exact hxb.trans ((joinedIn_convex_diff isOpen_ball (convex_ball p r) hS
      ⟨ha,hxb.target_mem.2⟩ hb).mono (sdiff_subset_sdiff_left hrU))
  have ho : IsOpen (U ∩ closure C) := by
    apply isOpen_iff.mpr
    intro p hp
    obtain ⟨r,hr,hU',hC⟩ := loc hp
    refine ⟨r,hr,fun z hz => ⟨hU' hz,?_⟩⟩
    apply _root_.mem_closure_iff.mpr
    intro W hW hzW
    obtain ⟨a,⟨haW,hab⟩,haS⟩ := hd.inter_open_nonempty (W ∩ _) (hW.inter isOpen_ball) ⟨z,hzW,hz⟩
    exact ⟨a,haW,hC ⟨hab,haS⟩⟩
  have hxC : x ∈ closure C := subset_closure (JoinedIn.refl hx : x ∈ C)
  have hsub := hu.subset_left_of_subset_union ho isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left (inter_subset_right (s := U) (t := closure C)))
    (fun p hp => by by_cases h : p ∈ closure C; exact Or.inl ⟨hp,h⟩; exact Or.inr h)
    ⟨x,hx.1,hx.1,hxC⟩
  obtain ⟨r,hr,_,hC⟩ := loc (hsub hy.1)
  exact hC ⟨mem_ball_self hr,hy.2⟩

theorem polygon_compl_preconnected (P : PLKnot) : IsPreconnected P.imageᶜ := by
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  have h : JoinedIn P.imageᶜ x y := by
    apply (joinedIn_convex_diff isOpen_univ (convex_univ (𝕜 := ℝ)) (nullCones_polygon P)
      (show x ∈ univ \ P.image from ⟨mem_univ _, hx⟩)
      (show y ∈ univ \ P.image from ⟨mem_univ _, hy⟩)).mono
    exact fun _ h => h.2
  exact ⟨pathComponentIn P.imageᶜ x, pathComponentIn_subset, JoinedIn.refl hx, h,
    (isPathConnected_pathComponentIn hx).isConnected.isPreconnected⟩

end Submission.Obl.Piccirillo__roundUnusedRectangles
