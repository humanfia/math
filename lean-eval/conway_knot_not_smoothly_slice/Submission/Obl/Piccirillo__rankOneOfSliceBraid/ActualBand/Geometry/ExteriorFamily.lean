-- Adapted from this LOT tree, o011/x0328 at 573ba9e, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Geometry/ExteriorFamily.lean.
-- Adapted from o108/x0322 964a44b, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/Geometry/ExteriorFamily.lean.
-- Adapted from this LOT tree, o030 at 508f422, Submission/Obl/Piccirillo__bandsOfPlanarRibbon/ExteriorFamily.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.ActualBand.Geometry.ArcClearance

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.ExteriorArcs

open Set Metric Function LeanEval.KnotTheory
open Submission.Lib.KnotMotion Submission.Obl.Piccirillo__inscribedPolygonRoundings
open scoped NNReal unitInterval
noncomputable section

/-- Simultaneous polygonal approximation of a family of compact exterior arcs.
It preserves both endpoints of every arc, fixes a prescribed marked subset
even where it touches the arcs, and uses one ambient isotopy for the whole family. -/
theorem polygonalize_family {ι : Type*} (J : ι → Knot) (a b : ι → ℝ)
    (hab : ∀ i, a i < b i) (proper : ∀ i, b i < a i+period) (S : Set R3)
    (clear : ∀ i, Clearance (J i) (a i) (b i)
      (S ∪ ⋃ j : {j : ι // j ≠ i}, (J j.val).curve '' Icc (a j.val) (b j.val)))
    (η : ℝ≥0) (hη : 0 < η) :
    ∃ (P : ι → PLKnot) (offset slope : ι → R3) (H : TopAmbientIsotopy),
      let q (i : ι) (t : ℝ) := parameter (P i) t - (offset i + (t-a i) • slope i)
      (∀ i, q i (a i) = (J i).curve (a i) ∧ q i (b i) = (J i).curve (b i) ∧
        LipschitzWith η (q i-(J i).curve)) ∧
      (∀ u : unitInterval, EqOn (H.H u) id S) ∧
      ∀ u : unitInterval, ∀ i t, t ∈ Icc (a i) (b i) →
        H.H u ((J i).curve t) = (J i).curve t + (u:ℝ) • (q i t-(J i).curve t) := by
  classical
  let L := lipschitzExtensionConstant R3
  let c : ℝ≥0 := (2*(L+1))⁻¹
  let k : ℝ≥0 := c/2
  have hc : 0 < c := inv_pos.mpr (by positivity)
  have hk : 0 < k := div_pos hc (by norm_num)
  have kle : k ≤ c := div_le_self c.2 (by norm_num)
  have small : L*c ≤ (1/2 : ℝ≥0) := by
    rw [show L*c = L/(2*(L+1)) from (div_eq_mul_inv ..).symm,div_le_iff₀ (by positivity)]
    ring_nf
    simp
  choose P offset slope left right lip within sep using fun i =>
    controlled_arc (J i) (hab i) (proper i) _ (clear i) η k hη hk
  let W (i : ι) (t : ℝ) := parameter (P i) t-(offset i+(t-a i) • slope i)-(J i).curve t
  let T := Σ i : ι, ↥(Icc (a i) (b i))
  let f : T ⊕ ↥S → R3 := Sum.elim (fun t => (J t.1).curve t.2) Subtype.val
  let e : T ⊕ ↥S → R3 := Sum.elim (fun t => W t.1 t.2) (fun _ => 0)
  have other {i j : ι} (ne : j ≠ i) (s : ↥(Icc (a i) (b i))) (t : ↥(Icc (a j) (b j))) :
      ‖W i s‖ ≤ k*dist ((J i).curve s) ((J j).curve t) :=
    sep i s s.2 _ (Or.inr (mem_iUnion_of_mem ⟨j,ne⟩ (mem_image_of_mem _ t.2)))
  have fixed (s : T) (z : ↥S) : ‖W s.1 s.2‖ ≤ c*dist ((J s.1).curve s.2) z :=
    (sep _ s.2 s.2.2 z (Or.inl z.2)).trans (mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ c from kle) dist_nonneg)
  have bd : ∀ x y, dist (e x) (e y) ≤ c*dist (f x) (f y) := by
    rintro (⟨i,s⟩|x) (⟨j,t⟩|y)
    · change dist (W i s) (W j t) ≤ c*dist ((J i).curve s) ((J j).curve t)
      by_cases eq : i=j
      · subst j
        exact (within i s s.2 t t.2).trans (mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ c from kle) dist_nonneg)
      · have a₁ := other (Ne.symm eq) s t
        have a₂ := other eq t s
        rw [dist_comm ((J j).curve _)] at a₂
        calc
          _ ≤ ‖W i s‖ + ‖W j t‖ := by simpa only [dist_zero_right,dist_zero_left] using dist_triangle (W i s) 0 (W j t)
          _ ≤ _ := (add_le_add a₁ a₂).trans_eq (by
            change ((c/2:ℝ≥0):ℝ)*_+((c/2:ℝ≥0):ℝ)*_ = (c:ℝ)*_
            push_cast; ring)
    · change dist (W i s) 0 ≤ _; rw [dist_zero_right]; exact fixed ⟨i,s⟩ y
    · change dist 0 (W j t) ≤ c*dist x.val ((J j).curve t)
      rw [dist_zero_left,dist_comm x.val]; exact fixed ⟨j,t⟩ x
    · change dist (0:R3) 0 ≤ _; rw [dist_self]; positivity
  obtain ⟨H,hH⟩ := Submission.Lib.RelativeGraphBraiding.motion_of_displacement_bound f e c small bd
  refine ⟨P,offset,slope,H,fun i => ⟨left i,right i,lip i⟩,?_,fun u i t ht => hH u (.inl ⟨i,⟨t,ht⟩⟩)⟩
  intro u z hz
  simpa only [f,e,Sum.elim_inr,smul_zero,add_zero,id_eq] using hH u (.inr ⟨z,hz⟩)

/-- For disjoint closed exterior arcs only the actual marked patch requires
a clearance check. The other arcs stay a positive distance away. -/
theorem polygonalize_disjoint {ι : Type*} [Finite ι] (J : ι → Knot) (a b : ι → ℝ)
    (hab : ∀ i, a i < b i) (proper : ∀ i, b i < a i+period) (S : Set R3)
    (clear : ∀ i, Clearance (J i) (a i) (b i) S)
    (apart : Pairwise fun i j => Disjoint ((J i).curve '' Icc (a i) (b i)) ((J j).curve '' Icc (a j) (b j)))
    (η : ℝ≥0) (hη : 0 < η) :
    ∃ (P : ι → PLKnot) (offset slope : ι → R3) (H : TopAmbientIsotopy),
      let q (i : ι) (t : ℝ) := parameter (P i) t - (offset i + (t-a i) • slope i)
      (∀ i, q i (a i) = (J i).curve (a i) ∧ q i (b i) = (J i).curve (b i) ∧
        LipschitzWith η (q i-(J i).curve)) ∧
      (∀ u : unitInterval, EqOn (H.H u) id S) ∧
      ∀ u : unitInterval, ∀ i t, t ∈ Icc (a i) (b i) →
        H.H u ((J i).curve t) = (J i).curve t + (u:ℝ) • (q i t-(J i).curve t) := by
  apply polygonalize_family J a b hab proper S _ η hη
  intro i
  let other := ⋃ j : {j : ι // j ≠ i}, (J j.val).curve '' Icc (a j.val) (b j.val)
  have closed : IsClosed other := isClosed_iUnion_of_finite fun j =>
    (isCompact_Icc.image (J j.val).smooth.continuous).isClosed
  have dis : Disjoint ((J i).curve '' Icc (a i) (b i)) other :=
    disjoint_iUnion_right.mpr fun j => apart j.2.symm
  obtain ⟨C,hC⟩ := clear i
  obtain ⟨D,hD⟩ := clearance_of_local (J := J i) (a := a i) (b := b i) (S := other)
    (fun s hs => clearAt_of_misses closed (disjoint_left.mp dis (mem_image_of_mem _ hs)))
  refine ⟨max C D,?_⟩
  rintro t ht z (hz|hz)
  · exact (hC t ht z hz).trans (mul_le_mul_of_nonneg_right (show (C:ℝ) ≤ max C D from le_max_left ..) dist_nonneg)
  · exact (hD t ht z hz).trans (mul_le_mul_of_nonneg_right (show (D:ℝ) ≤ max C D from le_max_right ..) dist_nonneg)

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.ExteriorArcs
