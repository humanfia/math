-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/TorusCurves/CyclicIntercalation.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.CyclicDomain

/-! A circle disjoint from the cut circle has a unique lift strictly between
the two boundary disks of the chosen fundamental region. -/

noncomputable section

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.CyclicPlane.LiftedDisk

open Set Metric Function Topology Bornology Real Submission.Lib.SquareTubeGeometry

variable {f h : C(Square,Torus)}

theorem not_subset_interior (d : LiftedDisk f) (k : ℤ) : ¬d.region k ⊆ interior (d.region k) := by
  let z : Square := ⟨(1,0),by simp [Prod.norm_def]⟩
  have hr : (shift k (d.curve z)).val ∈ frontier (d.region k) := d.frontier_region k ▸ mem_range_self z
  exact fun sub => hr.2 (sub ((d.compact_region k).isClosed.frontier_subset hr))

theorem translate_inclusion (d : LiftedDisk f) (e : LiftedDisk h) {i j : ℤ} (k : ℤ)
    (inc : d.region i ⊆ interior (e.region j)) :
    d.region (i+k) ⊆ interior (e.region (j+k)) := by
  rw [d.region_add,e.region_add,← (dilate k).image_interior]
  exact image_mono inc

/-- A specified disjoint curve has one representative strictly inside the
annular region between two consecutive lifts of the cut curve. -/
theorem intercalate (d : LiftedDisk f) (e : LiftedDisk h) (hi : Injective h)
    (dis : Disjoint (range f) (range h)) :
    ∃! i : ℤ, d.region 0 ⊆ interior (e.region i) ∧ e.region i ⊆ interior (d.region 1) := by
  obtain ⟨a,ha⟩ := d.contains_compact (e.compact_region 0)
  have sub : e.region (-(a:ℤ)) ⊆ interior (d.region 0) := by
    simpa only [zero_add,add_neg_cancel] using e.translate_inclusion d (-(a:ℤ)) ha
  obtain ⟨b,hb⟩ := e.contains_compact (d.compact_region 0)
  let P (k : ℤ) := d.region 0 ⊆ interior (e.region k)
  obtain ⟨v,hv,least⟩ := Int.exists_least_of_bdd (P := P) ⟨-(a:ℤ),fun i ii =>
    le_of_not_gt (fun less => d.not_subset_interior 0
      (ii.trans (interior_subset.trans ((e.nested hi less).trans (interior_subset.trans sub)))))⟩ ⟨b,hb⟩
  have prev : e.region (v-1) ⊆ interior (d.region 0) :=
    (d.compare e 0 (v-1) (d.disjoint_other e dis 0 (v-1))).resolve_left
      (fun ok => (show v-1 < v by omega).not_ge (least _ ok))
  have next : e.region v ⊆ interior (d.region 1) := by
    simpa only [sub_add_cancel,zero_add] using e.translate_inclusion d 1 prev
  refine ⟨v,⟨hv,next⟩,fun j hj => ?_⟩
  by_contra ne
  have lt : v < j := lt_of_le_of_ne (least j hj.1) (Ne.symm ne)
  have dlow : d.region 1 ⊆ interior (e.region (v+1)) := by
    simpa only [zero_add] using d.translate_inclusion e 1 hv
  have mono : e.region (v+1) ⊆ e.region j := by
    rcases (show v+1 ≤ j by omega).eq_or_lt with eq | low
    · rw [eq]
    · exact (e.nested hi low).trans interior_subset
  exact d.not_subset_interior 1 (dlow.trans (interior_subset.trans (mono.trans hj.2)))

/-- Put the selected embedded lift into the closed fundamental region with both
of its boundary circles excluded. -/
def innerCurve (d : LiftedDisk f) (e : LiftedDisk h) (i : ℤ)
    (lo : d.region 0 ⊆ interior (e.region i)) (up : e.region i ⊆ interior (d.region 1)) :
    C(Square,d.domain) where
  toFun z := ⟨(shift i (e.curve z)).val,by
    have fr : (shift i (e.curve z)).val ∈ frontier (e.region i) := e.frontier_region i ▸ mem_range_self z
    exact ⟨interior_subset (up ((e.compact_region i).isClosed.frontier_subset fr)),
      fun low => fr.2 (lo (interior_subset low))⟩⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have eq : (fun z => (shift i (e.curve z)).val) = (fun z => dilate i (e.curve z).val) :=
      funext fun z => shift_value i (e.curve z)
    rw [eq]
    exact (dilate i).continuous.comp (continuous_subtype_val.comp e.curve.continuous)

theorem projects_innerCurve (d : LiftedDisk f) (e : LiftedDisk h) {i : ℤ}
    (lo : d.region 0 ⊆ interior (e.region i)) (up : e.region i ⊆ interior (d.region 1)) :
    d.projection.comp (d.innerCurve e i lo up) = h :=
  ContinuousMap.ext fun z => (quotient_shift i (e.curve z)).trans (e.projects z)

theorem innerCurve_off_rims (d : LiftedDisk f) (e : LiftedDisk h) {i : ℤ}
    (lo : d.region 0 ⊆ interior (e.region i)) (up : e.region i ⊆ interior (d.region 1)) (z : Square) :
    (d.innerCurve e i lo up z).val ∉ frontier (d.region 0) ∪ frontier (d.region 1) := by
  have fr : (shift i (e.curve z)).val ∈ frontier (e.region i) := e.frontier_region i ▸ mem_range_self z
  rintro (a|b)
  · exact fr.2 (lo ((d.compact_region 0).isClosed.frontier_subset a))
  · exact b.2 (up ((e.compact_region i).isClosed.frontier_subset fr))

end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.CyclicPlane.LiftedDisk
