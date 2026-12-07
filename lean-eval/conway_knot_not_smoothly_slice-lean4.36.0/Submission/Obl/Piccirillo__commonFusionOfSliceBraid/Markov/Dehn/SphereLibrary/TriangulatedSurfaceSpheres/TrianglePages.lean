-- Adapted from this LOT tree, o022/x0272 at 891cb6e, Submission/Lib/TriangulatedSurfaceSpheres/TrianglePages.lean.
-- Adapted from: here:o022
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.PlaneFacts
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.SurfaceDomain

open Submission.Lib.LiftedPolyhedra Submission.Lib.LiftedPolyhedra.MarkedWeights

open Set Function Topology

open Submission.Lib
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.MarkedWeights

variable {V : Type} [Fintype V] [DecidableEq V] {C : Finset (Finset V)}

/-- Each neighborhood of a point of a face contains points in that same face
with a prescribed vertex coordinate strictly positive. -/
theorem open_meets_face_star {s : Finset V} (hs : s ∈ C) {k : V} (hk : k ∈ s)
    {U : Set (body C)} (op : IsOpen U) {w : body C} (wu : w ∈ U) (ws : w.val ∈ face s) :
    ∃ z ∈ U, z.val ∈ face s ∧ 0 < z.val k := by
  obtain ⟨O,oo,hO⟩ := isOpen_induced_iff.mp op
  have wo : w.val ∈ O := hO.symm.subset wu
  have cl : w.val ∈ closure (openSegment ℝ w.val (point k)) :=
    segment_subset_closure_openSegment (left_mem_segment ..)
  obtain ⟨z,zo,hz⟩ := mem_closure_iff.mp cl O oo wo
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := hz
  have faceZ := convex_face s ws (point_mem hk) ha.le hb.le hab
  let Z : body C := ⟨_,mem_iUnion₂.mpr ⟨s,hs,faceZ⟩⟩
  refine ⟨Z,hO.subset zo,faceZ,?_⟩
  change 0 < a * w.val k + b * point k k
  rw [show point k k = 1 by simp [point],mul_one]
  exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le (ws.1.1 k)) hb

noncomputable def threeWeights (a b c : V) (r s t : ℝ) : V → ℝ :=
  r • point a + s • point b + t • point c

theorem threeWeights_mem (a b c : V) {r s t : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (one : r+s+t=1) : threeWeights a b c r s t ∈ face {a,b,c} := by
  classical
  refine ⟨⟨fun i => ?_,?_⟩,fun i hi => ?_⟩
  · change 0 ≤ r * point a i + s * point b i + t * point c i
    have pos (j : V) : 0 ≤ point j i := by simp [point]; split <;> norm_num
    exact add_nonneg (add_nonneg (mul_nonneg hr (pos _)) (mul_nonneg hs (pos _))) (mul_nonneg ht (pos _))
  · simpa [threeWeights,Pi.add_apply,Pi.smul_apply,point,mul_ite,Finset.sum_add_distrib] using! one
  · simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi
    simp [threeWeights,point,hi.1,hi.2.1,hi.2.2]

noncomputable def edgeMid (a b : V) : V → ℝ := (1/2:ℝ) • point a + (1/2:ℝ) • point b

theorem edgeMid_mem {s : Finset V} {a b : V} (ha : a ∈ s) (hb : b ∈ s) : edgeMid a b ∈ face s :=
  convex_face s (point_mem ha) (point_mem hb) (by norm_num) (by norm_num) (by norm_num)

private def pageDomain : Set (ℝ × ℝ) := {x | 0 < x.1 ∧ x.1 + |x.2| < 1}

private theorem pageDomain_open : IsOpen pageDomain := by
  change IsOpen ({z : ℝ × ℝ | 0 < z.1} ∩ {z : ℝ × ℝ | z.1 + |z.2| < 1})
  exact (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt (continuous_fst.add continuous_snd.abs) continuous_const)

private noncomputable def twoPages (a b c d : V) (z : ℝ × ℝ) : V → ℝ :=
  threeWeights a b c (1-z.1-|z.2|) z.1 (max z.2 0) + max (-z.2) 0 • point d

omit [Fintype V] in
private theorem continuous_twoPages (a b c d : V) : Continuous (twoPages a b c d) :=
  ((((continuous_const.sub continuous_fst).sub continuous_snd.abs).smul continuous_const).add
    (continuous_fst.smul continuous_const) |>.add ((continuous_snd.max continuous_const).smul continuous_const)).add
    ((continuous_snd.neg.max continuous_const).smul continuous_const)

private theorem twoPages_in (a b c d : V) (hc : {a,b,c} ∈ C) (hd : {a,b,d} ∈ C)
    (z : ℝ × ℝ) (hz : z ∈ pageDomain) : twoPages a b c d z ∈ body C := by
  have lr : 0 ≤ 1-z.1-|z.2| := by linarith [hz.2]
  by_cases hp : 0 ≤ z.2
  · have v := threeWeights_mem a b c lr hz.1.le hp (by rw [abs_of_nonneg hp]; ring)
    exact mem_iUnion₂.mpr ⟨_,hc,by simpa only [twoPages,max_eq_left hp,max_eq_right (neg_nonpos.mpr hp),zero_smul,add_zero] using! v⟩
  · have hp' := le_of_not_ge hp
    have v := threeWeights_mem a b d lr hz.1.le (neg_nonneg.mpr hp') (by rw [abs_of_nonpos hp']; ring)
    exact mem_iUnion₂.mpr ⟨_,hd,by simpa only [twoPages,threeWeights,max_eq_right hp',max_eq_left (neg_nonneg.mpr hp'),zero_smul,add_zero] using! v⟩

/-- Two triangles sharing an edge already fill an open surface neighborhood
of its midpoint, excluding the germ of any third incident triangle. -/
theorem two_pages_exhaust [PlaneFacts] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) (body C)]
    {a b c d : V} (ab : a ≠ b) (ca : c ≠ a) (cb : c ≠ b) (da : d ≠ a) (db : d ≠ b)
    (cd : c ≠ d) (hc : {a,b,c} ∈ C) (hd : {a,b,d} ∈ C)
    {s : Finset V} (hs : s ∈ C) (as' : a ∈ s) (bs : b ∈ s) : s ⊆ {a,b,c,d} := by
  classical
  let := pair_plane_chart
  let f (z : pageDomain) : body C := ⟨twoPages a b c d z.val,twoPages_in a b c d hc hd z.val z.property⟩
  have cf : Continuous f := ((continuous_twoPages ..).comp continuous_subtype_val).subtype_mk _
  have coords (z : pageDomain) : (f z).val b = z.val.1 ∧ (f z).val c - (f z).val d = z.val.2 := by
    change twoPages a b c d z.val b = _ ∧ twoPages a b c d z.val c - twoPages a b c d z.val d = _
    constructor
    · simp [twoPages,threeWeights,point,Ne.symm ab,Ne.symm cb,Ne.symm db]
    · simp only [twoPages,threeWeights,Pi.add_apply,Pi.smul_apply,smul_eq_mul,point,
        ite_eq_right ca,ite_eq_right cb,ite_eq_right da,ite_eq_right db,ite_eq_right cd,ite_eq_right (Ne.symm cd),ite_true,
        mul_one,mul_zero,zero_add,add_zero]
      rcases le_total 0 z.val.2 with le | le
      · rw [max_eq_left le,max_eq_right (neg_nonpos.mpr le),sub_zero]
      · rw [max_eq_right le,max_eq_left (neg_nonneg.mpr le),zero_sub,neg_neg]
  have inj : Injective f := by
    intro z w eq
    apply Subtype.ext
    apply Prod.ext
    · rw [← (coords z).1,eq,(coords w).1]
    · rw [← (coords z).2,eq,(coords w).2]
  have op := open_range_surface pageDomain_open f cf inj
  let z₀ : pageDomain := ⟨(1/2,0),by constructor <;> norm_num⟩
  have mid : (f z₀).val = edgeMid a b := by
    change twoPages a b c d (1/2,0) = edgeMid a b
    norm_num [twoPages,threeWeights,edgeMid]
  intro k hk
  by_contra hn
  obtain ⟨w,⟨z,rfl⟩,_,pos⟩ := open_meets_face_star hs hk op (mem_range_self z₀) (mid ▸ edgeMid_mem as' bs)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hn
  change 0 < twoPages a b c d z.val k at pos
  simp [twoPages,threeWeights,point,hn.1,hn.2.1,hn.2.2.1,hn.2.2.2] at pos

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.MarkedWeights
