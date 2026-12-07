-- Adapted from this LOT tree, o154/9d7b3c7 at 9d7b3c7, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/PageBound.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.EdgePages
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.PlanarNeighborhood
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.ShellFrames

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set Geometry Filter AffineMap LeanEval.KnotTheory
open scoped Topology
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing (Mesh thirds)

/-- A disk in a plane or half-plane chart, through the chart center, forces
the center to be an interior point. The disk covers a surface neighborhood
there by planar invariance of domain. -/
theorem disk_in_shell_chart {S : Set R3} {y : R3} {b : Bool} (chart : ShellPointChart S y b)
    (f : EdgePlane → R3) (cf : Continuous f) {U : Set EdgePlane} {z : EdgePlane}
    (hu : U ∈ 𝓝 z) (inj : InjOn f U) (fz : f z = y) (fit : f '' U ⊆ S) :
    b = false ∧ ∀ᶠ x in 𝓝 y, x ∈ S → x ∈ f '' U := by
  obtain ⟨e,e0,ch⟩ := chart
  have ey : e.symm y = 0 := e.symm_apply_eq.mpr e0.symm
  let read (x : R3) := (e.symm x).1
  have cr : Continuous read := continuous_fst.comp e.symm.continuous
  have lim : Tendsto e.symm (𝓝 y) (𝓝 0) := ey ▸ e.symm.continuous.tendsto y
  let V := {w : R3 | w ∈ S ↔ (e.symm w).2 = 0 ∧ (b = true → 0 ≤ (read w).2)}
  have mv : V ∈ 𝓝 y := by
    filter_upwards [lim.eventually ch] with w hw
    simpa only [V,mem_ofPred_eq,read,e.apply_symm_apply] using hw
  let W := U ∩ f ⁻¹' V
  have tf : Tendsto f (𝓝 z) (𝓝 y) := fz ▸ cf.tendsto z
  have mw : W ∈ 𝓝 z := inter_mem hu (tf.eventually mv)
  have coord {v : EdgePlane} (hv : v ∈ W) :
      (e.symm (f v)).2 = 0 ∧ (b = true → 0 ≤ (read (f v)).2) := hv.2.mp (fit (mem_image_of_mem _ hv.1))
  have compare {u v : R3} (ue : (e.symm u).2 = 0) (ve : (e.symm v).2 = 0) (eq : read u = read v) : u = v :=
    e.symm.injective (Prod.ext eq (ue.trans ve.symm))
  have proj : InjOn (read ∘ f) W := fun x hx v hv eq =>
    inj hx.1 hv.1 (compare (coord hx).1 (coord hv).1 eq)
  have rx : read y = 0 := congrArg Prod.fst ey
  have image := open_plane_image_near (read ∘ f) (cr.comp cf) mw proj
  change (read ∘ f) '' W ∈ 𝓝 (read (f z)) at image
  rw [fz] at image
  refine ⟨?_,?_⟩
  · by_contra! h
    have yes : b = true := by cases b <;> simp_all
    have pos : ∀ᶠ v : EdgePlane in 𝓝 (0:EdgePlane), 0 ≤ v.2 := by
      rw [rx] at image
      filter_upwards [image] with v hv
      obtain ⟨w,hw,rfl⟩ := hv
      exact (coord hw).2 yes
    have cc : Continuous (fun t : ℝ => ((0:ℝ),t)) := continuous_const.prodMk continuous_id
    have impossible : ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ t := (cc.tendsto 0).eventually pos
    obtain ⟨t,lt,ge⟩ := impossible.exists_lt
    exact lt.not_ge ge
  · filter_upwards [cr.continuousAt.tendsto.eventually image,mv] with x hx vx on
    obtain ⟨w,hw,eq⟩ := hx
    exact ⟨w,hw.1,compare (coord hw).1 (vx.mp on).1 eq⟩

/-- Two distinct triangular pages at an open edge point fill a neighborhood
of any ambient surface containing the mesh. No third page or half-plane
chart can occur there. -/
theorem two_pages_exhaust {K : Mesh} {p q r s : R3} (pq : p ≠ q) (hr : r ∈ thirds K p q)
    (hs : s ∈ thirds K p q) (rs : r ≠ s) {t : ℝ} (ht : t ∈ Ioo 0 1)
    {S : Set R3} (sub : K.space ⊆ S) {b : Bool} (chart : ShellPointChart S (lineMap p q t) b) :
    b = false ∧ thirds K p q ⊆ {r,s} := by
  classical
  obtain ⟨f,U,z,cf,ou,inj,hz,center,fit⟩ := disk_of_two_thirds K pq hr hs rs ht
  have inK : pageTriangle p q r ∪ pageTriangle p q s ⊆ K.space :=
    union_subset (K.convexHull_subset_space hr.2.2) (K.convexHull_subset_space hs.2.2)
  obtain ⟨interior,contains⟩ := disk_in_shell_chart chart f cf (ou.mem_nhds hz) inj center (fit.trans (inK.trans sub))
  refine ⟨interior,fun v hv => ?_⟩
  by_contra out
  have vr : v ≠ r := fun e => out (Or.inl e)
  have vs : v ≠ s := fun e => out (Or.inr e)
  have more := third_accumulates K hv ht hr.2.2 hs.2.2 (by simp [hv.1,hv.2.1,vr])
    (by simp [hv.1,hv.2.1,vs])
  exact more (contains.mono fun x hx h => h.2 (fit (hx (sub h.1))))

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
