-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/PlaneJoin.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.CutChambers

/-! The two local sides of the common flat cutting disk. -/

open Set Filter Metric LeanEval.KnotTheory
open scoped Topology
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

/-- At the interior of a planar face a regular closed solid occupies exactly one
side, with the orientation measured in the specified cutting frame. -/
theorem plane_sides {P : Set R3} (pr : closure (interior P) = P)
    (q : Frame) (c : ℝ) {x : R3} (hx : x ∈ frontier P)
    (h : ∀ᶠ y in 𝓝 x, y ∈ frontier P ↔ height q y = c) :
    (∀ᶠ y in 𝓝 x, y ∈ P ↔ c ≤ height q y) ∨
      (∀ᶠ y in 𝓝 x, y ∈ P ↔ height q y ≤ c) := by
  have pc : IsClosed P := pr ▸ isClosed_closure
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp h
  let V := ball x r
  let U := V ∩ (height q) ⁻¹' Ioi c
  let L := V ∩ (height q) ⁻¹' Iio c
  have up := side_of_preconnected (Z := U)
    (((convex_ball x r).inter ((convex_Ioi c).affine_preimage (height q))).isPreconnected)
    pc (fun y hy hfr => hy.2.ne' ((hs hy.1).mp hfr))
  have dn := side_of_preconnected (Z := L)
    (((convex_ball x r).inter ((convex_Iio c).affine_preimage (height q))).isPreconnected)
    pc (fun y hy hfr => hy.2.ne ((hs hy.1).mp hfr))
  have hv : ∀ᶠ y in 𝓝 x, y ∈ V := ball_mem_nhds _ hr
  have hz {y : R3} (hy : y ∈ V) (he : height q y = c) : y ∈ P :=
    pc.frontier_subset ((hs hy).mpr he)
  rcases up with up | up <;> rcases dn with dn | dn
  · exfalso
    apply hx.2
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hv] with y hy
    rcases lt_trichotomy (height q y) c with he | he | he
    · exact interior_subset (dn ⟨hy,he⟩)
    · exact hz hy he
    · exact interior_subset (up ⟨hy,he⟩)
  · left
    filter_upwards [hv] with y hy
    rcases lt_trichotomy (height q y) c with he | he | he
    · exact iff_of_false (dn ⟨hy,he⟩) (not_le.mpr he)
    · exact iff_of_true (hz hy he) he.ge
    · exact iff_of_true (interior_subset (up ⟨hy,he⟩)) he.le
  · right
    filter_upwards [hv] with y hy
    rcases lt_trichotomy (height q y) c with he | he | he
    · exact iff_of_true (interior_subset (dn ⟨hy,he⟩)) he.le
    · exact iff_of_true (hz hy he) he.le
    · exact iff_of_false (up ⟨hy,he⟩) (not_le.mpr he)
  · exfalso
    obtain ⟨y,hy,hin⟩ := mem_closure_iff.mp (pr.symm ▸ pc.frontier_subset hx)
      V isOpen_ball (mem_ball_self hr)
    rcases lt_trichotomy (height q y) c with he | he | he
    · exact dn ⟨hy,he⟩ (interior_subset hin)
    · exact ((hs hy).mpr he).2 hin
    · exact up ⟨hy,he⟩ (interior_subset hin)

/-- On W the two frontiers coincide locally with the cutting plane. -/
def PlaneInterface (q : Frame) (c : ℝ) (P Q W : Set R3) :=
  ∀ x ∈ W, x ∈ frontier P ∧ x ∈ frontier Q ∧
    (∀ᶠ y in 𝓝 x, y ∈ frontier P ↔ height q y = c) ∧
    ∀ᶠ y in 𝓝 x, y ∈ frontier Q ↔ height q y = c

private theorem interface_sides {P Q W : Set R3} (pr : closure (interior P) = P)
    (qr : closure (interior Q) = Q) {q : Frame} {c : ℝ} (hw : PlaneInterface q c P Q W)
    {x : R3} (hx : x ∈ W) :
    (∀ᶠ y in 𝓝 x, y ∈ P ↔ y ∈ Q) ∨ x ∈ interior (P ∪ Q) := by
  obtain ⟨hP,hQ,h₁,h₂⟩ := hw x hx
  rcases plane_sides pr q c hP h₁ with hp | hp <;>
    rcases plane_sides qr q c hQ h₂ with hq | hq
  · exact Or.inl (hp.and hq |>.mono (fun _ h => h.1.trans h.2.symm))
  · right
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hp,hq] with y hy hz
    exact (le_total c (height q y)).imp hy.mpr hz.mpr
  · right
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hp,hq] with y hy hz
    exact (le_total (height q y) c).imp hy.mpr hz.mpr
  · exact Or.inl (hp.and hq |>.mono (fun _ h => h.1.trans h.2.symm))

theorem PlaneInterface.interior_union {P Q W : Set R3} (pr : closure (interior P) = P)
    (qr : closure (interior Q) = Q) {q : Frame} {c : ℝ} (hw : PlaneInterface q c P Q W)
    (hdis : Disjoint (interior P) Q) : W ⊆ interior (P ∪ Q) := by
  intro x hx
  refine (interface_sides pr qr hw hx).resolve_left (fun he => ?_)
  have hpc : IsClosed P := pr ▸ isClosed_closure
  have hcl : x ∈ closure (interior P) := pr.symm ▸ hpc.frontier_subset (hw x hx).1
  obtain ⟨y,hy,hP⟩ := mem_closure_iff_nhds.mp hcl _ he
  exact disjoint_left.mp hdis hP (hy.mp (interior_subset hP))

theorem PlaneInterface.agree_of_subset {P Q W : Set R3} (pr : closure (interior P) = P)
    (qr : closure (interior Q) = Q) {q : Frame} {c : ℝ} (hw : PlaneInterface q c P Q W)
    (hsub : P ⊆ Q) {x : R3} (hx : x ∈ W) : ∀ᶠ y in 𝓝 x, y ∈ P ↔ y ∈ Q := by
  refine (interface_sides pr qr hw hx).resolve_right (fun hin => (hw x hx).2.1.2 ?_)
  rwa [union_eq_right.mpr hsub] at hin

/-- The open disk in a common polygonal cap is a plane interface even if the
remaining two patches lie on different sides at different boundary points. -/
theorem polygon_interface (q : Frame) (c : ℝ) (J : PolygonalCircle) {P Q A B : Set R3}
    (hA : IsClosed A) (hB : IsClosed B)
    (hfP : frontier P = A ∪ level q c '' J.closedRegion)
    (hfQ : frontier Q = B ∪ level q c '' J.closedRegion)
    (dA : Disjoint (level q c '' J.interiorRegion) A)
    (dB : Disjoint (level q c '' J.interiorRegion) B) :
    PlaneInterface q c P Q (level q c '' J.interiorRegion) := by
  rintro _ ⟨z,hz,rfl⟩
  let x := level q c z
  have hm : x ∈ level q c '' J.interiorRegion := mem_image_of_mem _ hz
  have hd : x ∈ level q c '' J.closedRegion := mem_image_of_mem _ (J.closedRegion_eq_union ▸ Or.inl hz)
  have hh : ∀ᶠ y in 𝓝 x, y ∈ level q c '' J.closedRegion ↔ height q y = c := by
    have ho := J.isOpen_interiorRegion.preimage (flatten q).continuous_of_finiteDimensional
    have hx : flatten q x ∈ J.interiorRegion := (flatten_level q c z).symm ▸ hz
    filter_upwards [ho.mem_nhds hx] with y hy
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact height_level q c w
    · intro he
      refine ⟨flatten q y,J.closedRegion_eq_union ▸ Or.inl hy,?_⟩
      change q.symm ((q y).1,c) = y
      rw [← show (q y).2 = c from he,Prod.mk.eta,q.symm_apply_apply]
  refine ⟨hfP ▸ Or.inr hd,hfQ ▸ Or.inr hd,?_,?_⟩
  · filter_upwards [hA.isOpen_compl.mem_nhds (disjoint_left.mp dA hm),hh] with y hy he
    rw [hfP,mem_union,or_iff_right hy]
    exact he
  · filter_upwards [hB.isOpen_compl.mem_nhds (disjoint_left.mp dB hm),hh] with y hy he
    rw [hfQ,mem_union,or_iff_right hy]
    exact he

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
