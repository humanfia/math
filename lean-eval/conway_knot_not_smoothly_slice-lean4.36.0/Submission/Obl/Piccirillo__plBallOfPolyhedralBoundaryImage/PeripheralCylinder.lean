-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/PeripheralCylinder.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.CoreWall
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.CylinderSurface

/-! A surviving regular circle in the exterior shell of a critical slab forces
the complete descendant sphere to be the boundary of a single polygonal prism. -/

open Set Filter LeanEval.KnotTheory
open scoped Topology
open Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

/-- Consecutive marked heights around a fresh level, allowing the two slab ends
as sentinels when no marked height is encountered. -/
private theorem surrounding_heights {a c b : ℝ} (ha : a < c) (hb : c < b)
    {T : Set ℝ} (ht : T.Finite) (hc : c ∉ T) :
    ∃ l u, a ≤ l ∧ l < c ∧ c < u ∧ u ≤ b ∧ (l = a ∨ l ∈ T) ∧ (u = b ∨ u ∈ T) ∧
      Disjoint (Ioo l u) T := by
  classical
  let P := (insert a ht.toFinset).filter (· < c)
  let Q := (insert b ht.toFinset).filter (c < ·)
  have hap : a ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_insert_self ..,ha⟩
  have hbq : b ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_insert_self ..,hb⟩
  let l := P.max' ⟨a,hap⟩
  let u := Q.min' ⟨b,hbq⟩
  have hl := Finset.mem_filter.mp (P.max'_mem ⟨a,hap⟩)
  have hu := Finset.mem_filter.mp (Q.min'_mem ⟨b,hbq⟩)
  refine ⟨l,u,P.le_max' _ hap,hl.2,hu.2,Q.min'_le _ hbq,?_,?_,disjoint_left.mpr ?_⟩
  · exact (Finset.mem_insert.mp hl.1).imp_right ht.mem_toFinset.mp
  · exact (Finset.mem_insert.mp hu.1).imp_right ht.mem_toFinset.mp
  · intro t htu hT
    rcases lt_trichotomy t c with h|rfl|h
    · exact htu.1.not_ge (P.le_max' t (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (ht.mem_toFinset.mpr hT),h⟩))
    · exact hc hT
    · exact htu.2.not_ge (Q.min'_le t (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (ht.mem_toFinset.mpr hT),h⟩))

/-- Along an original cylindrical sheet the retained strip extends in each
direction up to a full disk or the edge of the regular coordinate interval. -/
theorem CutHistory.cylinder_interval {q : Frame} {O S : Set R3} (h : CutHistory q O S)
    (J : PolygonalCircle) {a c b : ℝ} (hab : c ∈ Ioo a b) (hc : c ∉ Prod.fst '' h.caps)
    (cylinder : ∀ z ∈ J.carrier, ∀ t ∈ Icc a b, level q t z ∈ O)
    (rims : ∀ k ∈ h.caps, k.1 ∈ Ioo a b → k.2.carrier = J.carrier ∨ Disjoint k.2.carrier J.carrier)
    (hit : ∃ z ∈ J.carrier, level q c z ∈ S) :
    ∃ l u, a ≤ l ∧ l < c ∧ c < u ∧ u ≤ b ∧
      (∀ z ∈ J.carrier, ∀ t ∈ Icc l u, level q t z ∈ h.wall) ∧
      (l = a ∨ level q l '' J.closedRegion ⊆ S) ∧
      (u = b ∨ level q u '' J.closedRegion ⊆ S) := by
  classical
  obtain ⟨z,hz,hS⟩ := hit
  have hw := h.at_fresh hc hS (height_level q c z)
  let owners := {k ∈ h.caps | k.2.carrier = J.carrier}
  let T := Prod.fst '' owners
  have hT : T.Finite := (h.finite_caps.subset (fun k (hk : k ∈ owners) => hk.1)).image _
  obtain ⟨l,u,hal,hlc,hcu,hub,hl,hu,hbetween⟩ :=
    surrounding_heights hab.1 hab.2 hT (fun ⟨k,hk,he⟩ => hc ⟨k,hk.1,he⟩)
  let g := q.symm.toContinuousAffineEquiv.toHomeomorph
  let strip := g '' (J.carrier ×ˢ Ioo l u)
  have gl (v : SlicePlane) (d : ℝ) : g (v,d) = level q d v := rfl
  have hconn : IsPreconnected strip :=
    (J.isConnected_carrier.isPreconnected.prod isPreconnected_Ioo).image _ g.continuous.continuousOn
  have horig : strip ⊆ O := by
    rintro _ ⟨⟨v,d⟩,⟨hv,hd⟩,rfl⟩
    exact cylinder v hv d ⟨hal.trans hd.1.le,hd.2.le.trans hub⟩
  have hdis (k : HorizontalDisk) (hk : k ∈ h.caps) : Disjoint strip (k.rim q) := by
    apply disjoint_left.mpr
    rintro _ ⟨⟨v,d⟩,⟨hv,hd⟩,rfl⟩ ⟨w,hw',he⟩
    rw [gl] at he
    have he' : k.1 = d := by simpa only [height_level] using congrArg (height q) he
    have hwv : w = v := by simpa only [flatten_level] using congrArg (flatten q) he
    rcases rims k hk (he'.symm ▸ (show d ∈ Ioo a b from ⟨hal.trans_lt hd.1,hd.2.trans_le hub⟩)) with heq|hsep
    · exact disjoint_left.mp hbetween hd ⟨k,⟨hk,heq⟩,he'⟩
    · exact disjoint_left.mp hsep hw' (hwv.symm ▸ hv)
  have full := (h.wall_on_connected hconn horig hdis).resolve_right fun sep =>
    disjoint_left.mp sep (show level q c z ∈ strip from ⟨(z,c),⟨hz,hlc,hcu⟩,rfl⟩) hw
  have closed (v : SlicePlane) (hv : v ∈ J.carrier) (t : ℝ) (ht : t ∈ Icc l u) : level q t v ∈ h.wall := by
    have hc' : Continuous (fun t : ℝ => g (v,t)) := g.continuous.comp (continuous_const.prodMk continuous_id)
    have sub : Ioo l u ⊆ (fun t : ℝ => g (v,t)) ⁻¹' h.wall := fun d hd => full ⟨(v,d),⟨hv,hd⟩,rfl⟩
    have hcl := closure_minimal sub (h.wall_closed.preimage hc')
    rw [closure_Ioo (hlc.trans hcu).ne] at hcl
    exact hcl ht
  have cap (d : ℝ) (hd : d ∈ T) : level q d '' J.closedRegion ⊆ S := by
    obtain ⟨k,⟨hkc,hkj⟩,rfl⟩ := hd
    have he : (Homeomorph.refl SlicePlane) '' k.2.carrier = J.carrier := by simpa using hkj
    have hdisk : k.2.closedRegion = J.closedRegion := by simpa using planar_disk_image (Homeomorph.refl _) he
    rw [← hdisk]
    exact h.face_in hkc
  exact ⟨l,u,hal,hlc,hcu,hub,closed,hl.imp_right (cap _),hu.imp_right (cap _)⟩

/-- An entire compact prism boundary contained in a connected marked sphere
is that sphere by invariance of domain. -/
theorem Marked.eq_of_prism_frontier {s : AffineBasis (Fin 4) ℝ R3} {S : Set R3}
    (hm : Marked s S) (q : Frame) (J : PolygonalCircle) {l u : ℝ} (hlu : l < u)
    (hsub : q.symm.toContinuousAffineEquiv.toHomeomorph '' frontier (J.closedRegion ×ˢ Icc l u) ⊆ S) :
    q.symm.toContinuousAffineEquiv.toHomeomorph '' frontier (J.closedRegion ×ˢ Icc l u) = S := by
  let P := J.closedRegion ×ˢ Icc l u
  let g := q.symm.toContinuousAffineEquiv.toHomeomorph
  have hp : IsCompact P := J.isCompact_closedRegion.prod isCompact_Icc
  have hpc := (hp.of_isClosed_subset isClosed_frontier hp.isClosed.frontier_subset).image g.continuous
  obtain ⟨z,hz⟩ := J.isConnected_carrier.nonempty
  have nonempty : (g '' frontier P).Nonempty := ⟨g (z,l),mem_image_of_mem _ <|
    (Prism.polygon_prism_frontier J hlu.le).symm.subset (Or.inr ⟨hz,le_rfl,hlu.le⟩)⟩
  let _ : ChartedSpace SlicePlane (frontier P) := (Prism.polygon_prism_surface J hlu).some
  let _ : ChartedSpace SlicePlane (g '' frontier P) := (g.image _).chartedSpace
  have hpre := hm.connected.isPreconnected
  obtain ⟨m,_⟩ := hm
  let _ := (charted_tetrahedron_boundary s).some
  let _ : ChartedSpace SlicePlane S := m.chartedSpace
  exact compact_surface_eq hpc nonempty hpre hsub

/-- A peripheral original cylinder meeting the retained wall must continue up
and down to two whole cap disks. Other original sheets in the slab are allowed
to have arbitrary critical points. -/
theorem CutHistory.peripheral_cylinder {q : Frame} {O S : Set R3} (h : CutHistory q O S)
    {s : AffineBasis (Fin 4) ℝ R3} (hm : Marked s S) (J : PolygonalCircle)
    {a c b : ℝ} (hc : c ∉ Prod.fst '' h.caps) (hspan : ∀ x ∈ S, height q x ∈ Ioo a b)
    (cylinder : ∀ z ∈ J.carrier, ∀ t ∈ Icc a b, level q t z ∈ O)
    (rims : ∀ k ∈ h.caps, k.2.carrier = J.carrier ∨ Disjoint k.2.carrier J.carrier)
    (hit : ∃ z ∈ J.carrier, level q c z ∈ S) :
    ∃ l u, l < c ∧ c < u ∧
      q.symm.toContinuousAffineEquiv.toHomeomorph '' frontier (J.closedRegion ×ˢ Icc l u) = S := by
  obtain ⟨z,hz,hS⟩ := hit
  have hab : c ∈ Ioo a b := height_level q c z ▸ hspan _ hS
  obtain ⟨l,u,_,hlc,hcu,_,closed,hl,hu⟩ := h.cylinder_interval J hab hc cylinder (fun k hk _ => rims k hk) ⟨z,hz,hS⟩
  have lower := hl.resolve_left fun he =>
    (hspan _ (h.wall_in (closed z hz l (left_mem_Icc.mpr (hlc.trans hcu).le)))).1.ne'
      ((height_level q _ _).trans he)
  have upper := hu.resolve_left fun he =>
    (hspan _ (h.wall_in (closed z hz u (right_mem_Icc.mpr (hlc.trans hcu).le)))).2.ne
      ((height_level q _ _).trans he)
  let g := q.symm.toContinuousAffineEquiv.toHomeomorph
  let P := J.closedRegion ×ˢ Icc l u
  have hsub : g '' frontier P ⊆ S := by
    rintro _ ⟨⟨w,d⟩,hd,rfl⟩
    rw [show P = _ from rfl,Prism.polygon_prism_frontier J (hlc.trans hcu).le] at hd
    rcases hd with hh|hh
    · rcases hh.2 with h₁|h₂
      · exact lower ⟨w,hh.1,(congrArg (fun i => level q i w) h₁).symm⟩
      · exact upper ⟨w,hh.1,(congrArg (fun i => level q i w) h₂).symm⟩
    · exact h.wall_in (closed w hh.1 d hh.2)
  exact ⟨l,u,hlc,hcu,hm.eq_of_prism_frontier q J (hlc.trans hcu) hsub⟩

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
