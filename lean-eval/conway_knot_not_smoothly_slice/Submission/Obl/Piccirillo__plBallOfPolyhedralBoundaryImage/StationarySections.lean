import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.SectionSide
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.ThreeBands

open Set Filter
open scoped Topology
open LeanEval.Topology.ClassificationOfSurfaces.Moise (Plane)
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise (PolygonalCircle)

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

def Stationary (S : Set (Plane × ℝ)) (I : Set ℝ) : Prop :=
  ∀ w t, t ∈ I → ∀ v, v ∈ I → ((w,t) ∈ S ↔ (w,v) ∈ S)

structure SlabFamily (S : Set (Plane × ℝ)) (I : Set ℝ) where
  loops : Finset PolygonalCircle
  separate : ∀ J ∈ loops, ∀ K ∈ loops, J ≠ K → Disjoint J.carrier K.carrier
  cover : ∀ w t, t ∈ I → ((w,t) ∈ S ↔ ∃ J ∈ loops, w ∈ J.carrier)

theorem SlabFamily.compatible_at {P : Set (Plane × ℝ)} (hp : IsClosed P) {a b : ℝ}
    (hab : a < b) (F : SlabFamily (frontier P) (Icc a b)) (stat : Stationary P (Icc a b))
    {r : ℝ} (hr : r ∈ Icc a b) (J : PolygonalCircle) (within : ∀ w ∈ J.carrier, (w,r) ∈ P) :
    ∀ K ∈ F.loops, NestedOrDisjoint J K := by
  classical
  let D := (fun w : Plane => (w,r)) ⁻¹' P
  have closedD : IsClosed D := hp.preimage (continuous_id.prodMk continuous_const)
  obtain ⟨t,hat,htb⟩ := exists_between hab
  have ht : t ∈ Ioo a b := ⟨hat,htb⟩
  have trace (w : Plane) : w ∈ frontier D ↔ (w,t) ∈ frontier P := by
    let A : Set (Plane × ℝ) := Prod.fst ⁻¹' D
    have hn := (isOpen_Ioo.preimage (@continuous_snd Plane ℝ _ _)).mem_nhds
      (show (w,t) ∈ Prod.snd ⁻¹' Ioo a b from ht)
    have eq : P =ᶠ[𝓝 (w,t)] A := by
      filter_upwards [hn] with z hz
      exact stat z.1 z.2 (Ioo_subset_Icc_self hz) r hr
    change (w,t) ∈ Prod.fst ⁻¹' frontier D ↔ _
    rw [isOpenMap_fst.preimage_frontier_eq_frontier_preimage continuous_fst D,
      (closedD.preimage continuous_fst).frontier_eq,hp.frontier_eq]
    change ((w,t) ∈ A ∧ (w,t) ∉ interior A) ↔ ((w,t) ∈ P ∧ (w,t) ∉ interior P)
    exact and_congr (stat w t (Ioo_subset_Icc_self ht) r hr).symm (not_congr eq.mem_interior_iff.symm)
  have front (w : Plane) : w ∈ frontier D ↔ ∃ K ∈ F.loops, w ∈ K.carrier :=
    (trace w).trans (F.cover w t (Ioo_subset_Icc_self ht))
  intro K hk
  let E := ⋃ L ∈ F.loops.erase K, L.carrier
  have compactE : IsCompact E := (F.loops.erase K).finite_toSet.isCompact_biUnion
    (fun L _ => L.isCompact_carrier)
  apply nested_or_disjoint_of_one_side J K
  apply closed_section_side K closedD compactE _ (fun w hw => (front w).mpr ⟨K,hk,hw⟩) _
    J.isConnected_carrier.isPreconnected within
  · apply disjoint_left.mpr
    rintro w hw hE
    obtain ⟨L,hL,hwL⟩ := mem_iUnion₂.mp hE
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hL
    exact disjoint_left.mp (F.separate K hk L hm hne.symm) hw hwL
  · intro w hw
    obtain ⟨L,hL,h'⟩ := (front w).mp hw
    by_cases he : L = K
    · exact Or.inl (he ▸ h')
    · exact Or.inr (mem_iUnion₂.mpr ⟨L,Finset.mem_erase.mpr ⟨he,hL⟩,h'⟩)

/-- The middle circles stay in the solid at both seams by closedness. Their
disks therefore fit the original frontier polygons on each adjacent wing. -/
theorem stack_of_stationary_sections {P W : Set (Plane × ℝ)} (hp : IsClosed P)
    {a l u b : ℝ} (hal : a < l) (hlu : l < u) (hub : u < b)
    (L : SlabFamily (frontier P) (Icc a l)) (M : SlabFamily W (Ioo l u))
    (U : SlabFamily (frontier P) (Icc u b)) (sL : Stationary P (Icc a l))
    (sU : Stationary P (Icc u b)) (mid : ∀ x ∈ W, x.2 ∈ Ioo l u → x ∈ P)
    (H : Finset ℝ) (ha : a ∈ H) (hl : l ∈ H) (hu : u ∈ H) (hb : b ∈ H)
    (span : ∀ x ∈ W, x.2 ∈ Ioo a b)
    (wing : ∀ x ∈ W, x.2 ∉ H → x.2 ∉ Icc l u → x ∈ frontier P) :
    ∃ F, Prism.WallStack H F ∧ Prism.StackedPanels H F W := by
  have whole (J : PolygonalCircle) (hj : J ∈ M.loops) (w : Plane) (hw : w ∈ J.carrier) :
      Icc l u ⊆ (fun t : ℝ => (w,t)) ⁻¹' P := by
    rw [← closure_Ioo hlu.ne]
    apply closure_minimal _ (hp.preimage (continuous_const.prodMk continuous_id))
    exact fun t ht => mid (w,t) ((M.cover w t ht).mpr ⟨J,hj,hw⟩) ht
  apply Prism.wall_stack_of_three hlu H ha hl hu hb L.loops M.loops U.loops L.separate M.separate U.separate
    (fun J hj => L.compatible_at hp hal sL (right_mem_Icc.mpr hal.le) J
      (fun w hw => whole J hj w hw (left_mem_Icc.mpr hlu.le)))
    (fun J hj => U.compatible_at hp hub sU (left_mem_Icc.mpr hub.le) J
      (fun w hw => whole J hj w hw (right_mem_Icc.mpr hlu.le))) span
  intro x hx off
  split_ifs with hlow hupper
  · exact (L.cover _ _ ⟨(span x hx).1.le,hlow.le⟩).mp (wing x hx off fun h => hlow.not_ge h.1)
  · exact (M.cover _ _ ⟨lt_of_le_of_ne (not_lt.mp hlow) (fun he => off (he ▸ hl)),hupper⟩).mp hx
  · have hu' : u < x.2 := lt_of_le_of_ne (not_lt.mp hupper) (fun he => off (he ▸ hu))
    exact (U.cover _ _ ⟨hu'.le,(span x hx).2.le⟩).mp (wing x hx off fun h => hu'.not_ge h.2)

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
