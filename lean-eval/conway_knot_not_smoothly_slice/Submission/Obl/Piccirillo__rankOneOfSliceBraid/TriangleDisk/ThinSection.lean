-- Adapted from this LOT tree, o156/c951742, Submission/Obl/Piccirillo__straightenTriangleRelativeToRim/ThinSection.lean.
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.SectionModel
import Submission.Lib.PolyhedralPairs

open Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall (continuous_depth coordinates_for_triangle depth depth_shrink horizontal_interior horizontal_mem horizontal_section sectionIndependent sectionSolid sectionVertices section_bounds shrinkTriangle unitTriangle unitTriangle_hull)

open Set Filter Topology Function LeanEval.KnotTheory
open Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__collarTriangulatedRegion (Plane Coordinates)

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.TriangleDisk

private theorem choose_margin {B : Set Plane} (hc : IsCompact B) (pos : ∀ w ∈ B, 0 < depth w) :
    ∃ t : ℝ, 0 < t ∧ 0 < 1-3*t ∧ ∀ w ∈ B, t < depth w := by
  by_cases hn : B.Nonempty
  · obtain ⟨v,hv,hmin⟩ := hc.exists_isMinOn hn continuous_depth.continuousOn
    refine ⟨min (1/6) (depth v/2),lt_min (by norm_num) (half_pos (pos v hv)),?_,?_⟩
    · linarith [min_le_left (1/6:ℝ) (depth v/2)]
    · intro w hw
      exact ((min_le_right ..).trans_lt (half_lt_self (pos v hv))).trans_le (hmin hw)
  · exact ⟨1/6,by norm_num,by norm_num,fun w hw => (hn ⟨w,hw⟩).elim⟩

/-- A single tetrahedron supported away from the original rim contains every point
outside the given open rim collar in its interior. Its planar section has precisely
the three markings used by the proper-disk installation. -/
theorem thin_section (s : Finset R3) (U V : Set R3) (hc : s.card = 3)
    (hi : AffineIndependent ℝ ((↑) : s → R3)) (ho : IsOpen U) (hv : IsOpen V)
    (inside : convexHull ℝ (s : Set R3) \ (⋃ v ∈ s, convexHull ℝ (s.erase v : Set R3)) ⊆ U)
    (rim : (⋃ v ∈ s, convexHull ℝ (s.erase v : Set R3)) ⊆ V) :
    ∃ b : Fin 4 → R3, AffineIndependent ℝ b ∧ solid b ⊆ U ∧
      Disjoint (solid b) (⋃ v ∈ s, convexHull ℝ (s.erase v : Set R3)) ∧
      convexHull ℝ (s : Set R3) ∩ solid b =
        convexHull ℝ ({midpoint ℝ (b 0) (b 1),b 2,b 3} : Set R3) ∧
      convexHull ℝ (s : Set R3) \ interior (solid b) ⊆ V := by
  classical
  obtain ⟨a,hull,edge⟩ := coordinates_for_triangle s hc hi
  let f (w : Plane) := a (w,0)
  let e := (AffineEquiv.toContinuousAffineEquiv a).toHomeomorph
  have cf : Continuous f := e.continuous.comp (continuous_id.prodMk continuous_const)
  have cmp : IsCompact unitTriangle := unitTriangle_hull ▸ (finite_range _).isCompact_convexHull ℝ
  let bad := unitTriangle \ f ⁻¹' V
  have hcB : IsCompact bad := cmp.diff (hv.preimage cf)
  obtain ⟨t,ht,ht',small⟩ := choose_margin hcB (fun w hw => not_not.mp
    (fun hz => hw.2 (rim ((edge w hw.1).mpr hz))))
  let q := shrinkTriangle t ht'
  have qpos (w) (hw : w ∈ unitTriangle) : 0 < depth (q w) := by
    have dw : 0 ≤ depth w := by
      simp only [depth,le_min_iff]
      exact ⟨hw.1,hw.2.1,by linarith [hw.2.2]⟩
    rw [show depth (q w) = _ from depth_shrink t ht' w]
    exact add_pos_of_pos_of_nonneg ht (mul_nonneg ht'.le dw)
  have qin (w) (hw : w ∈ unitTriangle) : q w ∈ unitTriangle := by
    obtain ⟨hx,hy,hz⟩ := (show 0 < (q w).1 ∧ 0 < (q w).2 ∧ 0 < 1-(q w).1-(q w).2 by
      simpa [depth,lt_min_iff] using qpos w hw)
    exact ⟨hx.le,hy.le,by linarith⟩
  let base := (fun w : Plane => (q w,(0:ℝ))) '' unitTriangle
  have inU : base ⊆ e ⁻¹' U := by
    rintro _ ⟨w,hw,rfl⟩
    exact inside ⟨hull ▸ mem_image_of_mem _ (qin w hw),
      fun he => (edge _ (qin w hw)).mp he (qpos _ hw)⟩
  have hcBase : IsCompact base := cmp.image
    (q.toAffineMap.continuous_of_finiteDimensional.prodMk continuous_const)
  obtain ⟨δ,hδ,hthick⟩ := hcBase.exists_thickening_subset_open (ho.preimage e.continuous) inU
  let z := (LinearEquiv.smulOfNeZero ℝ ℝ (δ/2) (half_pos hδ).ne').toAffineEquiv
  have z0 : z 0 = 0 := by change (δ/2)*0 = 0; ring
  let A := (q.prodCongr z).trans a
  let b := A ∘ sectionVertices
  have hA (w : Plane) (r : ℝ) : A (w,r) = a (q w,z r) := rfl
  have hA0 (w : Plane) : A (w,0) = f (q w) := by rw [hA,z0]
  have solidEq : A '' sectionSolid = solid b := by
    change A.toAffineMap '' convexHull ℝ (range sectionVertices) = convexHull ℝ (range (A ∘ sectionVertices))
    rw [A.toAffineMap.image_convexHull,Set.range_comp]
    rfl
  have faceEq : (fun w : Plane => A (w,0)) '' unitTriangle =
      convexHull ℝ ({midpoint ℝ (b 0) (b 1),b 2,b 3} : Set R3) := by
    rw [← Set.image_image,horizontal_section]
    change A.toAffineMap '' convexHull ℝ _ = _
    rw [A.toAffineMap.image_convexHull]
    simp [b]
  have z_eq_of_mem {w : Plane} {r : ℝ} (hQ : A (w,r) ∈ convexHull ℝ (s : Set R3)) : r = 0 := by
    obtain ⟨v,_,he⟩ := hull.symm ▸ hQ
    have eq : (v,0) = (q w,z r) := a.injective he
    exact z.injective ((congrArg Prod.snd eq).symm.trans z0.symm)
  refine ⟨b,sectionIndependent.map' A.toAffineMap A.injective,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨⟨w,r⟩,hp,rfl⟩ := solidEq.symm ▸ hx
    obtain ⟨hw,hr⟩ := section_bounds hp
    apply hthick
    apply Metric.mem_thickening_iff.mpr
    refine ⟨(q w,0),⟨w,hw,rfl⟩,?_⟩
    change dist (q w,(δ/2)*r) (q w,0) < δ
    rw [Prod.dist_eq,max_lt_iff]
    refine ⟨by simpa using hδ,?_⟩
    rw [Real.dist_eq,sub_zero,abs_mul,abs_of_pos (half_pos hδ)]
    linarith [mul_le_mul_of_nonneg_left hr (half_pos hδ).le]
  · apply Set.disjoint_left.mpr
    intro x hx hedge
    obtain ⟨⟨w,r⟩,hp,rfl⟩ := solidEq.symm ▸ hx
    obtain ⟨v,_,hvx⟩ := mem_iUnion₂.mp hedge
    have hin := convexHull_mono (𝕜 := ℝ) (show ((s.erase v : Finset R3) : Set R3) ⊆ (s : Set R3)
      from Finset.erase_subset ..) hvx
    obtain rfl := z_eq_of_mem hin
    rw [hA0] at hedge
    exact ((edge _ (qin w (section_bounds hp).1)).mp hedge) (qpos w (section_bounds hp).1)
  · rw [← faceEq]
    apply Subset.antisymm
    · rintro x ⟨hx,hs⟩
      obtain ⟨⟨w,r⟩,hp,rfl⟩ := solidEq.symm ▸ hs
      obtain rfl := z_eq_of_mem hx
      exact ⟨w,(section_bounds hp).1,rfl⟩
    · rintro x ⟨w,hw,rfl⟩
      refine ⟨?_,solidEq ▸ mem_image_of_mem A (horizontal_mem hw)⟩
      change A (w,0) ∈ _
      rw [hA0]
      exact hull ▸ mem_image_of_mem _ (qin w hw)
  · rintro x ⟨hx,hn⟩
    obtain ⟨w,hw,rfl⟩ := hull.symm ▸ hx
    by_contra badw
    have hbad := small w (show w ∈ bad from ⟨hw,badw⟩)
    let v := q.symm w
    have hq : q v = w := q.apply_symm_apply _
    have dpos : 0 < depth v := by
      rw [← hq,show depth (q v) = _ from depth_shrink t ht' v] at hbad
      exact (mul_pos_iff_of_pos_left ht').mp (by linarith)
    let H := (AffineEquiv.toContinuousAffineEquiv A).toHomeomorph
    have self : H (v,0) = f w := by change A (v,0) = _; rw [hA0,hq]
    apply hn
    rw [← solidEq]
    change f w ∈ interior (H '' sectionSolid)
    rw [← self,← H.image_interior]
    exact mem_image_of_mem _ (horizontal_interior dpos)

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.TriangleDisk
