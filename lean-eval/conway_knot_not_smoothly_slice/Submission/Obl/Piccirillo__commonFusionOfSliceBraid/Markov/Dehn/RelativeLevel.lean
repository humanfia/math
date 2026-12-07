import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.RelativeMesh

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower

open Set Function Topology LeanEval.KnotTheory
open Lib.LiftedPolyhedra Lib.LiftedPolyhedra.MarkedWeights

private theorem body_inter_face {V : Type*} [Fintype V] [DecidableEq V] (C : Finset (Finset V)) (T : Finset V) :
    body (C.image (fun s => s ∩ T)) = body C ∩ face T := by
  ext w
  constructor
  · intro hw
    obtain ⟨_,hs,ws⟩ := mem_iUnion₂.mp hw
    obtain ⟨s,hC,rfl⟩ := Finset.mem_image.mp hs
    exact ⟨mem_iUnion₂.mpr ⟨s,hC,face_mono Finset.inter_subset_left ws⟩,face_mono Finset.inter_subset_right ws⟩
  · rintro ⟨wc,wt⟩
    obtain ⟨s,hs,ws⟩ := mem_iUnion₂.mp wc
    refine mem_iUnion₂.mpr ⟨s ∩ T,Finset.mem_image_of_mem _ hs,ws.1,fun i no => ?_⟩
    by_cases inS : i ∈ s
    · exact wt.2 i (fun inT => no (Finset.mem_inter.mpr ⟨inS,inT⟩))
    · exact ws.2 i inS

namespace RelativeNeighborhoodMesh

attribute [local instance] finiteVertex decideVertex

variable {Y ι : Type} [TopologicalSpace Y] [T2Space Y] {q : Y → R3} {S U : Set Y} {P : ι → Set R3}
variable (T : RelativeNeighborhoodMesh q S U P)

noncomputable def height := ambientMass T.chart T.marked

def region (j : ι) := {y | 1/2 ≤ T.height y} ∩ (q ⁻¹' P j)

theorem continuous_height : Continuous T.height := continuous_ambientMass T.chart T.marked (fun w hw => (T.positiveStar w hw).1)

omit [T2Space Y] in
theorem marked_height {y : Y} (hy : y ∈ S) : T.height y = 1 := by
  let w := T.chart.symm ⟨y,T.contains hy⟩
  have e : (T.chart w).val = y := congrArg Subtype.val (T.chart.apply_symm_apply _)
  exact e ▸ (ambientMass_apply T.chart T.marked w).trans (mass_of_face ((T.recognizes w).mpr (e ▸ hy)))

omit [T2Space Y] in
theorem level_subset {y : Y} (hy : 0 < T.height y) : y ∈ interior T.patch ∩ U := by
  obtain ⟨w,hw⟩ := T.chart.surjective ⟨y,belongs_of_positive T.chart T.marked hy⟩
  have e : (T.chart w).val = y := congrArg Subtype.val hw
  exact e ▸ T.positiveStar w ((ambientMass_apply T.chart T.marked w) ▸ (e ▸ hy))

omit [T2Space Y] in
theorem region_equiv (j : ι) (inSide : S ⊆ q ⁻¹' P j) :
    ∃ e : ContinuousMap.HomotopyEquiv S (T.region j), ∀ s, (e s).val = s.val := by
  classical
  let C := T.faces.image (fun s => s ∩ T.side j)
  have bodyEq : body C = body T.faces ∩ face (T.side j) := body_inter_face ..
  let X := {w ∈ body C | (1/2:ℝ) ≤ mass T.marked w}
  have src : X ⊆ body T.faces := fun _ w => (bodyEq.subset w.1).1
  have tgt : T.region j ⊆ T.patch := fun _ hy => interior_subset (T.level_subset (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hy.1)).1
  let e : X ≃ₜ T.region j := slice T.chart src tgt (by
    intro w
    change (w.val ∈ body C ∧ 1/2 ≤ mass T.marked w.val) ↔ 1/2 ≤ ambientMass T.chart T.marked (T.chart w).val ∧ q (T.chart w).val ∈ P j
    rw [bodyEq,ambientMass_apply,← T.recognizesSide]
    simp [w.property,and_comm])
  have marked (w : X) : w.val ∈ face T.marked ↔ (e w).val ∈ S := T.recognizes ⟨w.val,src w.property⟩
  have inside : S ⊆ T.region j := fun y hy => ⟨T.marked_height hy ▸ (by norm_num : (1/2:ℝ) ≤ 1),inSide hy⟩
  obtain ⟨_,H,cH,h0,h1,fix⟩ := strong_retract C T.marked (r := 1/2) (by norm_num) (by norm_num)
  apply homotopy_equiv_of_strong_retraction inside (fun p => e (H (p.1,e.symm p.2)))
    (e.continuous.comp (cH.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd))))
  · intro x; rw [h0,e.apply_symm_apply]
  · exact fun x => (marked _).mp (h1 (e.symm x)).2
  · intro t x hx
    have mark := (marked (e.symm x)).mpr (by simpa using hx)
    rw [fix t _ ⟨(e.symm x).property.1,mark⟩,e.apply_symm_apply]

theorem region_compact (hq : Continuous q) (j : ι) (closed : IsClosed (P j)) : IsCompact (T.region j) :=
  (compact_patch T.chart).of_isClosed_subset ((isClosed_le continuous_const T.continuous_height).inter (closed.preimage hq))
    (fun _ hy => interior_subset (T.level_subset (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hy.1)).1)

/-- The old rim is on the actual frontier of the clipped neighborhood. -/
theorem marked_frontier (hq : IsLocalHomeomorph q) (j : ι) (inSide : S ⊆ q ⁻¹' P j) {y : Y}
    (hy : y ∈ S) : y ∈ frontier (T.region j) ↔ q y ∈ frontier (P j) := by
  have level : {z | (1/2:ℝ) ≤ T.height z} ∈ 𝓝 y := by
    apply Filter.mem_of_superset ((isOpen_lt (continuous_const (y := (1/2:ℝ))) T.continuous_height).mem_nhds
      (show 1/2 < T.height y by rw [T.marked_height hy]; norm_num))
    exact fun z (h : 1/2 < T.height z) => show 1/2 ≤ T.height z from h.le
  have near : T.region j =ᶠ[𝓝 y] q ⁻¹' P j := by
    filter_upwards [level] with z hz
    exact and_iff_right hz
  change _ ↔ y ∈ q ⁻¹' frontier (P j)
  rw [hq.isOpenMap.preimage_frontier_eq_frontier_preimage hq.continuous]
  have ys : y ∈ T.region j := ⟨(T.marked_height hy) ▸ (by norm_num : (1/2:ℝ) ≤ 1),inSide hy⟩
  simp only [frontier,mem_sdiff,subset_closure ys,subset_closure (inSide hy),true_and,mem_interior_iff_mem_nhds]
  exact not_congr (Filter.eventually_congr near.mem_iff)

end RelativeNeighborhoodMesh
end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower
