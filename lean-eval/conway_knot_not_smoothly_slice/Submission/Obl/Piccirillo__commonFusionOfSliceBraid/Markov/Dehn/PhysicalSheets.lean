import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.RelativeLevel
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.WallPlanes

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower.RelativeNeighborhoodMesh

open Set Function Topology LeanEval.KnotTheory
open Lib.PolyhedralRegions Lib.LiftedPolyhedra Lib.LiftedPolyhedra.MarkedWeights

attribute [local instance] finiteVertex decideVertex

variable {Y ι : Type} [TopologicalSpace Y] [T2Space Y] [Nonempty Y] {q : Y → R3} {S U : Set Y}
variable {P : ι → Set R3} (T : RelativeNeighborhoodMesh q S U P)

/-- Recover physical lifted sheets from the abstract mesh, with one affine
formula for the marked mass on each individual sheet. -/
theorem physical_sheets (hq : IsLocalHomeomorph q) :
    ∃ (F : ↑T.faces → PolyhedralSheet q) (m : ↑T.faces → R3 →ᵃ[ℝ] ℝ),
      (⋃ s, (F s).image) = T.patch ∧ ∀ s y, y ∈ (F s).image → T.height y = m s (q y) := by
  classical
  let g (w : T.Vertex → ℝ) := if h : w ∈ body T.faces then (T.chart ⟨w,h⟩).val else Classical.arbitrary Y
  have eq (w : body T.faces) : g w.val = (T.chart w).val := by simp [g,w.property]
  have cg : ContinuousOn g (body T.faces) := continuousOn_iff_continuous_domRestrict.mpr
    ((continuous_subtype_val.comp T.chart.continuous).congr (fun w => (eq w).symm))
  have inside (s : ↑T.faces) : face s.val ⊆ body T.faces := fun _ w => mem_iUnion₂.mpr ⟨s.val,s.property,w⟩
  have sheet (s : ↑T.faces) : ∃ F : PolyhedralSheet q, F.image = g '' face s.val := by
    let t := s.val.image point
    have hull : convexHull ℝ (t : Set (T.Vertex → ℝ)) = face s.val := by
      rw [Finset.coe_image,hull_points]
    obtain ⟨F,hF⟩ := polyhedral_sheet_of_affine_lift hq t g (hull.symm ▸ cg.mono (inside s))
      (evaluate T.pos).toAffineMap (by
        intro w hw
        let z : body T.faces := ⟨w,inside s (hull.subset hw)⟩
        exact (congrArg q (eq z)).trans (T.coordinates z))
    exact ⟨F,hull ▸ hF⟩
  choose F hF using sheet
  choose inv undo using fun s : ↑T.faces => affine_inverse_on_face (T.independent s.val s.property)
  let μ : (T.Vertex → ℝ) →ₗ[ℝ] ℝ := ∑ i ∈ T.marked, LinearMap.proj i
  refine ⟨F,fun s => μ.toAffineMap.comp (inv s),?_,?_⟩
  · ext y
    constructor
    · intro hy
      obtain ⟨s,hs⟩ := mem_iUnion.mp hy
      obtain ⟨w,hw,rfl⟩ := (hF s).subset hs
      let z : body T.faces := ⟨w,inside s hw⟩
      exact (eq z).symm ▸ (T.chart z).property
    · intro hy
      obtain ⟨z,hz⟩ := T.chart.surjective ⟨y,hy⟩
      obtain ⟨s,hs,hw⟩ := mem_iUnion₂.mp z.property
      exact mem_iUnion.mpr ⟨⟨s,hs⟩,(hF _).symm.subset ⟨z.val,hw,(eq z).trans (congrArg Subtype.val hz)⟩⟩
  · intro s y hy
    obtain ⟨w,hw,rfl⟩ := (hF s).subset hy
    let z : body T.faces := ⟨w,inside s hw⟩
    change T.height (g z.val) = μ (inv s (q (g z.val)))
    rw [eq,T.coordinates,undo s z.val hw]
    exact (ambientMass_apply T.chart T.marked z).trans (by simp [μ,LinearMap.sum_apply,mass])

omit [Nonempty Y] in
theorem region_frontier (hq : IsLocalHomeomorph q) (j : ι) (closed : IsClosed (P j)) :
    frontier (T.region j) =
      ({y | T.height y = 1/2} ∩ q ⁻¹' P j) ∪ ({y | 1/2 ≤ T.height y} ∩ q ⁻¹' frontier (P j)) := by
  let N := {y | (1/2:ℝ) ≤ T.height y}
  have cN : IsClosed N := isClosed_le continuous_const T.continuous_height
  have cP := closed.preimage hq.continuous
  have fN : frontier N = {y | T.height y = 1/2} :=
    frontier_superlevel T.chart T.marked (by constructor <;> norm_num) (fun w hw => (T.positiveStar w hw).1)
  rw [← fN,hq.isOpenMap.preimage_frontier_eq_frontier_preimage hq.continuous]
  change frontier (N ∩ q ⁻¹' P j) = (frontier N ∩ q ⁻¹' P j) ∪ (N ∩ frontier (q ⁻¹' P j))
  simp only [frontier,(cN.inter cP).closure_eq,cN.closure_eq,cP.closure_eq,interior_inter]
  ext y
  simp only [mem_sdiff,mem_inter_iff,mem_union]
  tauto

private theorem affine_superlevel (m : R3 →ᵃ[ℝ] ℝ) (c : ℝ) : HasCutPlanes {x | c ≤ m x} := by
  have H := cuts_nonnegative (m - AffineMap.const ℝ R3 c)
  change HasCutPlanes {x | 0 ≤ m x - c} at H
  simpa only [sub_nonneg] using H

private theorem affine_level (m : R3 →ᵃ[ℝ] ℝ) (c : ℝ) : HasCutPlanes {x | m x = c} := by
  have lo := affine_superlevel m c
  have hi : HasCutPlanes {x | m x ≤ c} := by
    have H := cuts_nonnegative (AffineMap.const ℝ R3 c - m)
    change HasCutPlanes {x | 0 ≤ c - m x} at H
    simpa only [sub_nonneg] using H
  convert cuts_intersection hi lo using 1
  exact Set.ext fun x => le_antisymm_iff

/-- The actual frontier of the clipped region is itself a finite union of
lifted physical polyhedra in the same local covering coordinates. -/
theorem frontier_sheets (hq : IsLocalHomeomorph q) (j : ι) (closed : IsClosed (P j))
    (cut : HasCutPlanes (P j)) :
    ∃ F : ↑T.faces ⊕ ↑T.faces → PolyhedralSheet q, (⋃ i, (F i).image) = frontier (T.region j) := by
  classical
  obtain ⟨B,m,patch,height⟩ := T.physical_sheets hq
  let X (s : ↑T.faces) := {x | m s x = (1/2:ℝ)} ∩ P j
  let Z (s : ↑T.faces) := {x | (1/2:ℝ) ≤ m s x} ∩ frontier (P j)
  have cX s : IsClosed (X s) := (isClosed_eq (m s).continuous_of_finiteDimensional continuous_const).inter closed
  have cZ s : IsClosed (Z s) := (isClosed_le continuous_const (m s).continuous_of_finiteDimensional).inter isClosed_frontier
  have pX s : HasCutPlanes (X s) := cuts_intersection (affine_level (m s) _) cut
  have pZ s : HasCutPlanes (Z s) := cuts_intersection (affine_superlevel (m s) _) (cuts_of_polyhedral_frontier cut)
  let F := Sum.elim (fun s => clipSheet (B s) (X s) (cX s) (pX s)) (fun s => clipSheet (B s) (Z s) (cZ s) (pZ s))
  refine ⟨F,?_⟩
  rw [T.region_frontier hq j closed]
  ext y
  constructor
  · intro hy
    obtain ⟨s,hs⟩ := mem_iUnion.mp hy
    cases s with
    | inl s =>
      obtain ⟨hb,hm,hp⟩ := (clip_image (B s) (X s) (cX s) (pX s)).subset hs
      exact Or.inl ⟨(height s y hb).trans hm,hp⟩
    | inr s =>
      obtain ⟨hb,hm,hp⟩ := (clip_image (B s) (Z s) (cZ s) (pZ s)).subset hs
      exact Or.inr ⟨le_trans hm (height s y hb).ge,hp⟩
  · intro hy
    have pos : 0 < T.height y := by
      rcases hy with ⟨he,_⟩ | ⟨hl,_⟩
      · change T.height y = 1/2 at he
        rw [he]
        norm_num
      · exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hl
    obtain ⟨s,hs⟩ := mem_iUnion.mp (patch.symm.subset (interior_subset (T.level_subset pos).1))
    rcases hy with ⟨he,hp⟩ | ⟨hl,hp⟩
    · exact mem_iUnion.mpr ⟨Sum.inl s,(clip_image (B s) (X s) (cX s) (pX s)).symm.subset ⟨hs,(height s y hs).symm.trans he,hp⟩⟩
    · exact mem_iUnion.mpr ⟨Sum.inr s,(clip_image (B s) (Z s) (cZ s) (pZ s)).symm.subset ⟨hs,le_trans hl (height s y hs).le,hp⟩⟩

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower.RelativeNeighborhoodMesh
