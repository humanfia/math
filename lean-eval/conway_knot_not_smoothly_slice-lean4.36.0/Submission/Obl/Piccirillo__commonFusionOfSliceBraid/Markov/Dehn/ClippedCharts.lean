import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.FoldHeights
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.TangentShear
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.PhysicalSheets

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower.RelativeNeighborhoodMesh

open Set Function Filter Topology LeanEval.KnotTheory
open Lib.LiftedPolyhedra Lib.LiftedPolyhedra.MarkedWeights
attribute [local instance] finiteVertex decideVertex

variable {Y ι : Type} [TopologicalSpace Y] {q : Y → R3} {S U : Set Y} {P : ι → Set R3}
variable (T : RelativeNeighborhoodMesh q S U P)

/-- Wall coordinates adapted to the full mesh near a single physical point. -/
def WallCoordinatesAt (j : ι) (w : body T.faces) : Prop :=
  ∃ (χ : R3 ≃ₜ R3) (n : R3 →ᵃ[ℝ] ℝ), n.linear ≠ 0 ∧
    (∀ᶠ z in 𝓝 (T.chart w).val, q z ∈ P j ↔ 0 ≤ n (χ (q z))) ∧
    (∀ᶠ z : body T.faces in 𝓝 w, χ (q (T.chart z).val) = evaluate (χ ∘ T.pos) z.val) ∧
    ∀ i, 0 < w.val i → n (χ (T.pos i)) = 0

/-- The clipped region is locally a closed half-space at every frontier
point, including all points where the marked-weight level meets the wall. -/
theorem clipped_halfspace_charts [T2Space Y] (hq : IsLocalHomeomorph q) (j : ι) (closed : IsClosed (P j))
    (wall : ∀ w : body T.faces, (T.chart w).val ∈ frontier (T.region j) →
      q (T.chart w).val ∈ frontier (P j) → T.WallCoordinatesAt j w) :
    HasHalfSpaceCharts (T.region j) := by
  intro y fy
  have fr := (T.region_frontier hq j closed).subset fy
  have hy := (T.region_compact hq.continuous j closed).isClosed.frontier_subset fy
  have massPos := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hy.1
  obtain ⟨w,ew⟩ := T.chart.surjective ⟨y,interior_subset (T.level_subset massPos).1⟩
  have ey : (T.chart w).val = y := congrArg Subtype.val ew
  have getWall (hyW : q y ∈ frontier (P j)) := wall w (ey.symm ▸ fy) (ey.symm ▸ hyW)
  by_cases level : T.height y = 1/2
  · have mixed : T.height y ∈ Ioo (0:ℝ) 1 := level.symm ▸ (by constructor <;> norm_num : (1/2:ℝ) ∈ Ioo (0:ℝ) 1)
    by_cases wy : q y ∈ frontier (P j)
    · obtain ⟨χ,n,nz,physical,coords,tangent⟩ := getWall wy
      have mw : mass T.marked w.val ∈ Ioo (0:ℝ) 1 := by
        rw [← ambientMass_apply T.chart T.marked w,ey]
        exact mixed
      obtain ⟨e,L,k,v,dL,dn,src,ev⟩ := T.tangent_shear_chart hq χ n w mw coords tangent
      rw [ey] at src ev physical
      obtain ⟨g,a,az,fold⟩ := fold_two_heights L n (1/2+k) v dL dn nz
      apply half_chart_of_eventual (e.transHomeomorph g) src a az
      filter_upwards [ev,physical] with z h1 h2
      change (1/2 ≤ T.height z ∧ q z ∈ P j) ↔ 0 ≤ a (g (e z))
      rw [fold,h1.1,h1.2,h2]
      simp only [add_le_add_iff_right]
    · have int : q y ∈ interior (P j) := by_contra (fun no => wy ⟨subset_closure hy.2,no⟩)
      have phys : q ⁻¹' interior (P j) ∈ 𝓝 y := (isOpen_interior.preimage hq.continuous).mem_nhds int
      have inj (s) (hs : s ∈ T.faces) : InjOn T.pos (s : Set T.Vertex) := fun a ha b hb eq =>
        congrArg Subtype.val ((T.independent s hs).injective (a₁ := ⟨a,ha⟩) (a₂ := ⟨b,hb⟩) eq)
      obtain ⟨e,L,k,ne,src,linear⟩ := ambient_plane_chart q hq T.chart T.marked T.pos T.coordinates inj
        (fun z pos => (T.positiveStar z pos).1) y mixed
      let a := L.toLinearMap.toAffineMap - AffineMap.const ℝ R3 (1/2+k)
      have nz : a.linear ≠ 0 := fun h => ne (ContinuousLinearMap.ext (fun x => by
        have eq := LinearMap.congr_fun h x
        simpa [a] using eq))
      apply half_chart_of_eventual e src a nz
      filter_upwards [e.open_source.mem_nhds src,phys] with z he hz
      change (1/2 ≤ T.height z ∧ q z ∈ P j) ↔ 0 ≤ L (e z)-(1/2+k)
      rw [and_iff_left (interior_subset hz),linear z he]
      change (1/2 ≤ T.height z) ↔ 0 ≤ T.height z + k - (1/2+k)
      constructor <;> intro hh <;> linarith
  · have high : 1/2 < T.height y := lt_of_le_of_ne hy.1 (Ne.symm level)
    have hi : ∀ᶠ z in 𝓝 y, 1/2 < T.height z := T.continuous_height.continuousAt.eventually (lt_mem_nhds high)
    have wy : q y ∈ frontier (P j) := (fr.resolve_left (fun h => level h.1)).2
    obtain ⟨χ,n,nz,physical,_,_⟩ := getWall wy
    rw [ey] at physical
    obtain ⟨e,src,eq⟩ := (χ.isOpenEmbedding.isLocalHomeomorph.comp hq) y
    apply half_chart_of_eventual e src n nz
    filter_upwards [hi,physical] with z hz read
    change (1/2 ≤ T.height z ∧ q z ∈ P j) ↔ 0 ≤ n (e z)
    rw [and_iff_right hz.le,← eq]
    exact read

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower.RelativeNeighborhoodMesh
