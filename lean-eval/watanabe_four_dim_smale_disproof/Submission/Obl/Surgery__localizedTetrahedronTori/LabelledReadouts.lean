-- Adapted from LOT o068/x0161, 64994e8, Submission/Obl/Surgery__framedTorusMomentProduct/LabelledReadouts.lean.
import Submission.Obl.Surgery__localizedTetrahedronTori.LabelledEndpoints
import Submission.Obl.Surgery__localizedTetrahedronTori.MomentChamberCoordinates
import Submission.Obl.Surgery__localizedTetrahedronTori.ProductIntegral

/-! The six circle-sphere pairs in the physical edge order. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.LabelledReadouts

open PhysicalKernels PhysicalSurgerySystem LabelledEndpoints LinkedSpines VertexDirections
open ProductIntegral ChamberCoordinates MovingVertices VertexFactors VertexRows Set Filter Topology Function
open Submission.Lib.SurgeryVertex Submission.Lib.TetrahedronIntegral
open scoped ContDiff Manifold

noncomputable section

abbrev LeafKind := Submission.Lib.SurgeryVertex.Leaf

def tailLeaf : Fin 6 → LeafKind := ![.peg,.tunnel,.tunnel,.tunnel,.peg,.tunnel]
def headLeaf : Fin 6 → LeafKind := ![.mark,.mark,.mark,.peg,.mark,.peg]

theorem ends (e : Fin 6) :
    incidence (tail e) (VertexFlags.color (tailLeaf e)) = (true,ProductIntegral.layer e) ∧
    incidence (head e) (VertexFlags.color (headLeaf e)) = (false,ProductIntegral.layer e) := by
  fin_cases e <;> decide

theorem neighbors (e : Fin 6) :
    opposite (tail e) (VertexFlags.color (tailLeaf e)) = head e ∧
    opposite (head e) (VertexFlags.color (headLeaf e)) = tail e := by
  fin_cases e <;> decide

def page (i : Fin 4) (z : Total) : Page := pagePoint (vertex z i).ofLp

private theorem coordinate_page (i : Fin 4) (z : Total) :
    PhysicalPageCoordinates.coordinates (page i z) = vertex z i := by
  ext k
  fin_cases k <;> rfl

theorem place_page (S : System) (i : Fin 4) (z : Total) :
    placement S i (page i z) = S.disk.chart i (vertex z i) :=
  congrArg (S.disk.chart i) (coordinate_page i z)

theorem slot_page (S : System) (a b : Bool) (i : Fin 4) (z : Total) :
    slot S a b i (page i z) = vertex (total S a b z) i :=
  (congrArg (LabelledSites.gauge S a b i).map (place_page S i z)).trans (vertex_total S a b z i).symm

theorem page_continuous (i : Fin 4) : Continuous (page i) :=
  smooth_pagePoint.continuous.comp ((PiLp.continuous_ofLp 2 _).comp
    (Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.contDiff_vertex i).continuous)

def ordered (e : Fin 6) (z : Total) : Source := (parameter z,vertex z (tail e),vertex z (head e))

variable (P : Stationary) (M : Moving)
variable (F : Selection (VertexSystem.system P M))

def stationaryFlags : Fin 2 → P.Flags :=
  ![VertexFlags.stationary F 0 (by decide),VertexFlags.stationary F 1 (by decide)]

def movingFlags : Fin 2 → M.Flags :=
  ![VertexFlags.moving F 2 (by decide),VertexFlags.moving F 3 (by decide)]

def vertexData (a b : Bool) := four P M (stationaryFlags P M F) (movingFlags P M F) a b

private theorem room_and_height {z : Total} (hz : z ∈ domain P M) (i : Fin 4) :
    placement (VertexSystem.system P M) i (page i z) ∈ (VertexSystem.system P M).disk.room i ∧ (page i z).1 < 4/3 := by
  have h := ((mem_domain P M z).mp hz).2 i
  refine ⟨(place_page (VertexSystem.system P M) i z).symm ▸ ((room_local P M i _).mpr h),?_⟩
  change page i z ∈ localBody P M i at h
  unfold localBody at h
  split at h <;> linarith [h.1.1.2]

private theorem decode_placed (e : Fin 6) (p q : Page) :
    (VertexSystem.system P M).disk.decode (ProductIntegral.layer e) (placement (VertexSystem.system P M) (tail e) p,placement (VertexSystem.system P M) (head e) q) =
      (PhysicalPageCoordinates.coordinates p,PhysicalPageCoordinates.coordinates q) := by
  apply Prod.ext
  · exact ((VertexSystem.system P M).disk.chart (tail e)).symm_apply_apply _
  · exact ((VertexSystem.system P M).disk.chart (head e)).symm_apply_apply _

private theorem read_placed (e : Fin 6) (p q : Page) :
    (VertexSystem.system P M).disk.model (ProductIntegral.layer e) (placement (VertexSystem.system P M) (tail e) p,placement (VertexSystem.system P M) (head e) q) =
      ReflectedForms.pair (tail e) (head e)
        (Submission.Lib.SurgeryVertex.circle (p.2-VertexDirections.center (tail e) (tailLeaf e)).fst,
          Submission.Lib.SurgeryVertex.sphere (q.2-VertexDirections.center (head e) (headLeaf e))) := by
  rw [DiskPages.Placement.model,comp_apply,decode_placed,ReflectedForms.pair_apply]
  apply Prod.ext
  · have h := VertexDirections.circle (tail e) (tailLeaf e) p (congrArg Prod.fst (ends e).1)
    simpa only [EdgeReadout.leaves,(ends e).1] using h
  · have h := VertexDirections.sphere (head e) (headLeaf e) q (congrArg Prod.fst (ends e).2)
    simpa only [EdgeReadout.leaves,(ends e).2] using h

open private joinPair from Submission.Obl.Surgery__localizedTetrahedronTori.MovingVertices
open private coordinates from Submission.Obl.Surgery__localizedTetrahedronTori.LabelledVertices

private theorem differentiable_join {n m : ℕ}
    (c : VertexRows.Local n → RoundLink.LinkPlane) (s : VertexRows.Local m → RoundLink.LinkSpace)
    (L : Total →L[ℝ] VertexRows.Local n) (H : Total →L[ℝ] VertexRows.Local m) (z : Total)
    (hc : DifferentiableAt ℝ c (L z)) (hs : DifferentiableAt ℝ s (H z)) :
    DifferentiableAt ℝ (joinPair c s L H) z := by
  exact (hc.comp z L.differentiableAt).prodMk (hs.comp z H.differentiableAt)

theorem differentiable_edge (V : Four) {z : Total} (h : V.Regular z) (e : Fin 6) :
    DifferentiableAt ℝ (V.edgeMap e) z := by
  obtain ⟨⟨a₁,a₂,a₃⟩,⟨b₁,b₂,b₃⟩,⟨c₁,c₂,c₃⟩,⟨d₁,d₂,d₃⟩⟩ := h
  fin_cases e
  exacts [differentiable_join _ _ _ _ _ a₁ b₃, differentiable_join _ _ _ _ _ a₂ c₂,
    differentiable_join _ _ _ _ _ d₁ a₃, differentiable_join _ _ _ _ _ b₁ c₃,
    differentiable_join _ _ _ _ _ b₂ d₂, differentiable_join _ _ _ _ _ c₁ d₃]

theorem endpoint_pair (a b : Bool) (e : Fin 6) (z : Total) :
    let p := endpoint P M F a b (tail e) (tailLeaf e) (parameter z) (page (tail e) z)
    let q := endpoint P M F a b (head e) (headLeaf e) (parameter z) (page (head e) z)
    (Submission.Lib.SurgeryVertex.circle (p.2-VertexDirections.center (tail e) (tailLeaf e)).fst,
      Submission.Lib.SurgeryVertex.sphere (q.2-VertexDirections.center (head e) (headLeaf e))) =
      (vertexData P M F a b).edgeMap e z := by
  obtain ⟨r₀,r₁,r₂,r₃⟩ := restrict_vertexChart z
  obtain ⟨p₀,p₁,p₂,p₃⟩ := coordinates z
  have c₀ := r₀.symm.trans p₀
  have c₁ := r₁.symm.trans p₁
  have c₂ := r₂.symm.trans p₂
  have c₃ := r₃.symm.trans p₃
  fin_cases e <;>
    simp [endpoint,VertexDirections.center,tail,head,tailLeaf,headLeaf,ProductIntegral.layer,owner,headOwner,tailOwner,
      switchOn,localTime,page,vertexData,four,Four.edgeMap,joinPair,staticMap,movingMap,
      switchCircles,switchSpheres,stationaryFlags,movingFlags,c₀,c₁,c₂,c₃,timeFiber]

/-- All variables, including the two clocks, vary in this identity of germs. -/
theorem reflected_germ (a b : Bool) (e : Fin 6) {z : Total} (hz : z ∈ domain P M) :
    ((VertexSystem.system P M).disk.model (ProductIntegral.layer e) ∘ F.physicalPair a b ∘ ordered e ∘ total (VertexSystem.system P M) a b) =ᶠ[𝓝 z]
      (ReflectedForms.pair (tail e) (head e) ∘ (vertexData P M F a b).edgeMap e) := by
  let i := tail e
  let j := head e
  obtain ⟨hi,ki⟩ := room_and_height P M hz i
  obtain ⟨hj,kj⟩ := room_and_height P M hz j
  have ht := output_germ P M F a b i j (tailLeaf e) (neighbors e).1 parameter (page i) (page j) z
    (page_continuous i).continuousAt (page_continuous j).continuousAt hi ki hj
  have hh := output_germ P M F a b j i (headLeaf e) (neighbors e).2 parameter (page j) (page i) z
    (page_continuous j).continuousAt (page_continuous i).continuousAt hj kj hi
  filter_upwards [ht,hh] with x h₁ h₂
  simp only [slot_page] at h₁ h₂
  simp only [comp_apply,ordered,Selection.physicalPair,Prod.swap_prod_mk,base_total]
  rw [h₁,h₂,read_placed,endpoint_pair]

end
end Submission.Obl.Surgery__localizedTetrahedronTori.LabelledReadouts
