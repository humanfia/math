-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/CriticalCell.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.VertexFreeFilling
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.TerminalFilling

/-! The single critical vertex needed for filling the actual image of a tetrahedron. -/

open Set Filter LeanEval.KnotTheory
open scoped Topology
open Submission.Lib.PolyhedralPairs Submission.Lib.PolyhedralTorus

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

theorem CutHistory.original_germ {q : Frame} {O S : Set R3} (h : CutHistory q O S)
    {v : R3} (hv : v ∈ S) (hf : height q v ∉ Prod.fst '' h.caps) :
    ∀ᶠ x in 𝓝 v, x ∈ S ↔ x ∈ O := by
  have hw := h.at_fresh hf hv rfl
  have hr (a : HorizontalDisk) (ha : a ∈ h.caps) (hx : v ∈ a.rim q) : False :=
    hf ⟨a,ha,(HorizontalDisk.height_on (a.rim_subset q hx)).symm⟩
  have hn := (h.finite_caps.image Prod.fst).isClosed.isOpen_compl.mem_nhds hf
  filter_upwards [h.locally_original v hw hr,(height q).continuous_of_finiteDimensional.continuousAt.preimage_mem_nhds hn]
    with x hx hgood
  exact ⟨fun hmem => hx.mp (h.at_fresh hgood hmem rfl),fun hmem => h.wall_in (hx.mpr hmem)⟩

/-- The only remaining ball case. The original vertex can either belong to the
descendant with its original local surface, or have a neighborhood disjoint from it. -/
def CriticalVertexFilling (b : AffineBasis (Fin 4) ℝ R3) (B : Mesh) (q : Frame) (r : R3 → ℝ) : Prop :=
  ∀ (S : Set R3), Marked b S → ∀ h : CutHistory q B.space S,
    Disjoint (Prod.fst '' h.caps) (height q '' B.vertices) →
    ∀ v ∈ B.vertices, height q v ∈ height q '' S →
      (∀ w ∈ B.vertices, height q w ∈ height q '' S → w = v) →
      (∀ x ∈ S, |height q x - height q v| < r v) →
      ((v ∈ S ∧ ∀ᶠ x in 𝓝 v, x ∈ S ↔ x ∈ B.space) ∨ (∀ᶠ x in 𝓝 v, x ∉ S)) →
      BoundsPLBall S

theorem marked_fill_of_critical {b : AffineBasis (Fin 4) ℝ R3} (B : Mesh) (hb : B.faces.Finite)
    (hT : SurfaceTriangles B) (hm : Marked b B.space) (q : Frame) (hq : InjOn (height q) B.vertices)
    (r : R3 → ℝ) (hr : ∀ v ∈ B.vertices, 0 < r v) (critical : CriticalVertexFilling b B q r) :
    BoundsPLBall B.space := by
  obtain ⟨m,mf⟩ := hm
  let _ : ChartedSpace SlicePlane (frontier (solid b)) := (charted_tetrahedron_boundary b).some
  let _ : ChartedSpace SlicePlane B.space := m.chartedSpace
  apply fill_from_one_vertex B hb q hq ⟨m,mf⟩ r hr
  intro S hs h hdis hunique hnarrow
  by_cases hv : ∃ v ∈ B.vertices, height q v ∈ height q '' S
  · obtain ⟨v,hv,hvs⟩ := hv
    apply critical S hs h hdis v hv hvs (fun w hw hws => hunique ⟨hw,hws⟩ ⟨hv,hvs⟩) (hnarrow v hv hvs)
    by_cases hmem : v ∈ S
    · exact Or.inl ⟨hmem,h.original_germ hmem (fun hcap => disjoint_left.mp hdis hcap (mem_image_of_mem _ hv))⟩
    · exact Or.inr (hs.compact.isClosed.isOpen_compl.mem_nhds hmem)
  · exact fill_vertex_free hb hT hs h (fun v hv' he => hv ⟨v,hv',he⟩)

/-- The initial solid is explicitly the ambient image of a tetrahedron.
The critical slab argument can use its volume, its regular-closed identity and its
entire frontier while filling the descendants. -/
theorem ambient_cell_of_critical (b : AffineBasis (Fin 4) ℝ R3) (e : R3 ≃ₜ R3)
    (F : Finset (R3 →ᵃ[ℝ] R3)) (hF : ∀ x ∈ frontier (solid b), ∃ L ∈ F, e x = L x)
    (critical : ∀ B : Mesh, B.faces.Finite → B.space = frontier (e '' solid b) →
      SurfaceTriangles B → Marked b B.space → ∃ q : Frame, InjOn (height q) B.vertices ∧
        ∃ r : R3 → ℝ, (∀ v ∈ B.vertices, 0 < r v) ∧ CriticalVertexFilling b B q r) :
    ∃ d : solid b ≃ₜ (e '' solid b),
      (∀ x : solid b, x.val ∈ frontier (solid b) → (d x).val = e x) ∧ HasAffineFormulas d (solid b) := by
  let m := e.image (frontier (solid b))
  have mf : ChartFormulas m := ⟨F,fun x => hF x x.2⟩
  obtain ⟨B,hb,he,hT,_⟩ := marked_sphere_mesh b m mf
  let f := m.trans (Homeomorph.setCongr he.symm)
  have hh : Marked b B.space := ⟨f,mf.trans (.of_ambient
    Submission.Obl.Piccirillo__collarTriangulatedRegion.Formulas.id (fun _ => rfl))⟩
  obtain ⟨q,hq,r,hr,hc⟩ := critical B hb (he.trans (e.image_frontier _)) hT hh
  have filled := marked_fill_of_critical B hb hT hh q hq r hr hc
  exact mark_bounded_frontier b.ind e F hF (he ▸ filled)

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
