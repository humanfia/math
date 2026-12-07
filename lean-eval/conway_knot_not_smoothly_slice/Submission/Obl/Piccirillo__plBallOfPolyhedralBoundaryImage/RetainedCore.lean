-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/RetainedCore.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.CriticalModel
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.ClippedExterior
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.CoreHistory

open Set Filter Geometry LeanEval.KnotTheory
open scoped Topology
open Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slab (Space ProductOn)
namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

/-- A fresh original height has a closed, cap-free neighborhood strictly
inside any prescribed open interval. -/
theorem CutHistory.gap {q : Frame} {O S : Set R3} (h : CutHistory q O S)
    {a c b : ℝ} (hc : c ∈ Ioo a b) (hf : c ∉ Prod.fst '' h.caps) :
    ∃ l u, a < l ∧ l < c ∧ c < u ∧ u < b ∧ Disjoint (Icc l u) (Prod.fst '' h.caps) := by
  let E := Prod.fst '' h.caps
  have hn := (isOpen_Ioo.inter (h.finite_caps.image Prod.fst).isClosed.isOpen_compl).mem_nhds
    (show c ∈ Ioo a b ∩ Eᶜ from ⟨hc,hf⟩)
  obtain ⟨a',b',hc',hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hn
  obtain ⟨l,hal,hl⟩ := exists_between hc'.1
  obtain ⟨u,hu,hub⟩ := exists_between hc'.2
  have sub : Icc l u ⊆ Ioo a' b' := fun x hx => ⟨hal.trans_le hx.1,hx.2.trans_lt hub⟩
  have hlu := hl.trans hu
  exact ⟨l,u,(hs (sub (left_mem_Icc.mpr hlu.le))).1.1,hl,hu,
    (hs (sub (right_mem_Icc.mpr hlu.le))).1.2,
    disjoint_left.mpr (fun x hx => (hs (sub hx)).2)⟩

/-- A cap-free clipped block in the critical model has one of two possible
traces. In either case its exchanged exterior wall is stationary between the
two clipping planes. -/
theorem CriticalModel.classify {P S : Set R3} {B : Mesh} {q : Frame} {v : R3} {r : ℝ}
    (m : CriticalModel P B q v r) (hs : B.space = frontier P) (hv : v ∈ B.vertices)
    (h : CutHistory q B.space S) {l u : ℝ} (hl : l < height q v) (hu : height q v < u)
    (hI : Icc l u ⊆ criticalInterval q v r) (fresh : Disjoint (Icc l u) (Prod.fst '' h.caps)) :
    let C := solid m.core ∩ (height q) ⁻¹' Icc l u
    ((v ∈ S ∧ S ∩ C = frontier P ∩ C) ∨
      (v ∉ S ∧ ∀ x ∈ S, height q x = height q v → x ∉ solid m.core)) ∧
    ProductOn m.chart q (Ioo l u) (height q v) (exteriorChild P S C) := by
  let C := solid m.core ∩ (height q) ⁻¹' Icc l u
  have center : height q v ∈ Ioo l u := ⟨hl,hu⟩
  obtain ⟨block⟩ := m.clipped l u hl hu
  have hp : v ∈ frontier P ∩ C := ⟨hs ▸ B.vertices_subset_space hv,
    interior_subset m.inside,Ioo_subset_Icc_self center⟩
  have freshC {x : R3} (hx : x ∈ C) : height q x ∈ Icc l u := hx.2
  have dichotomy {O : Set R3} (hh : CutHistory q O S) (he : O = frontier P)
      (hn : Disjoint (Icc l u) (Prod.fst '' hh.caps)) :
      (v ∈ S → S ∩ C = frontier P ∩ C) ∧ (v ∉ S → Disjoint S C) := by
    subst O
    exact hh.halfspace_block block (fun _ hx => disjoint_left.mp hn (freshC hx)) hp
  obtain ⟨keep,miss⟩ := dichotomy h hs fresh
  constructor
  · by_cases here : v ∈ S
    · exact Or.inl ⟨here,keep here⟩
    · refine Or.inr ⟨here,fun x hx hz hxT => disjoint_left.mp (miss here) hx ⟨hxT,?_⟩⟩
      change height q x ∈ Icc l u
      exact hz.symm ▸ Ioo_subset_Icc_self center
  · have small : Ioo l u ⊆ criticalInterval q v r := Ioo_subset_Icc_self.trans hI
    have wall : ProductOn m.chart q (Ioo l u) (height q v) (B.space \ interior (solid m.core)) :=
      fun w t ht => m.wall_product w t (small ht)
    have inherited : ProductOn m.chart q (Ioo l u) (height q v) (S \ interior (solid m.core)) :=
      h.product_on m.chart m.leaves isPreconnected_Ioo center m.anchor
        (fresh.mono_left Ioo_subset_Icc_self) (X := (interior (solid m.core))ᶜ) wall
    exact exterior_child_product q m.chart m.leaves center ((finite_range m.core).isCompact_convexHull ℝ).isClosed
      inherited (fun w t ht => m.solid_product w t (small ht)) (fun w t ht => m.rim_product w t (small ht))

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
