import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.RelativeApproximation
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.DiskComparison

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks

open Set Function Metric LeanEval.KnotTheory
open Lib.OrientedPolygonMoves
open Piccirillo__mapTriangleMoveThroughFinitePL (side disk disk_vertices Independent)
open Piccirillo__collarTriangulatedRegion (Formulas)
open scoped NNReal Topology

/-- Preserve all fibers over a marked collar and all incidences with a
closed obstacle while making a uniform polyhedral approximation. -/
theorem approximate_with_nonsingular_rim (h : R3 ≃ₜ R3) {D R C : Set R3}
    (hd : IsCompact D) (hr : IsCompact R) (hc : IsClosed C) (reg : ∀ x ∈ R, AffineGerm h x)
    (safe : ∀ x ∈ D, h x ∈ C → x ∈ R) {ε : ℝ} (pos : 0 < ε) :
    ∃ (f : R3 → R3) (k : ℝ≥0) (V : Set R3), Formulas f ∧ LipschitzWith k f ∧ IsOpen V ∧
      R ⊆ V ∧ EqOn f h V ∧ (∀ x ∈ V, ∀ y ∈ D, f x = f y → x = y) ∧
      (∀ x ∈ D, f x ∈ C ↔ h x ∈ C) ∧ ∀ x ∈ D, dist (f x) (h x) < ε := by
  obtain ⟨B,cb,rb,good⟩ := exists_compact_between hr (affineGerm_open h) reg
  obtain ⟨A,ca,ra,ab⟩ := exists_compact_between hr isOpen_interior rb
  let T := D \ interior B
  have ct : IsCompact T := hd.diff isOpen_interior
  let W := (C ∪ h '' A)ᶜ
  have ow : IsOpen W := (hc.union (ca.image h.continuous).isClosed).isOpen_compl
  have inside : h '' T ⊆ W := by
    rintro _ ⟨x,hx,rfl⟩ (hC|hA)
    · exact hx.2 (rb (safe x hx.1 hC))
    · exact hx.2 (ab (h.injective.mem_set_image.mp hA))
  obtain ⟨δ,hδ,buffer⟩ := (ct.image h.continuous).exists_thickening_subset_open ow inside
  obtain ⟨f,k,U,form,lip,_,bu,eq,near⟩ := relative_polyhedral_approximation h h.continuous hd cb
    (fun x hx => good hx) (lt_min pos hδ)
  have avoids {x : R3} (hx : x ∈ T) : f x ∈ W :=
    buffer (mem_thickening_iff.mpr ⟨h x,mem_image_of_mem h hx,(near x hx.1).trans_le (min_le_right ..)⟩)
  have fixed : EqOn f h B := eq.mono bu
  have fixedA : EqOn f h (interior A) := fixed.mono (interior_subset.trans (ab.trans interior_subset))
  refine ⟨f,k,interior A,form,lip,isOpen_interior,ra,fixedA,?_,?_,fun x hx => (near x hx).trans_le (min_le_left ..)⟩
  · intro x hx y hy same
    by_cases hb : y ∈ interior B
    · exact h.injective ((fixedA hx).symm.trans (same.trans (fixed (interior_subset hb))))
    · exact (avoids (show y ∈ T from ⟨hy,hb⟩) (Or.inr
        ⟨x,interior_subset hx,(fixedA hx).symm.trans same⟩)).elim
  · intro x hx
    by_cases hb : x ∈ interior B
    · rw [fixed (interior_subset hb)]
    · have ht : x ∈ T := ⟨hx,hb⟩
      exact ⟨fun hh => (avoids ht (Or.inl hh)).elim,fun hh => (hb (rb (safe x hx hh))).elim⟩

/-- Relative PL Dehn lemma on a parametrized triangle. A finite piecewise
affine singular disk has a nonsingular collar and all its interior lies in
the given open set. The embedded disk is required to retain its marked rim. -/
abbrev PolyhedralDehnLemma :=
  ∀ (a b c : R3) (p : R3 → R3) (O : Set R3), Independent a b c → ScaledDisplacementOn p (disk a b c) →
    IsOpen O → MapsTo p (disk a b c \ diskBoundary a b c) O →
    (∃ V : Set R3, IsOpen V ∧ diskBoundary a b c ⊆ V ∧
      ∀ x ∈ disk a b c ∩ V, ∀ y ∈ disk a b c, p x = p y → x = y) →
    ∃ g : R3 → R3, ScaledDisplacementOn g (disk a b c) ∧ InjOn g (disk a b c) ∧
      EqOn g p (diskBoundary a b c) ∧ MapsTo g (disk a b c \ diskBoundary a b c) O

/-- A topological disk with an already polygonal rim gives the nonsingular
collar required by the PL Dehn lemma, even when an obstacle touches the ends. -/
theorem relative_disk_filling_of_dehn (dehn : PolyhedralDehnLemma) : RelativeDiskFilling := by
  intro h a b c C ind reg compact _ clear
  have hd : IsCompact (disk a b c) := (toFinite ({a,b,c} : Set R3)).isCompact_convexHull ℝ
  have seg (u v : R3) : IsCompact (side u v) := (compact_cut_segments
    (D := side u v) ⟨{(u,v)},by simp⟩).1
  have rim : IsCompact (diskBoundary a b c) := (seg a b).union ((seg a c).union (seg c b))
  have ends {x : R3} (hx : x = a ∨ x = b) : x ∈ diskBoundary a b c :=
    Or.inl (hx.elim (fun e => e ▸ left_mem_segment ..) (fun e => e ▸ right_mem_segment ..))
  obtain ⟨f,k,V,form,lip,op,rv,eq,fiber,avoid,_⟩ := approximate_with_nonsingular_rim h hd rim compact.isClosed reg
    (fun x hx hh => ends (clear x hx hh)) (ε := 1) zero_lt_one
  have disp := scaled_displacement_of_germs f lip.continuous hd (fun _ _ =>
    ⟨form.choose,Filter.Eventually.of_forall form.choose_spec⟩)
  obtain ⟨g,dg,inj,match_,safe⟩ := dehn a b c f Cᶜ ind disp compact.isClosed.isOpen_compl
    (fun x hx bad => hx.2 (ends (clear x hx.1 ((avoid x hx.1).mp bad))))
    ⟨V,op,rv,fun x hx => fiber x hx.2⟩
  have exactR := match_.trans (eq.mono rv)
  refine ⟨g,dg,inj,exactR,fun x hx hc => ?_⟩
  by_cases hr : x ∈ diskBoundary a b c
  · exact clear x hx (exactR hr ▸ hc)
  · exact (safe ⟨hx,hr⟩ hc).elim

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks
