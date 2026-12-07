import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.RaisedMeridianDisk
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut.MarkedCapPolygon
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut.PolygonRegion

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut

open Set Function Filter Geometry LeanEval.KnotTheory
open scoped Topology
open Schoenflies (Plane)
open MeridianBall (triangle sectionProjection sectionMap sectionDisk)
open Submission.Lib.PolyhedralPairs (solid)
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise (PolygonalCircle)
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage (ChartFormulas)

/-- Two physical PL arcs in one disk run between the same collars in a
curved tube. Its cap cuts are measured after applying the original inverse.
The separating transverse coordinate, the four marked arcs and their
filled polygonal region all belong to the same finite disk chart. -/
theorem physical_cap_polygon (b : AffineBasis (Fin 4) ℝ R3)
    (p : AffineBasis (Fin 3) ℝ Plane) (h : R3 ≃ₜ R3)
    (nearby : ∀ x ∈ sectionDisk b ∩ frontier (solid b),
      ∃ F : Finset (R3 →ᵃ[ℝ] R3), ∀ᶠ y in 𝓝 x, ∃ L ∈ F, h y = L y)
    (v : R3) (vertical : (sectionProjection b p).linear v = 0) (q : R3 →ᵃ[ℝ] ℝ)
    (rise : q.linear v = 1) (zero : ∀ z, q (sectionMap b p z) = 0)
    {W : Set R3} (ow : IsOpen W)
    (cylinder : ∀ z ∈ triangle p, ∀ s ∈ Icc (0 : ℝ) 1, h (s • v +ᵥ sectionMap b p z) ∈ W)
    {a₀ a₁ b₀ b₁ : ℝ} (low : 0 ≤ a₀) (al : a₀ < a₁) (gap : a₁ ≤ b₀) (bl : b₀ < b₁) (high : b₁ < 1)
    (F G : Finset (R3 →ᵃ[ℝ] ℝ))
    (lowF : ∀ y ∈ W, q (h.symm y) ∈ Ioo a₀ a₁ → ∃ L ∈ F, q (h.symm y) = L y)
    (highF : ∀ y ∈ W, q (h.symm y) ∈ Ioo b₀ b₁ → ∃ L ∈ G, q (h.symm y) = L y) :
    ∃ (T : SimplicialComplex ℝ R3) (_ : T.faces.Finite) (d : triangle p ≃ₜ T.space),
      T.space ⊆ W ∧ ChartFormulas d ∧
      ∃ H : C(Plane,ℝ), (∀ x : triangle p, H x.val = q (h.symm (d x).val)) ∧
        ∃ l ∈ Ioo a₀ a₁, ∃ r ∈ Ioo b₀ b₁,
        ∃ (P : CapPolygon (triangle p) H (fun x => p.coord 2 (sectionProjection b p (h.symm (d x).val))) l r)
          (J : PolygonalCircle),
        J.carrier = (P.first.carrier ∪ P.top) ∪ (P.second.carrier ∪ P.bottom) ∧
        J.closedRegion ⊆ interior (triangle p) := by
  classical
  let A := triangle p
  let C := middleFibers p (1/4) (3/4)
  let V := (q ∘ h.symm) ⁻¹' Ioi b₁
  have ov : IsOpen V := isOpen_Ioi.preimage (q.continuous_of_finiteDimensional.comp h.symm.continuous)
  have cap (z : Plane) (_ : z ∈ C) : h (v +ᵥ sectionMap b p z) ∈ V := by
    change b₁ < q (h.symm (h (v +ᵥ sectionMap b p z)))
    rw [h.symm_apply_apply,q.map_vadd,rise,zero,vadd_eq_add,add_zero]
    exact high
  obtain ⟨T,fin,d,inside,df,mark,_,cross⟩ := raised_meridian_disk b p h nearby v vertical
    (middleFibers_closed p _ _) (middleFibers_interior p (by norm_num) (by norm_num))
    ow ov cylinder cap
  let f : C(A,R3) := ⟨fun x => h.symm (d x).val,h.symm.continuous.comp
    (continuous_subtype_val.comp d.continuous)⟩
  let π : C(A,Plane) := ⟨fun x => sectionProjection b p (f x),
    (sectionProjection b p).continuous_of_finiteDimensional.comp f.continuous⟩
  let depth : C(A,ℝ) := ⟨q ∘ f,q.continuous_of_finiteDimensional.comp f.continuous⟩
  have ca : IsClosed A := ((finite_range p).isCompact_convexHull ℝ).isClosed
  obtain ⟨H,extH⟩ := depth.exists_restrict_eq ca
  have value (x : A) : H x.val = q (h.symm (d x).val) := DFunLike.congr_fun extH x
  have markF (x : A) (hx : x.val ∈ frontier A) : f x = sectionMap b p x.val :=
    (congrArg h.symm (mark x hx)).trans (h.symm_apply_apply _)
  have fix (x : A) (hx : x.val ∈ frontier A) : π x = x.val :=
    (congrArg (sectionProjection b p) (markF x hx)).trans (MeridianBall.leftInverse_sectionMap b p _)
  have rim (z : Plane) (hz : z ∈ frontier A) : H z ≤ a₀ := by
    let x : A := ⟨z,ca.frontier_subset hz⟩
    have eq : H z = 0 := (value x).trans ((congrArg q (markF x hz)).trans (zero _))
    exact eq ▸ low
  have topper (x : A) (hx : π x ∈ C) : b₁ ≤ H x.val := by
    rw [value]
    exact (show b₁ < q (h.symm (d x).val) from cross ⟨(d x).property,hx⟩).le
  obtain ⟨D,des⟩ := df
  have formulas {a e : ℝ} (F : Finset (R3 →ᵃ[ℝ] ℝ))
      (physical : ∀ y ∈ W, q (h.symm y) ∈ Ioo a e → ∃ L ∈ F, q (h.symm y) = L y)
      (x : A) (hx : H x.val ∈ Ioo a e) :
      ∃ L ∈ Finset.image₂ AffineMap.comp F D, H x.val = L x.val := by
    obtain ⟨L,hL,eq⟩ := physical (d x).val (inside (d x).property) (value x ▸ hx)
    obtain ⟨M,hM,form⟩ := des x
    exact ⟨L.comp M,Finset.mem_image₂.mpr ⟨L,hL,M,hM,rfl⟩,(value x).trans (eq.trans (congrArg L form))⟩
  obtain ⟨l,hl,r,hr,⟨P⟩⟩ := cap_polygon_of_height p π fix H al gap bl
    (show (0:ℝ) < 1/4 by norm_num) (show (1/4:ℝ) < 3/4 by norm_num) (show (3/4:ℝ) < 1 by norm_num)
    rim topper _ _ (formulas F lowF) (formulas G highF)
  obtain ⟨J,car,region⟩ := polygonal_region_in_convex P.jordan P.polygonal (convex_convexHull ℝ (range p)).interior P.inside
  exact ⟨T,fin,d,inside,⟨D,des⟩,H,value,l,hl,r,hr,P,J,car,region⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut
