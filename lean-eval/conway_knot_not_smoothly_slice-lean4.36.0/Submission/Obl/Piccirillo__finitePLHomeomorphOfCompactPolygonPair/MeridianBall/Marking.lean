-- Adapted from this LOT tree, o156 (x0398, x0441), d1a9055, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/Marking.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall.Section
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Coning
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.SetCharts
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.AffineInverse

open Set Function Topology LeanEval.KnotTheory
open Submission.Lib.PolyhedralPairs Submission.Lib.PolyhedralTorus
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall

noncomputable section

theorem compact_triangle (p : AffineBasis (Fin 3) ℝ Plane) : IsCompact (triangle p) :=
  (finite_range p).isCompact_convexHull ℝ

def triangleRimInclusion (p : AffineBasis (Fin 3) ℝ Plane) : frontier (triangle p) → triangle p :=
  inclusion (compact_triangle p).isClosed.frontier_subset

theorem compact_formulas {S : Set R3} (hS : IsCompact S) (h : R3 ≃ₜ R3)
    (hloc : ∀ x ∈ S, HasAffineFormulasAt h x) :
    ∃ F : Finset (R3 →ᵃ[ℝ] R3), ∀ y ∈ S, ∃ L ∈ F, h y = L y := by
  obtain ⟨V,hV,hcov⟩ := cover_near_compact hS (f := h) (fun x hx => by
    obtain ⟨V,_,hi,hcov⟩ := (hloc x hx).small_cover h.continuous isOpen_univ (mem_univ x)
    exact ⟨V,hi,hcov⟩)
  obtain ⟨F,hF⟩ := formulas_of_cover hcov
  exact ⟨F,fun y hy => hF y (interior_subset (hV hy))⟩

/-- A disk chart can be given any finitely affine marking of its boundary circle.
Only the image of the circle under the original chart matters. -/
theorem mark_disk_chart (p : AffineBasis (Fin 3) ℝ Plane) {P : Set R3}
    (g : triangle p ≃ₜ P) (hg : ChartFormulas g) (v : Plane → R3)
    (hv : ContinuousOn v (frontier (triangle p))) (hi : InjOn v (frontier (triangle p)))
    (F : Finset (Plane →ᵃ[ℝ] R3)) (hF : ∀ x ∈ frontier (triangle p), ∃ L ∈ F, v x = L x)
    (he : v '' frontier (triangle p) = range (fun y => (g (triangleRimInclusion p y)).val)) :
    ∃ d : triangle p ≃ₜ P, ChartFormulas d ∧
      ∀ x : triangle p, x.val ∈ frontier (triangle p) → (d x).val = v x.val := by
  let T := triangle p
  have hc := compact_triangle p
  let : CompactSpace (frontier T) := isCompact_iff_compactSpace.mp
    (hc.of_isClosed_subset isClosed_frontier hc.isClosed.frontier_subset)
  let i := triangleRimInclusion p
  let a (x : frontier T) := v x.val
  let k (x : frontier T) := (g (i x)).val
  have ca : Continuous a := continuousOn_iff_continuous_domRestrict.mp hv
  have ck : Continuous k := continuous_subtype_val.comp
    (g.continuous.comp (continuous_inclusion hc.isClosed.frontier_subset))
  have ia : Injective a := fun x y h => Subtype.ext (hi x.2 y.2 h)
  have ik : Injective k := Subtype.val_injective.comp
    (g.injective.comp (inclusion_injective hc.isClosed.frontier_subset))
  have ha : range a = range k := (image_eq_range _ _).symm.trans he
  let A : frontier T ≃ₜ range a :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective a ia) (ca.subtype_mk _)
  let K : frontier T ≃ₜ range k :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective k ik) (ck.subtype_mk _)
  let u := A.trans ((Homeomorph.setCongr ha).trans K.symm)
  have hu (x : frontier T) : k (u x) = v x.val := by
    let y : range k := ⟨v x.val, ha ▸ mem_range_self (f := a) x⟩
    exact congrArg Subtype.val (K.apply_symm_apply y)
  have reg : closure (interior T) = T :=
    ((convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior
      ⟨_,p.centroid_mem_interior_convexHull⟩).trans hc.isClosed.closure_eq
  obtain ⟨G,hG⟩ := hg
  obtain ⟨M,hM⟩ := inverse_formulas_of_regular_source g hc reg G hG
  classical
  have uf : ChartFormulas u := by
    refine ⟨Finset.image₂ AffineMap.comp M F,fun x => ?_⟩
    obtain ⟨L,hL,eqL⟩ := hF x.val x.2
    obtain ⟨N,hN,eqN⟩ := hM (g (i (u x)))
    rw [g.symm_apply_apply] at eqN
    exact ⟨N.comp L,Finset.mem_image₂.mpr ⟨N,hN,L,hL,rfl⟩,
      eqN.trans (congrArg N ((hu x).trans eqL))⟩
  obtain ⟨U,hU⟩ := uf
  let c := Finset.univ.centroid ℝ p
  have cin : c ∈ interior T := p.centroid_mem_interior_convexHull
  obtain ⟨s,hs,A,hA⟩ := cone_basis_of_star_center p hc
    (radialCenter_of_convex (convex_convexHull ℝ _) cin) u U hU
  exact ⟨s.trans g, ChartFormulas.trans ⟨A,hA⟩ ⟨G,hG⟩, fun x hx => by
    have eq : s x = i (u ⟨x.val,hx⟩) := Subtype.ext (hs x hx)
    change (g (s x)).val = _
    rw [eq]
    exact hu ⟨x.val,hx⟩⟩

/-- It suffices to construct an unmarked finite-affine disk with the prescribed rim
as a set, lying in the union of the rim and the prescribed open side. -/
theorem spanning_of_unmarked (b : AffineBasis (Fin 4) ℝ R3) (p : AffineBasis (Fin 3) ℝ Plane)
    (h : R3 ≃ₜ R3) (hloc : ∀ x ∈ sectionDisk b ∩ frontier (solid b), HasAffineFormulasAt h x)
    {P : Set R3} (g : triangle p ≃ₜ P) (hg : ChartFormulas g)
    (hrim : range (fun y => (g (triangleRimInclusion p y)).val) =
      h '' (sectionDisk b ∩ frontier (solid b)))
    (hP : P ⊆ h '' (sectionDisk b ∩ frontier (solid b)) ∪ h '' interior (solid b)) :
    ∃ f : sectionDisk b ≃ₜ P, HasAffineFormulas f (sectionDisk b) ∧
      (∀ x : sectionDisk b, x.val ∈ frontier (solid b) → (f x).val = h x.val) ∧
      ∀ x : sectionDisk b, x.val ∉ frontier (solid b) → (f x).val ∈ h '' interior (solid b) := by
  classical
  let T := triangle p
  let φ := sectionMap b p
  let ψ := sectionProjection b p
  let C := sectionDisk b ∩ frontier (solid b)
  have hp := compact_triangle p
  have ha := leftInverse_sectionMap b p
  have him := sectionMap_image b p
  have hfr : φ '' frontier T = C := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      have hxT := hp.isClosed.frontier_subset hx
      exact ⟨him ▸ mem_image_of_mem φ hxT,(sectionMap_frontier b p hxT).2 hx⟩
    · rintro y ⟨hy,hb⟩
      obtain ⟨x,hx,rfl⟩ := him.symm ▸ hy
      exact ⟨x,(sectionMap_frontier b p hx).1 hb,rfl⟩
  have hxC : IsCompact C :=
    (him ▸ hp.image φ.continuous_of_finiteDimensional).inter_right isClosed_frontier
  obtain ⟨F,hF⟩ := compact_formulas hxC h hloc
  let v : Plane → R3 := h ∘ φ
  have he : v '' frontier T = range (fun y => (g (triangleRimInclusion p y)).val) := by
    rw [hrim]
    exact (image_comp h φ (frontier T)).trans (congrArg (h '' ·) hfr)
  obtain ⟨d,hd,hdv⟩ := mark_disk_chart p g hg v
    (h.continuous.comp φ.continuous_of_finiteDimensional).continuousOn
    (h.injective.comp ha.injective).injOn (F.image (fun L => L.comp φ))
    (fun x hx => by
      obtain ⟨L,hL,heL⟩ := hF _ (hfr ▸ mem_image_of_mem φ hx)
      exact ⟨L.comp φ,Finset.mem_image_of_mem _ hL,heL⟩) he
  let a := compactImageChart hp φ φ.continuous_of_finiteDimensional.continuousOn ha.injective.injOn him
  have ae (x : T) : (a x).val = φ x.val := rfl
  have ai (y : sectionDisk b) : (a.symm y).val = ψ y.val := by
    have eq := congrArg Subtype.val (a.apply_symm_apply y)
    exact (ha _).symm.trans (congrArg ψ eq)
  let f := a.symm.trans d
  have af : ChartFormulas a.symm := ⟨{ψ},fun y => ⟨ψ,by simp,ai y⟩⟩
  obtain ⟨G,hG⟩ := af.trans hd
  have rim (y : sectionDisk b) (hy : y.val ∈ frontier (solid b)) : (f y).val = h y.val := by
    let x := a.symm y
    have eq : φ x.val = y.val := congrArg Subtype.val (a.apply_symm_apply y)
    have hx := (sectionMap_frontier b p x.2).1 (eq ▸ hy)
    exact (hdv x hx).trans (congrArg h eq)
  refine ⟨f,⟨G,fun y _ => hG y⟩,rim,fun y hy => (hP (f y).2).resolve_left ?_⟩
  rintro ⟨z,⟨hz,hzB⟩,eq⟩
  have eq' := (rim ⟨z,hz⟩ hzB).trans eq
  exact hy ((congrArg Subtype.val (f.injective (Subtype.ext eq'))) ▸ hzB)

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall
