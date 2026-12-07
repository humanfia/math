-- Adapted from this LOT tree, o156 (x0398, x0441), d1a9055, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/WallDisk.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall.Marking
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall.SimplexCollar
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.TrianglePolygon
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.FacetRoof
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.BallChart

open Set Function Topology LeanEval.KnotTheory
open Submission.Lib.PolyhedralPairs Submission.Lib.PolyhedralTorus
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall

noncomputable section

/-- Push a parametrized disk in a tetrahedral wall into the solid, retaining its rim. -/
theorem push_wall_disk (b : AffineBasis (Fin 4) ℝ R3) (p : AffineBasis (Fin 3) ℝ Plane)
    {K : Set R3} (hK : K ⊆ frontier (solid b)) (d : triangle p ≃ₜ K) (hd : ChartFormulas d) :
    ∃ (P : Set R3) (f : triangle p ≃ₜ P), ChartFormulas f ∧
      (∀ x : triangle p, x.val ∈ frontier (triangle p) → (f x).val = (d x).val) ∧
      ∀ x : triangle p, x.val ∈ interior (triangle p) → (f x).val ∈ interior (solid b) := by
  classical
  let T := triangle p
  let r (x : Plane) := (8:ℝ)⁻¹ * FacetRoof.height p x
  have rc : Continuous r := continuous_const.mul (FacetRoof.continuous_height p)
  have rf : Formulas r := (FacetRoof.formulas_height p).smul (8:ℝ)⁻¹
  have rn (x : T) : r x.val ∈ Icc 0 (1/8 : ℝ) := by
    have h := (FacetRoof.le_height p x.val 0).2
      ((congrArg (x.val ∈ ·) p.convexHull_eq_nonneg_coord).mp x.2)
    dsimp [r]
    constructor <;> linarith [FacetRoof.height_le_one p x.val]
  let z (x : T) := ((d x).val,r x.val)
  have zm (x : T) : z x ∈ frontier (solid b) ×ˢ Icc 0 (1/8 : ℝ) := ⟨hK (d x).2,rn x⟩
  have zc : Continuous z := (continuous_subtype_val.comp d.continuous).prodMk
    (rc.comp continuous_subtype_val)
  let v := wallCollar b ∘ z
  have vc := (continuous_wallCollar b).comp zc
  have vi : Injective v := fun x y h => d.injective (Subtype.ext
    (congrArg Prod.fst (injOn_wallCollar b (zm x) (zm y) h)))
  let : CompactSpace T := isCompact_iff_compactSpace.mp (compact_triangle p)
  let f : T ≃ₜ range v :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective v vi) (vc.subtype_mk _)
  refine ⟨range v,f,?_,?_,?_⟩
  · obtain ⟨D,hD⟩ := hd
    obtain ⟨H,hH⟩ := rf
    obtain ⟨A,hA⟩ := formulas_wallCollar b
    refine ⟨Finset.image₂ AffineMap.comp A (Finset.image₂ AffineMap.prod D H),fun x => ?_⟩
    obtain ⟨a,ha,ea⟩ := hA (z x)
    obtain ⟨m,hm,em⟩ := hD x
    obtain ⟨n,hn,en⟩ := hH x.val
    exact ⟨a.comp (m.prod n),Finset.mem_image₂.mpr ⟨a,ha,_,Finset.mem_image₂.mpr ⟨m,hm,n,hn,rfl⟩,rfl⟩,
      ea.trans (congrArg a (Prod.ext em en))⟩
  · intro x hx
    have h := (FacetRoof.height_pos p x.val).not.mpr hx.2
    have er : r x.val = 0 := le_antisymm (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (not_lt.mp h)) (rn x).1
    change wallCollar b ((d x).val,r x.val) = (d x).val
    rw [er]
    exact wallCollar_zero b (((finite_range b).isCompact_convexHull ℝ).isClosed.frontier_subset (hK (d x).2))
  · intro x hx
    apply wallCollar_interior b (((finite_range b).isCompact_convexHull ℝ).isClosed.frontier_subset (hK (d x).2))
    exact ⟨mul_pos (by norm_num) ((FacetRoof.height_pos p x.val).2 hx),(rn x).2⟩

/-- Fill a finitely affine marked rim on the boundary of a tetrahedron by a proper disk. -/
theorem fill_tetrahedral_wall (b : AffineBasis (Fin 4) ℝ R3) (p : AffineBasis (Fin 3) ℝ Plane)
    (u : Plane → R3) (hu : ContinuousOn u (frontier (triangle p))) (hi : InjOn u (frontier (triangle p)))
    (hS : u '' frontier (triangle p) ⊂ frontier (solid b)) (F : Finset (Plane →ᵃ[ℝ] R3))
    (hF : ∀ x ∈ frontier (triangle p), ∃ A ∈ F, u x = A x) :
    ∃ (P : Set R3) (f : triangle p ≃ₜ P), ChartFormulas f ∧
      (∀ x : triangle p, x.val ∈ frontier (triangle p) → (f x).val = u x.val) ∧
      ∀ x : triangle p, x.val ∈ interior (triangle p) → (f x).val ∈ interior (solid b) := by
  let J := trianglePolygon p
  have hR : J.closedRegion = triangle p := trianglePolygon_region p
  have hC : J.carrier = frontier (triangle p) := J.frontier_closedRegion.symm.trans (congrArg frontier hR)
  obtain ⟨D⟩ := divide_tetrahedral_sphere b J u (hC ▸ hu) (hC ▸ hi)
    (hC ▸ hS.subset) (hC ▸ hS.not_subset) F (hC ▸ hF)
  let s : triangle p ≃ₜ J.closedRegion := Homeomorph.setCongr hR.symm
  let d := s.trans (D.chart false)
  have hd : ChartFormulas d := (ChartFormulas.of_ambient Formulas.id (d := s) (fun _ => rfl)).trans (D.forward false)
  have hK : D.side false ⊆ frontier (solid b) := subset_union_left.trans D.cover.subset
  obtain ⟨P,f,hf,he,hint⟩ := push_wall_disk b p hK d hd
  exact ⟨P,f,hf,fun x hx => (he x hx).trans (D.on_rim false (s x) (hC ▸ hx)),hint⟩

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall
