import Submission.Lib.PolyhedralPairs
import Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL.Geometry

open Set Function LeanEval.KnotTheory AffineMap
open Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL
open Submission.Lib.PolyhedralPairs (solid)
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.DiskSweep.ThinTriangle
noncomputable section

private theorem opposite_misses {a b c : R3} (hi : Independent a b c) : c ∉ side a b := by
  obtain ⟨A,aa,bb,cc⟩ := hi 0 0 1
  intro hc
  have zero := ((convex_singleton (𝕜 := ℝ) (0:ℝ)).affine_preimage A).segment_subset
    (show a ∈ A ⁻¹' {0} from aa) (show b ∈ A ⁻¹' {0} from bb) hc
  exact one_ne_zero (cc.symm.trans zero)

private theorem independent_triple {a b c : R3} (hi : Independent a b c) :
    AffineIndependent ℝ (![c,a,b] : Fin 3 → R3) := by
  rw [affineIndependent_iff_not_collinear_set]
  intro col
  rcases col.wbtw_or_wbtw_or_wbtw with e|e|e
  all_goals first
    | exact opposite_misses hi e.symm.mem_segment
    | exact opposite_misses hi.rotate e.symm.mem_segment
    | exact opposite_misses hi.rotate.rotate e.symm.mem_segment

/-- Complete the three fixed corners to a spatial affine frame, with the
opposite vertex first and the two endpoints last. -/
theorem frame_of_triangle {a b c : R3} (hi : Independent a b c) :
    ∃ B : AffineBasis (Fin 4) ℝ R3, B 1 = c ∧ B 2 = a ∧ B 3 = b := by
  classical
  let v : Fin 3 → R3 := ![c,a,b]
  have iv : AffineIndependent ℝ v := independent_triple hi
  obtain ⟨d,hd⟩ : ∃ x : R3, x ∉ affineSpan ℝ (range v) := by
    by_contra! all
    have top : affineSpan ℝ (range v) = ⊤ := top_unique (fun x _ => all x)
    have := iv.affineSpan_eq_top_iff_card_eq_finrank_add_one.mp top
    simp [R3] at this
  let w : Fin 4 → R3 := Fin.cons d v
  have base : AffineIndepOn ℝ w (range (Fin.succ : Fin 3 → Fin 4)) := by
    apply (affineIndepOn_range_iff (Fin.succ_injective _) w).mpr
    simpa [w,Function.comp_def] using iv
  have off : w 0 ∉ affineSpan ℝ (w '' range (Fin.succ : Fin 3 → Fin 4)) := by
    simpa [w,← range_comp,Function.comp_def] using hd
  have full : AffineIndependent ℝ w := by
    apply affineIndepOn_univ_iff.mp
    have cases : insert (0 : Fin 4) (range (Fin.succ : Fin 3 → Fin 4)) = univ := by
      ext i
      fin_cases i <;> decide
    exact cases ▸ base.insert off
  exact ⟨⟨w,full,full.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [R3])⟩,rfl,rfl,rfl⟩

def tips (B : AffineBasis (Fin 4) ℝ R3) (r : ℝ) : Fin 4 → R3 :=
  ![lineMap (B 1) (B 0) (-r),lineMap (B 1) (B 0) r,B 2,B 3]

def mass (B : AffineBasis (Fin 4) ℝ R3) := B.coord 0 + B.coord 1

def weights (B : AffineBasis (Fin 4) ℝ R3) (r : ℝ) : Fin 4 → R3 →ᵃ[ℝ] ℝ :=
  ![(1/2 : ℝ) • (mass B - r⁻¹ • B.coord 0),
    (1/2 : ℝ) • (mass B + r⁻¹ • B.coord 0),B.coord 2,B.coord 3]

theorem tip_weights (B : AffineBasis (Fin 4) ℝ R3) {r : ℝ} (hr : 0 < r) (i j : Fin 4) :
    weights B r j (tips B r i) = if j = i then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [weights,tips,mass,AffineMap.apply_lineMap,AffineMap.lineMap_apply_ring,
      smul_eq_mul,hr.ne',field] <;> ring

/-- Thicken the face at its third vertex. The two boundary attachment points
stay fixed for every positive thickness. -/
def frame (B : AffineBasis (Fin 4) ℝ R3) {r : ℝ} (hr : 0 < r) : AffineBasis (Fin 4) ℝ R3 := by
  classical
  let f : R3 →ᵃ[ℝ] R3 := ∑ j, ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (B j)).toAffineMap.comp (weights B r j)
  have back : f ∘ tips B r = B := by
    funext i
    simp [f,Function.comp_apply,tip_weights B hr,ite_smul]
  have ind : AffineIndependent ℝ (tips B r) := AffineIndependent.of_comp f (back ▸ B.ind)
  exact ⟨tips B r,ind,ind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [R3])⟩

theorem frame_coord (B : AffineBasis (Fin 4) ℝ R3) {r : ℝ} (hr : 0 < r) (j : Fin 4) :
    (frame B hr).coord j = weights B r j := by
  apply AffineMap.ext_on (frame B hr).tot
  rintro _ ⟨i,rfl⟩
  rw [AffineBasis.coord_apply]
  exact (tip_weights B hr i j).symm

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.DiskSweep.ThinTriangle
