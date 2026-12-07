import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.TriangleFrame
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.PolyhedralTaper
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.PolytopeCuts
import Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL.Expansion

open Set Function Filter Topology Geometry LeanEval.KnotTheory AffineMap
open Submission.Lib.PolyhedralPairs (solid)
open Submission.Lib.PolyhedralRegions
open Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.DiskSweep.ThinTriangle
noncomputable section

theorem tips_midpoint (B : AffineBasis (Fin 4) ℝ R3) (r : ℝ) :
    midpoint ℝ (tips B r 0) (tips B r 1) = B 1 := by
  change midpoint ℝ (lineMap (B 1) (B 0) (-r)) (lineMap (B 1) (B 0) r) = _
  rw [← AffineMap.map_midpoint]
  simp [midpoint_eq_smul_add]

private theorem solid_mono (B : AffineBasis (Fin 4) ℝ R3) {r : ℝ} (hr : 0 < r) (ht : r ≤ 1) :
    solid (tips B r) ⊆ solid (tips B 1) := by
  let D := solid (tips B 1)
  have conv : Convex ℝ D := convex_convexHull ..
  have vertex (i : Fin 4) : tips B 1 i ∈ D := subset_convexHull _ _ (mem_range_self i)
  have span (t : ℝ) (hm : t ∈ Icc (-1) 1) : lineMap (B 1) (B 0) t ∈ D := by
    let A : ℝ →ᵃ[ℝ] R3 := lineMap (B 1) (B 0)
    have st : t ∈ segment ℝ (-1 : ℝ) 1 := (segment_eq_Icc (by norm_num : (-1:ℝ) ≤ 1)).symm ▸ hm
    have hs := mem_image_of_mem A st
    rw [image_segment] at hs
    exact conv.segment_subset (vertex 0) (vertex 1) hs
  apply convexHull_min _ conv
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · exact span (-r) ⟨by linarith,by linarith⟩
  · exact span r ⟨by linarith,ht⟩
  · exact vertex 2
  · exact vertex 3

private theorem height_zero_mem (B : AffineBasis (Fin 4) ℝ R3) (r : ℝ) {x : R3}
    (hs : x ∈ solid (tips B r)) (flat : B.coord 0 x = 0) : x ∈ disk (B 2) (B 3) (B 1) := by
  let m : R3 →ᵃ[ℝ] R3 := AffineMap.id ℝ R3 -
    ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (B 0 - B 1)).toAffineMap.comp (B.coord 0)
  have core (t : ℝ) : m (lineMap (B 1) (B 0) t) = B 1 := by
    change lineMap (B 1) (B 0) t - (B.coord 0 (lineMap (B 1) (B 0) t)) • (B 0 - B 1) = B 1
    rw [AffineMap.apply_lineMap]
    simp only [AffineBasis.coord_apply,show (0 : Fin 4) ≠ 1 by decide,ite_false,ite_true,
      lineMap_apply_ring,mul_zero,mul_one,zero_add]
    rw [lineMap_apply_module]
    module
  have fixed {y : R3} (hy : B.coord 0 y = 0) : m y = y := by
    change y - B.coord 0 y • (B 0 - B 1) = y
    rw [hy,zero_smul,sub_zero]
  have sub : range (m ∘ tips B r) ⊆ disk (B 2) (B 3) (B 1) := by
    obtain ⟨a,b,c⟩ := disk_vertices (B 2) (B 3) (B 1)
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact core (-r) ▸ c
    · exact core r ▸ c
    · exact fixed (by simp : B.coord 0 (B 2) = 0) ▸ a
    · exact fixed (by simp : B.coord 0 (B 3) = 0) ▸ b
  have atx : m x ∈ convexHull ℝ (range (m ∘ tips B r)) := by
    rw [range_comp,← m.image_convexHull]
    exact mem_image_of_mem m hs
  exact fixed flat ▸ convexHull_min sub (convex_convexHull ..) atx

private theorem tapered {B : AffineBasis (Fin 4) ℝ R3} {r : ℝ} (hr : 0 < r) {x : R3}
    (hx : x ∈ interior (solid (tips B r))) : |B.coord 0 x| < r * mass B x := by
  change x ∈ interior (convexHull ℝ (range (frame B hr))) at hx
  rw [(frame B hr).interior_convexHull] at hx
  have h₀ := hx 0
  have h₁ := hx 1
  rw [frame_coord B hr] at h₀ h₁
  change 0 < (1/2 : ℝ) * (mass B x - r⁻¹ * B.coord 0 x) at h₀
  change 0 < (1/2 : ℝ) * (mass B x + r⁻¹ * B.coord 0 x) at h₁
  have small : r⁻¹ * B.coord 0 x < mass B x := by linarith
  have large : - (r⁻¹ * B.coord 0 x) < mass B x := by linarith
  have pos := mul_lt_mul_of_pos_left small hr
  have neg := mul_lt_mul_of_pos_left large hr
  rw [← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul] at pos
  rw [mul_neg,← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul] at neg
  exact abs_lt.mpr ⟨by linarith, pos⟩

/-- An empty triangle in a polygonal move is the middle section of a solid
tetrahedron whose interior misses the entire attached arc. -/
theorem exists_clear_tetrahedron {a b c : R3} {C : Set R3} (hi : Independent a b c)
    (arc : PolyArc b a C) (clear : Attached C a b c) :
    ∃ t : Fin 4 → R3, AffineIndependent ℝ t ∧ midpoint ℝ (t 0) (t 1) = c ∧
      t 2 = a ∧ t 3 = b ∧ Disjoint C (interior (solid t)) := by
  classical
  obtain ⟨B,bc,ba,bb⟩ := frame_of_triangle hi
  let Q := solid (tips B 1)
  let S := C ∩ Q
  have fin := finite_range (tips B 1)
  have qc : HasCutPlanes Q := by simpa only [fin.coe_toFinset] using cuts_convexHull fin.toFinset
  have qs : HasCutPlanes S := cuts_intersection (polyArc_cuts arc) qc
  have bounded : Bornology.IsBounded S := (fin.isCompact_convexHull ℝ).isBounded.subset inter_subset_right
  have along : ∀ᶠ r : ℝ in 𝓝 0, ∀ x ∈ S, r * mass B x ≤ |B.coord 0 x| := by
    apply small_abs_ratio bounded qs
    intro x hx zero
    have hd := height_zero_mem B 1 hx.2 zero
    rw [ba,bb,bc] at hd
    rcases clear x hx.1 hd with eq|eq
    · rw [eq,← ba]; simp [mass]
    · rw [eq,← bb]; simp [mass]
  obtain ⟨r,hr,small,ok⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      ∀ x ∈ S, r * mass B x ≤ |B.coord 0 x| := by
    have pos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
    have small : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 := (gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
    exact (pos.and (small.and (along.filter_mono nhdsWithin_le_nhds))).exists
  refine ⟨tips B r,(frame B hr).ind,(tips_midpoint B r).trans bc,ba,bb,disjoint_left.mpr ?_⟩
  intro x hx hin
  have hS : x ∈ S := ⟨hx,solid_mono B hr small.le (interior_subset hin)⟩
  exact (tapered hr hin).not_ge (ok x hS)

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.DiskSweep.ThinTriangle
