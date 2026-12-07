import Submission.P2M.Context_8c71c3ed02d843a4adf9c472c2704d04
import Submission.Definitions.Def_Geometry_Equichordal_EndpointFlip
import Submission.Definitions.Def_Geometry_Equichordal_Radial
import Submission.Theorems.Thm_Geometry_Equichordal_lineSection_data
                                                        
                                                  
                                                         

open LeanEval.Geometry.Equichordal
open Geometry.Equichordal
open Metric Set

theorem _root_.P2M_Sol_526a6ea20b1c4a078b7734b930a8e879.solution {K : Set Plane} {P X : Plane}
    (hK : IsCompact K) (hconv : Convex ℝ K)
    (hP : HasChordLength K P 1) (hX : X ∈ frontier K) :
    X ∈ flipDomain P ∧ endpointFlip P X ∈ frontier K := by
  have hXP : X ≠ P := by
    rintro rfl
    exact ((mem_frontier_iff_notMem_interior (interior_subset hP.1)).mp hX) hP.1
  let r : ℝ := ‖X - P‖
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hXP)
  let u : Plane := r⁻¹ • (X - P)
  have hu : u ∈ sphere (0 : Plane) 1 := by
    rw [mem_sphere_zero_iff_norm]
    exact norm_smul_inv_norm (sub_ne_zero.mpr hXP)
  have hun : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  have hu0 : u ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hun
    norm_num at hun
  have hrepr : P + r • u = X := by
    dsimp only [u]
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    exact by module
  obtain ⟨α, β, hα, _, _, _, hfront⟩ := lineSection_data hK hconv hP.1 hu0
  obtain ⟨a, b, ha, hb, hA, hB, _, hlen⟩ := hP.2.2 u hu
  have haβ : a = β := ((hfront a).mp hA).resolve_left (by linarith)
  have hrβ : r = β := ((hfront r).mp (hrepr.symm ▸ hX)).resolve_left
    (by linarith)
  have har : a = r := haβ.trans hrβ.symm
  have hab : a + b = 1 := by
    have hsub : P + a • u - (P - b • u) = (a + b) • u := by module
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (add_pos ha hb), hun, mul_one] at hlen
    exact hlen
  have hrb : r + b = 1 := by simpa only [har] using hab
  refine ⟨⟨hr, by linarith⟩, ?_⟩
  have hflip : endpointFlip P X = P - b • u := by
    change X - r⁻¹ • (X - P) = P - b • u
    change X - u = P - b • u
    rw [← hrepr]
    have hbr : b = 1 - r := by linarith
    rw [hbr]
    exact by module
  rw [hflip]
  exact hB

