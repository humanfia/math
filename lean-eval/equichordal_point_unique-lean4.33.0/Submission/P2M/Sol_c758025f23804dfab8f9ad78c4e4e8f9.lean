import Submission.P2M.Context_fef027d19f1a4adf989d5950084f3f72
import Submission.Definitions.Def_Geometry_Equichordal_Radial
import Submission.Theorems.Thm_Geometry_Equichordal_ray_inter_frontier_unique
import Submission.Theorems.Thm_Geometry_Equichordal_witness_eq_radial_exit
import Submission.Theorems.Thm_Geometry_Equichordal_radialExit_continuous
                                                  
                                                                  
                                                               
                                                              

open LeanEval.Geometry.Equichordal Metric Set Topology Filter Bornology
open scoped Pointwise
open Geometry.Equichordal

theorem _root_.P2M_Sol_c758025f23804dfab8f9ad78c4e4e8f9.solution {K : Set Plane} {P : Plane}
    
    (hK : IsCompact K) (hconv : Convex ℝ K)
    (hP : P ∈ interior K) :
    ∃ e : sphere (0 : Plane) 1 ≃ₜ frontier K,
      ∀ u, (e u).1 = P + radialExit K P u.1 • u.1 := by
  have hexit : ∀ u : sphere (0 : Plane) 1,
      0 < radialExit K P u.1 ∧
        P + radialExit K P u.1 • u.1 ∈ frontier K := by
    intro u
    obtain ⟨r, hr, _hrunique⟩ :=
      ray_inter_frontier_unique hK hconv hP u.2
    have hre := witness_eq_radial_exit hK hconv hP u.2 hr.1 hr.2
    simpa only [← hre] using hr
  let f : sphere (0 : Plane) 1 → frontier K := fun u =>
    ⟨P + radialExit K P u.1 • u.1, (hexit u).2⟩
  have hfinjective : Function.Injective f := by
    intro u v huv
    have hcoords :
        radialExit K P u.1 • u.1 = radialExit K P v.1 • v.1 := by
      have := congrArg Subtype.val huv
      dsimp [f] at this
      exact add_left_cancel this
    have hnormu : ‖u.1‖ = 1 := by
      simpa only [mem_sphere_zero_iff_norm] using u.2
    have hnormv : ‖v.1‖ = 1 := by
      simpa only [mem_sphere_zero_iff_norm] using v.2
    have hru : 0 < radialExit K P u.1 := (hexit u).1
    have hrv : 0 < radialExit K P v.1 := (hexit v).1
    have hradius : radialExit K P u.1 = radialExit K P v.1 := by
      have hnorm := congrArg norm hcoords
      simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hru, abs_of_pos hrv,
        hnormu, hnormv, mul_one] using hnorm
    apply Subtype.ext
    rw [hradius] at hcoords
    have hinv := congrArg
      (fun x : Plane => (radialExit K P v.1)⁻¹ • x) hcoords
    simpa only [smul_smul, inv_mul_cancel₀ hrv.ne', one_smul] using hinv
  have hfsurjective : Function.Surjective f := by
    intro x
    let y : Plane := x.1 - P
    have hy0 : y ≠ 0 := by
      intro hy
      have hxP : x.1 = P := by
        dsimp [y] at hy
        exact sub_eq_zero.mp hy
      have hPfront : P ∈ frontier K := hxP ▸ x.2
      have hPmem : P ∈ K := interior_subset hP
      exact ((mem_frontier_iff_notMem_interior hPmem).mp hPfront) hP
    let uval : Plane := ‖y‖⁻¹ • y
    have huval : uval ∈ sphere (0 : Plane) 1 := by
      rw [mem_sphere_zero_iff_norm]
      exact norm_smul_inv_norm hy0
    let u : sphere (0 : Plane) 1 := ⟨uval, huval⟩
    have hyr : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hrepr : P + ‖y‖ • uval = x.1 := by
      dsimp [uval, y]
      rw [smul_smul, mul_inv_cancel₀ hyr.ne', one_smul]
      exact (by module)
    have hfront : P + ‖y‖ • uval ∈ frontier K := hrepr ▸ x.2
    have hre := witness_eq_radial_exit hK hconv hP huval hyr hfront
    refine ⟨u, Subtype.ext ?_⟩
    change P + radialExit K P uval • uval = x.1
    rw [← hre]
    exact hrepr
  have hradial : Continuous
      (fun u : sphere (0 : Plane) 1 => radialExit K P u.1) :=
    continuousOn_iff_continuous_domRestrict.mp
      (radialExit_continuous hK hconv hP)
  have hfcontinuous : Continuous f := by
    exact Continuous.subtype_mk
      (continuous_const.add (hradial.smul continuous_subtype_val)) _
  let e₀ : sphere (0 : Plane) 1 ≃ frontier K :=
    Equiv.ofBijective f ⟨hfinjective, hfsurjective⟩
  let e : sphere (0 : Plane) 1 ≃ₜ frontier K :=
    Continuous.homeoOfEquivCompactToT2 (f := e₀) (by
      change Continuous f
      exact hfcontinuous)
  refine ⟨e, ?_⟩
  intro u
  rfl

