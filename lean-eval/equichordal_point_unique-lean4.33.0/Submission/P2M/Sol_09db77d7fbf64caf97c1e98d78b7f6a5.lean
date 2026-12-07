import Submission.P2M.Context_d105ccda84404364bfb5e82e5ed9cc72
import Submission.Definitions.Def_Geometry_Equichordal_Radial
import Submission.Theorems.Thm_Geometry_Equichordal_lineSection_data
import Submission.Theorems.Thm_Geometry_Equichordal_witness_eq_radial_exit
import Submission.Theorems.Thm_Geometry_Equichordal_hasChordLength_iff_radialExit_sum
                                                  
                                                         
                                                               
                                                                          

open LeanEval.Geometry.Equichordal Metric Set Topology Filter Bornology
open scoped Pointwise
open Geometry.Equichordal

theorem _root_.P2M_Sol_09db77d7fbf64caf97c1e98d78b7f6a5.solution {K : Set Plane} {P Q : Plane} {LP LQ : ℝ}
    
    (hK : IsCompact K) (hconv : Convex ℝ K)
    (hP : HasChordLength K P LP) (hQ : HasChordLength K Q LQ)
    (hPQ : P ≠ Q) :
    LP = LQ ∧ dist P Q < LP ∧
      dist P Q / LP ∈ Set.Ioo (0 : ℝ) 1 := by
  let d : ℝ := dist P Q
  have hd : 0 < d := by
    dsimp [d]
    exact dist_pos.mpr hPQ
  let u : Plane := d⁻¹ • (Q - P)
  have hu : u ∈ sphere (0 : Plane) 1 := by
    rw [mem_sphere_zero_iff_norm]
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hd]
    have hnorm : ‖Q - P‖ = d := by
      dsimp [d]
      rw [dist_eq_norm]
      exact norm_sub_rev Q P
    rw [hnorm, inv_mul_cancel₀ hd.ne']
  have hnegu : -u ∈ sphere (0 : Plane) 1 := by
    simpa only [mem_sphere_zero_iff_norm, norm_neg] using hu
  have hQrepr : Q = P + d • u := by
    dsimp [u]
    rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
    exact (by module)
  have hu0 : u ≠ 0 := by
    have hunorm : ‖u‖ = 1 := by
      simpa only [mem_sphere_zero_iff_norm] using hu
    intro hzero
    rw [hzero, norm_zero] at hunorm
    norm_num at hunorm
  obtain ⟨α, β, hα, hβ, _hsection, hinterior, hfrontier⟩ :=
    lineSection_data hK hconv hP.1 hu0
  have hdIoo : d ∈ Set.Ioo α β := by
    apply (hinterior d).mp
    rw [← hQrepr]
    exact hQ.1
  have hfrontβ : P + β • u ∈ frontier K :=
    (hfrontier β).mpr (Or.inr rfl)
  have hfrontα : P + α • u ∈ frontier K :=
    (hfrontier α).mpr (Or.inl rfl)
  have hβExitP := witness_eq_radial_exit hK hconv hP.1 hu hβ hfrontβ
  have hnegα : 0 < -α := neg_pos.mpr hα
  have hnegαFront : P + (-α) • (-u) ∈ frontier K := by
    convert hfrontα using 1
    exact (by module)
  have hαExitP := witness_eq_radial_exit hK hconv hP.1 hnegu
    hnegα hnegαFront
  have hβd : 0 < β - d := sub_pos.mpr hdIoo.2
  have hQplus : Q + (β - d) • u = P + β • u := by
    rw [hQrepr]
    exact (by module)
  have hQplusFront : Q + (β - d) • u ∈ frontier K := by
    rw [hQplus]
    exact hfrontβ
  have hβExitQ := witness_eq_radial_exit hK hconv hQ.1 hu
    hβd hQplusFront
  have hdα : 0 < d - α := sub_pos.mpr hdIoo.1
  have hQminus : Q + (d - α) • (-u) = P + α • u := by
    rw [hQrepr]
    exact (by module)
  have hQminusFront : Q + (d - α) • (-u) ∈ frontier K := by
    rw [hQminus]
    exact hfrontα
  have hαExitQ := witness_eq_radial_exit hK hconv hQ.1 hnegu
    hdα hQminusFront
  have hsumP :=
    ((hasChordLength_iff_radialExit_sum hK hconv hP.1 LP).mp hP).2 u hu
  have hsumQ :=
    ((hasChordLength_iff_radialExit_sum hK hconv hQ.1 LQ).mp hQ).2 u hu
  rw [← hβExitP, ← hαExitP] at hsumP
  rw [← hβExitQ, ← hαExitQ] at hsumQ
  have hL : LP = LQ := by linarith
  have hdLP : d < LP := by linarith
  have hLPpos : 0 < LP := hP.2.1
  refine ⟨hL, ?_, ?_⟩
  · simpa only [d] using hdLP
  · change 0 < dist P Q / LP ∧ dist P Q / LP < 1
    constructor
    · exact div_pos (by simpa only [d] using hd) hLPpos
    · exact (div_lt_one hLPpos).mpr (by simpa only [d] using hdLP)

