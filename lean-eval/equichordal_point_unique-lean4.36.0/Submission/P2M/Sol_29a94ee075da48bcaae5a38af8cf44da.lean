import Submission.P2M.Context_3285e6d85b4f453c9f1a311298e94314
import Submission.Definitions.Def_Geometry_Equichordal_Radial
import Submission.Theorems.Thm_Geometry_Equichordal_lineSection_data
import Submission.Theorems.Thm_Geometry_Equichordal_witness_eq_radial_exit
import Submission.Theorems.Thm_Geometry_Equichordal_chord_distance_eq_add
                                                  
                                                         
                                                               
                                                              

open LeanEval.Geometry.Equichordal Metric Set Topology Filter Bornology
open scoped Pointwise
open Geometry.Equichordal

theorem _root_.P2M_Sol_29a94ee075da48bcaae5a38af8cf44da.solution {K : Set Plane} {P : Plane}
    
    (hK : IsCompact K) (hconv : Convex ℝ K)
    (hP : P ∈ interior K) (L : ℝ) :
    HasChordLength K P L ↔
      0 < L ∧ ∀ u, u ∈ sphere (0 : Plane) 1 →
        radialExit K P u + radialExit K P (-u) = L := by
  constructor
  · rintro ⟨_hP, hL, hchord⟩
    refine ⟨hL, ?_⟩
    intro u hu
    obtain ⟨a, b, ha, hb, hfrontA, hfrontB, _hsegment, hdist⟩ :=
      hchord u hu
    have hnegu : -u ∈ sphere (0 : Plane) 1 := by
      simpa [mem_sphere] using hu
    have haExit := witness_eq_radial_exit hK hconv hP hu ha hfrontA
    have hbFront : P + b • (-u) ∈ frontier K := by
      convert hfrontB using 1
      exact (by module)
    have hbExit := witness_eq_radial_exit hK hconv hP hnegu hb hbFront
    have hadd := chord_distance_eq_add (P := P) hu ha.le hb.le
    rw [← haExit, ← hbExit]
    exact hadd.symm.trans hdist
  · rintro ⟨hL, hsum⟩
    refine ⟨hP, hL, ?_⟩
    intro u hu
    have hu0 : u ≠ 0 := by
      intro hzero
      subst u
      simp at hu
    obtain ⟨α, β, hα, hβ, _hsection, hinterior, hfrontier⟩ :=
      lineSection_data hK hconv hP hu0
    have hnegu : -u ∈ sphere (0 : Plane) 1 := by
      simpa [mem_sphere] using hu
    have hfrontA : P + β • u ∈ frontier K :=
      (hfrontier β).mpr (Or.inr rfl)
    have hfrontB : P - (-α) • u ∈ frontier K := by
      convert (hfrontier α).mpr (Or.inl rfl) using 1
      exact (by module)
    have hβExit := witness_eq_radial_exit hK hconv hP hu hβ hfrontA
    have hnegα : 0 < -α := neg_pos.mpr hα
    have hnegFront : P + (-α) • (-u) ∈ frontier K := by
      convert hfrontB using 1
      exact (by module)
    have hαExit := witness_eq_radial_exit hK hconv hP hnegu
      hnegα hnegFront
    refine ⟨β, -α, hβ, hnegα, hfrontA, hfrontB, ?_, ?_⟩
    · rintro z ⟨c, d, hc, hd, hcd, rfl⟩
      let t : ℝ := c * α + d * β
      have hαβ : α < β := hα.trans hβ
      have hct : c < 1 := by linarith
      have hdt : d < 1 := by linarith
      have hαt : α < t := by
        dsimp [t]
        nlinarith
      have htβ : t < β := by
        dsimp [t]
        nlinarith
      have htInterior := (hinterior t).mpr ⟨hαt, htβ⟩
      convert htInterior using 1
      · dsimp [t]
        rw [show d = 1 - c by linarith]
        exact (by module)
    · rw [chord_distance_eq_add hu hβ.le hnegα.le]
      rw [hβExit, hαExit]
      exact hsum u hu

