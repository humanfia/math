-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/EnclosingTetrahedron.lean.
import Submission.Lib.PolyhedralPairs

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

open Set Metric LeanEval.KnotTheory Submission.Lib.PolyhedralPairs
open scoped Topology Pointwise

/-- Enclose an arbitrary compact set strictly inside one solid tetrahedron. -/
theorem compact_inside_tetrahedron {K : Set R3} (hK : IsCompact K) :
    ∃ b : AffineBasis (Fin 4) ℝ R3, K ⊆ interior (solid b) := by
  have h₀ : ∃ b : AffineBasis (Fin 4) ℝ R3, (0 : R3) ∈ interior (solid b) := by
    obtain ⟨b,hb,_⟩ := exists_mem_interior_convexHull_affineBasis (x := (0:R3)) (s := univ) Filter.univ_mem
    have e : Fin (Module.finrank ℝ R3 + 1) ≃ Fin 4 := finCongr (by simp [R3])
    exact ⟨b.reindex e,by simpa [solid,AffineBasis.coe_reindex,EquivLike.range_comp] using hb⟩
  obtain ⟨b,hb⟩ := h₀
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hb)
  obtain ⟨R,hR,hbig⟩ := hK.isBounded.subset_closedBall_lt 0 (0:R3)
  let s := (R+1)/r
  have hs : 0 < s := div_pos (by linarith) hr
  let k := Units.mk0 s hs.ne'
  refine ⟨k • b,fun x hx => ?_⟩
  have hnorm : ‖x‖ ≤ R := by simpa only [mem_closedBall,dist_zero_right] using hbig hx
  have hin : s⁻¹ • x ∈ ball (0:R3) r := by
    rw [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs),← div_eq_inv_mul,div_lt_iff₀ hs]
    rw [mul_comm r,show s*r = R+1 from div_mul_cancel₀ _ hr.ne']
    linarith
  change x ∈ interior (convexHull ℝ (range ((k • b) : Fin 4 → R3)))
  have eqr : range ((k • b) : Fin 4 → R3) = s • range b := by
    ext y
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨b i,mem_range_self i,rfl⟩
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact mem_range_self i
  rw [eqr,convexHull_smul,interior_smul₀ hs.ne']
  exact ⟨s⁻¹ • x,hball hin,by change s • (s⁻¹ • x) = x; rw [smul_smul,mul_inv_cancel₀ hs.ne',one_smul]⟩

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
