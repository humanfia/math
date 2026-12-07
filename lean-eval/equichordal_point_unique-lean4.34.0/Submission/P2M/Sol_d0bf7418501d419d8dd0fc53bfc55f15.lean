import Submission.P2M.Context_c0cb571f844342c28ebae3e79e3cd2df
import Submission.Definitions.Def_Geometry_Equichordal_FiniteBoundaryHistoryModels
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryFanData_open_precompact_history_append
import Mathlib.Topology.LocalAtTarget
                                                                       
                                                                                       
                                     

open Geometry.Equichordal Topology Filter Set Function TopologicalSpace Metric

set_option backward.isDefEq.respectTransparency false in
theorem _root_.P2M_Sol_d0bf7418501d419d8dd0fc53bfc55f15.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) :
    (∀ z : ball (0 : ℂ) D.r,
      ((D.B.Φs ((D.B.μ : ℂ) * z.val)).1 - (cfg.b : ℂ)) ^ 2 +
        (D.B.Φs ((D.B.μ : ℂ) * z.val)).2 ^ 2 ≠ 0 ∧
      ((D.B.Φs ((D.B.μ : ℂ) * z.val)).1 + (cfg.b : ℂ)) ^ 2 +
        (D.B.Φs ((D.B.μ : ℂ) * z.val)).2 ^ 2 ≠ 0) ∧
    ∀ (h : ∀ z, CartesianProjectiveRelation (cfg.b : ℂ)
        (boundaryHistoryAnchor D z) (boundaryHistoryAnchor D (boundaryHistoryScale D z)))
      (n : ℕ),
      let t : BoundaryAnchoredHistory D n → BoundaryAnchoredHistory D (n + 1) :=
        anchoredHistoryAppend (boundaryHistoryScale D) h n
      (∀ H, (t H).IsOrdinary ↔ H.IsOrdinary) ∧
      t ⁻¹' closure {H : BoundaryAnchoredHistory D (n + 1) | H.IsOrdinary} =
        closure {H : BoundaryAnchoredHistory D n | H.IsOrdinary} ∧
      ∃ j : closure {H : BoundaryAnchoredHistory D n | H.IsOrdinary} →
          closure {H : BoundaryAnchoredHistory D (n + 1) | H.IsOrdinary},
        IsOpenEmbedding j ∧ IsCompact (closure (range j)) ∧
        ∀ H, (j H).val = t H.val := by
  have hscale (z : ℂ) (hz : z ∈ ball (0 : ℂ) D.r) :
      (D.B.μ : ℂ) * z ∈ ball (0 : ℂ) D.B.ε := by
    have hz' : ‖z‖ < D.r := by simpa only [mem_ball, dist_zero_right] using hz
    have hn : ‖(D.B.μ : ℂ) * z‖ ≤ ‖z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos D.B.μ_mem.1]
      exact mul_le_of_le_one_left (norm_nonneg z) D.B.μ_mem.2.le
    simpa only [mem_ball, dist_zero_right] using hn.trans_lt (hz'.trans D.r_lt_pair)
  have hanchor (z : ball (0 : ℂ) D.r) :
      ((D.B.Φs ((D.B.μ : ℂ) * z.val)).1 - (cfg.b : ℂ)) ^ 2 +
        (D.B.Φs ((D.B.μ : ℂ) * z.val)).2 ^ 2 ≠ 0 ∧
      ((D.B.Φs ((D.B.μ : ℂ) * z.val)).1 + (cfg.b : ℂ)) ^ 2 +
        (D.B.Φs ((D.B.μ : ℂ) * z.val)).2 ^ 2 ≠ 0 := by
    have hs := Complex.slitPlane_ne_zero (D.B.Φs_maps_source (hscale z.val z.property)).1
    have hzneg : -z.val ∈ ball (0 : ℂ) D.r := by
      simpa only [mem_ball, dist_zero_right, norm_neg] using z.property
    have hze : -z.val ∈ ball (0 : ℂ) D.B.ε := ball_subset_ball D.r_lt_pair.le hzneg
    have hu := Complex.slitPlane_ne_zero (D.B.Φu_scaled_maps_source hze).1
    have he : D.B.Φu ((D.B.μ : ℂ) * -z.val) = -D.B.Φs ((D.B.μ : ℂ) * z.val) := by
      simpa only [mul_neg, neg_neg] using
        D.B.Φu_from_Φs ((D.B.μ : ℂ) * -z.val) (hscale (-z.val) hzneg)
    change complexSquaredRadius (axisPoint cfg.b) (D.B.Φu ((D.B.μ : ℂ) * -z.val)) ≠ 0 at hu
    rw [he] at hu
    have hs' : ((D.B.Φs ((D.B.μ : ℂ) * z.val)).1 - (cfg.b : ℂ)) ^ 2 +
        (D.B.Φs ((D.B.μ : ℂ) * z.val)).2 ^ 2 ≠ 0 := by
      simpa [complexSquaredRadius, axisPoint] using hs
    have hu' : (-(D.B.Φs ((D.B.μ : ℂ) * z.val)).1 - (cfg.b : ℂ)) ^ 2 +
        (D.B.Φs ((D.B.μ : ℂ) * z.val)).2 ^ 2 ≠ 0 := by
      simpa [complexSquaredRadius, axisPoint] using hu
    refine ⟨hs', ?_⟩
    convert hu' using 1 <;> ring
  refine ⟨hanchor, ?_⟩
  intro h n
  let t : BoundaryAnchoredHistory D n → BoundaryAnchoredHistory D (n + 1) :=
    anchoredHistoryAppend (boundaryHistoryScale D) h n
  change (∀ H, (t H).IsOrdinary ↔ H.IsOrdinary) ∧ _
  have hord (H : BoundaryAnchoredHistory D n) : (t H).IsOrdinary ↔ H.IsOrdinary := by
    constructor
    · intro hH j
      simpa only [t, anchoredHistoryPhase, anchoredHistoryAppend, Fin.snoc_castSucc] using
        hH j.castSucc
    · intro hH j
      induction j using Fin.lastCases with
      | last =>
        refine ⟨D.B.Φs ((D.B.μ : ℂ) * (anchoredHistoryParameter H).val), ?_,
          (hanchor (anchoredHistoryParameter H)).1, (hanchor (anchoredHistoryParameter H)).2⟩
        simp only [t, anchoredHistoryPhase, anchoredHistoryAppend, Fin.snoc_last,
          boundaryHistoryAnchor, boundaryHistoryScale, complexDiskScale, anchoredHistoryParameter]
      | cast j =>
        simpa only [t, anchoredHistoryPhase, anchoredHistoryAppend, Fin.snoc_castSucc] using hH j
  obtain ⟨-, h0, hopen, hcompact⟩ := boundaryFanData_open_precompact_history_append cfg D
  have ht : IsOpenEmbedding t := hopen n
  let C : ∀ k, Set (BoundaryAnchoredHistory D k) :=
    fun k => closure {H : BoundaryAnchoredHistory D k | H.IsOrdinary}
  have hc : t ⁻¹' C (n + 1) = C n := by
    dsimp only [C]
    rw [ht.isOpenMap.preimage_closure_eq_closure_preimage ht.continuous]
    exact congrArg closure (Set.ext hord)
  refine ⟨hord, hc, ?_⟩
  let e := Homeomorph.setCongr hc.symm
  let j : C n → C (n + 1) := (C (n + 1)).restrictPreimage t ∘ e
  have hjo : IsOpenEmbedding j := (ht.restrictPreimage (C (n + 1))).comp e.isOpenEmbedding
  have hj (H : C n) : (j H).val = t H.val := rfl
  have hci : IsClosedEmbedding (Subtype.val : C (n + 1) → BoundaryAnchoredHistory D (n + 1)) :=
    isClosed_closure.isClosedEmbedding_subtypeVal
  have hK := hci.isProperMap.isCompact_preimage (hcompact n)
  refine ⟨j, hjo, hK.of_isClosed_subset isClosed_closure ?_, hj⟩
  apply closure_minimal
  · rintro _ ⟨H, rfl⟩
    exact subset_closure ⟨H.val, rfl⟩
  · exact isClosed_closure.preimage continuous_subtype_val

