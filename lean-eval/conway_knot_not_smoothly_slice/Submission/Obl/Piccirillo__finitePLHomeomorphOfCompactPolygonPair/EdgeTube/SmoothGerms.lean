-- Adapted from this LOT tree, o154/x0444 at 7c84fb99dc, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/SmoothGerms.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.Clipping
import Submission.Lib.MarkedSuperlevels.Extension
import Submission.Obl.Piccirillo__piecewiseAffineCoordinatesForSmoothGerm.Displacement

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube

open Set Metric Filter LeanEval.KnotTheory
open scoped Topology NNReal ContDiff
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__piecewiseAffineCoordinatesForSmoothGerm (homeomorph_of_displacement)
open Submission.Lib.AffineApproximation (lipschitzOn_of_eventually_dist_le)

/-- Away from the support the displacement vanishes. On the support it
suffices to bound the inverse coordinate change locally by one Lipschitz map. -/
theorem lipschitz_displacement_in_chart (h : R3 ≃ₜ R3) {E J : R3 → R3} {k l : ℝ≥0}
    {D B : Set R3} (hc : IsCompact D) (hB : D ⊆ interior B)
    (cE : Continuous E) (hout : ∀ x ∉ D, E x = 0) (lip : LipschitzOnWith k E B)
    (lJ : LipschitzWith l J) (he : ∀ y ∈ h '' D, J =ᶠ[𝓝 y] h.symm) :
    LipschitzWith (k*l) (E ∘ h.symm) := by
  apply lipschitzOnWith_univ.mp
  apply lipschitzOn_of_eventually_dist_le convex_univ (cE.comp h.symm.continuous)
  intro y _
  rw [nhdsWithin_univ]
  by_cases hy : y ∈ h '' D
  · have hx : h.symm y ∈ D := by
      rwa [h.image_eq_preimage_symm] at hy
    have hxy := he y hy
    have near := h.symm.continuous.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (hB hx))
    filter_upwards [near, hxy] with z hz hJz
    have hv := lip.dist_le_mul (h.symm z) (interior_subset hz) (h.symm y) (interior_subset (hB hx))
    have hw := lJ.dist_le_mul z y
    rw [hJz, hxy.self_of_nhds] at hw
    exact hv.trans ((mul_le_mul_of_nonneg_left hw k.2).trans_eq (mul_assoc _ _ _).symm)
  · filter_upwards [(hc.image h.continuous).isClosed.isOpen_compl.mem_nhds hy] with z hz
    have hz' : h.symm z ∉ D := fun hh => hz ⟨_, hh, h.apply_symm_apply _⟩
    have hy' : h.symm y ∉ D := fun hh => hy ⟨_, hh, h.apply_symm_apply _⟩
    simp [Function.comp_apply, hout _ hz', hout _ hy', mul_nonneg, dist_nonneg]

theorem small_scale (A B : ℝ≥0) {δ : ℝ} (hd : 0 < δ) :
    ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ)*A < δ ∧ t*B ≤ 1/2 := by
  let x := min (δ / ((A:ℝ)+1)) ((1/2 : ℝ) / ((B:ℝ)+1))
  have hx : 0 < x := lt_min (div_pos hd (by positivity)) (div_pos (by norm_num) (by positivity))
  have h₁ : x*((A:ℝ)+1) ≤ δ := (le_div_iff₀ (by positivity)).mp (min_le_left ..)
  have h₂ : x*((B:ℝ)+1) ≤ 1/2 := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  refine ⟨⟨x,hx.le⟩, hx, ?_, ?_⟩
  · change x*A < δ
    nlinarith
  · change x*B ≤ 1/2
    nlinarith

theorem scale_lipschitz {β : R3 → ℝ} {L : ℝ≥0} (lip : LipschitzWith L β) (t : ℝ≥0) :
    LipschitzWith (t*L) (fun x => (t : ℝ) * β x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (show 0 ≤ (t : ℝ) from t.2), ← Real.dist_eq, NNReal.coe_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (lip.dist_le_mul x y) t.2

/-- On a compact part of its smooth locus, an ambient chart can be made
piecewise affine by an arbitrarily small perturbation. Every preexisting
piecewise-affine germ survives, including germs in the transition region. -/
theorem replace_smooth_germs (h : R3 ≃ₜ R3) {K U : Set R3}
    (hc : IsCompact K) (ho : IsOpen U) (hin : K ⊆ U)
    (hs : ContDiffOn ℝ ∞ h U) (hsi : ContDiffOn ℝ ∞ h.symm (h '' U))
    {δ : ℝ} (hd : 0 < δ) :
    ∃ (p : R3 ≃ₜ R3) (D : Set R3), IsCompact D ∧ D ⊆ U ∧ EqOn p h Dᶜ ∧
      (∀ x, dist (p x) (h x) < δ) ∧ (∀ x ∈ K, PLAt p x) ∧ ∀ x, PLAt h x → PLAt p x := by
  obtain ⟨β,L,fβ,lβ,bβ,hD,sD,hβ⟩ := exists_PL_cutoff hc ho hin
  let D := tsupport β
  obtain ⟨G,sm,-,-,hG⟩ := Submission.Lib.MarkedSuperlevels.compact_germ_extension hD ho sD hs
  obtain ⟨J,sJ,cJ,-,hJ⟩ := Submission.Lib.MarkedSuperlevels.compact_germ_extension
    (hD.image h.continuous) (h.isOpenMap U ho) (image_mono sD) hsi
  obtain ⟨I,lI⟩ := ContDiff.lipschitzWith_of_hasCompactSupport cJ sJ (by simp)
  let m := ‖cubeCoordinates.toContinuousLinearMap‖₊
  let n := ‖cubeCoordinates.symm.toContinuousLinearMap‖₊
  let C := n * max ((m+1)*L) m
  obtain ⟨t, ht, hval, hLip⟩ := small_scale (n*(m+1)) (C*I) hd
  let W := t*(m+1)
  let w (x : R3) := (W:ℝ)*β x
  have fw : Formulas w := fβ.smul W
  have lw : LipschitzWith (W*L) w := scale_lipschitz lβ W
  obtain ⟨R,hR,hball⟩ := hD.isBounded.subset_ball_lt 0 (0 : R3)
  let B := closedBall (0 : R3) R
  have hB : D ⊆ interior B := hball.trans (interior_maximal ball_subset_closedBall isOpen_ball)
  obtain ⟨q,cq,fq,err,lq⟩ := smooth_affine_approximation (isCompact_closedBall _ _)
    (nonempty_closedBall.mpr hR.le) (convex_closedBall (0 : R3) R) sm ht
  let E := clippedError w (fun x => q x - G x)
  have cE : Continuous E := clippedError_continuous lw.continuous (cq.sub sm.continuous)
  have out (x : R3) (hx : x ∉ D) : E x = 0 := by
    apply clippedError_zero
    simp only [w, image_eq_zero_of_notMem_tsupport hx, mul_zero]
  have factor : n * max (W*L) (m*t) = t*C := by
    rw [show W*L = t*((m+1)*L) by dsimp [W]; ring, mul_comm m t, ← mul_max_of_nonneg _ _ ht.le]
    dsimp [C]
    ring
  have lE : LipschitzOnWith (t*C) E B := factor ▸ clippedError_lipschitz lw lq
  have ltarget := lipschitz_displacement_in_chart h hD hB cE out lE lI hJ
  obtain ⟨v,hv⟩ := homeomorph_of_displacement _ (ltarget.weaken (by simpa only [mul_assoc] using hLip))
  let p := h.trans v
  have hp (x : R3) : p x = h x + E x := by simp only [p, Homeomorph.trans_apply, hv, Function.comp_apply, h.symm_apply_apply]
  have bound (x : R3) : ‖E x‖ < δ := by
    have hw : 0 ≤ w x := mul_nonneg W.2 (bβ x).1
    have lew : w x ≤ (W:ℝ) := by simpa only [w, mul_one] using! mul_le_mul_of_nonneg_left (bβ x).2 W.2
    refine (clippedError_bound (fun y => q y - G y) hw).trans_lt ?_
    calc
      _ ≤ (n:ℝ) * W := mul_le_mul_of_nonneg_left lew n.2
      _ = (t:ℝ) * (n*(m+1) : ℝ≥0) := by simp only [W,NNReal.coe_mul]; ring
      _ < δ := hval
  refine ⟨p, D, hD, sD, fun x hx => by simp [hp, out x hx],
    fun x => by simpa only [hp, dist_eq_norm, add_sub_cancel_left] using bound x, ?_, ?_⟩
  · intro x hx
    have hβx := hβ x hx
    have hxD : x ∈ D := subset_tsupport _ (by simp [hβx.self_of_nhds])
    refine PLAt.iff_eventually_formulas.mpr ⟨q, fq, ?_⟩
    filter_upwards [hβx, hG x hxD, isOpen_interior.mem_nhds (hB hxD)] with y hβy hGy hy
    have he := err y (interior_subset hy)
    have hn := cubeCoordinates.toContinuousLinearMap.le_opNorm (q y-G y)
    have hw : ‖cubeCoordinates (q y-G y)‖ ≤ w y := by
      rw [show w y = (W:ℝ) by simp [w,hβy]]
      rw [dist_eq_norm] at he
      calc
        _ ≤ (m:ℝ)*‖q y-G y‖ := hn
        _ ≤ (m:ℝ)*t := mul_le_mul_of_nonneg_left he.le m.2
        _ ≤ W := by simp only [W, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one]; nlinarith [t.2]
    rw [hp, show E y = q y - G y from clippedError_eq hw, hGy]
    abel
  · intro x hx
    obtain ⟨f,hf,hef⟩ := PLAt.iff_eventually_formulas.mp hx
    by_cases hxD : x ∈ D
    · refine PLAt.iff_eventually_formulas.mpr ⟨fun y => f y + clippedError w (fun z => q z-f z) y,
        hf.add (clippedError_formulas fw (fq.sub hf)), ?_⟩
      filter_upwards [hef, hG x hxD] with y hy hGy
      simp only [hp, E, clippedError, hGy, hy]
    · refine PLAt.iff_eventually_formulas.mpr ⟨f, hf, ?_⟩
      filter_upwards [hef, hD.isClosed.isOpen_compl.mem_nhds hxD] with y hy hyD
      simp only [hp, out y hyD, add_zero, hy]

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube
