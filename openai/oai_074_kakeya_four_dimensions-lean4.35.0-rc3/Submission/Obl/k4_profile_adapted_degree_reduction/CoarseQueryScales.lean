import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalPathScale
import Submission.Obl.k4_profile_adapted_degree_reduction.NarrowStateCertificates
import Submission.Obl.k4_finite_affine_parent_sources.SourceWindowGeometry
import Submission.Obl.k4_clean_cover_graph_atlas.CleanCaps

namespace Submission.Obl.k4_profile_adapted_degree_reduction

/-- The fixed support query lies after the true deeper original level,
before the terminal depth, and strictly before the old whole-line fit. -/
theorem coarse_query_depth_budget {κ gain δ₀ e L sOld sFine rOld rFine clock : ℝ}
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hg : 0 < gain) (hgκ : gain ≤ κ/100)
    (hδ : 0 ≤ δ₀) (hδg : δ₀ ≤ gain/100) (he : 0 < e) (he8 : e ≤ 1/8)
    (hge : gain ≤ e*κ^2/64) (hL : 0 ≤ L) (hsOld : sOld ≤ 1/2)
    (hgap : 4*gain/κ ≤ sFine-sOld) (hgap' : sFine-sOld ≤ 5*gain/κ)
    (hrOld : |rOld-sOld*L| ≤ δ₀*L) (hrFine : |rFine-sFine*L| ≤ δ₀*L)
    (hclock : κ*L/5 ≤ clock) :
    let depth := (sFine+gain+δ₀)*L
    rFine ≤ depth ∧ rOld ≤ depth ∧ depth ≤ L ∧
      e*κ*L/10 ≤ rOld+e*clock-depth := by
  have hratio : gain/κ ≤ 1/100 := (div_le_iff₀ hκ).mpr (by linarith)
  have hg1 : gain ≤ 1/100 := by linarith
  have hginv : gain ≤ gain/κ := (le_div_iff₀ hκ).mpr (by nlinarith)
  have hgeRatio : gain/κ ≤ e*κ/64 := (div_le_iff₀ hκ).mpr (by nlinarith)
  have hgePlain : gain ≤ e*κ/64 := by
    have hs : κ^2 ≤ κ := by nlinarith
    nlinarith
  have hsum : 6*(gain/κ)+2*δ₀ ≤ e*κ/10 := by nlinarith
  have hgapBound : sFine-sOld ≤ 5*(gain/κ) := by simpa only [mul_div_assoc] using hgap'
  have hdepthGap : (sFine+gain+δ₀)*L-rOld ≤ e*κ*L/10 := by
    have hd := (abs_le.mp hrOld).1
    have hs : sFine-sOld+gain+2*δ₀ ≤ e*κ/10 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hs hL]
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · nlinarith [(abs_le.mp hrFine).2,mul_nonneg hg.le hL]
  · have hd := (abs_le.mp hrOld).2
    have hs : 0 ≤ sFine-sOld+gain := by
      have hh : 0 < 4*gain/κ := by positivity
      linarith
    nlinarith [mul_nonneg hs hL]
  · have hs : sFine+gain+δ₀ ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hs hL]
  · nlinarith [mul_le_mul_of_nonneg_left hclock he.le]

/-- The actual dyadic whole-line fit is much finer than the fixed support
query. The only rounding price is the accepted factor two. -/
theorem AtlasData.original_fit_le_query {W C : ℕ} (d : AtlasData W C)
    {Nk α e depth t : ℝ} (r : ℕ → ℝ) (T : ℕ → ℕ)
    (hN : 1 ≤ Nk)
    (hgap : t ≤ r d.i+e*(Real.log ((2 : ℝ)^T d.i)/Real.log Nk)-depth)
    (hlarge : 8 ≤ Nk^(t-α)) :
    4*d.originalFitError Nk r T α e ≤ δ Nk depth := by
  have hN0 : 0 < Nk := zero_lt_one.trans_le hN
  have hδ : 0 < δ Nk depth := by dsimp [δ]; positivity
  have hr := Submission.Obl.k4_finite_affine_parent_sources.delta_ratio_le_power
    (a := depth) (b := r d.i+e*(Real.log ((2 : ℝ)^T d.i)/Real.log Nk))
    (unit := 1) (L := 1) (R := t) hN (by simpa using hgap)
  simp only [one_mul,Real.rpow_one] at hr
  have hfit := (div_le_iff₀ hδ).mp hr
  change δ Nk (r d.i+e*(Real.log ((2 : ℝ)^T d.i)/Real.log Nk)) ≤ 2*Nk^(-t)*δ Nk depth at hfit
  have hpow : Nk^(t-α)*Nk^α*Nk^(-t) = 1 := by
    rw [← Real.rpow_add hN0,← Real.rpow_add hN0]
    convert Real.rpow_zero Nk using 1 <;> congr 1 <;> ring
  have hh := mul_le_mul_of_nonneg_right hlarge (by positivity : 0 ≤ Nk^α*Nk^(-t))
  have hbound : 8*Nk^α*Nk^(-t) ≤ 1 := by nlinarith [hpow]
  dsimp only [AtlasData.originalFitError]
  calc
    _ ≤ 4*Nk^α*(2*Nk^(-t)*δ Nk depth) := by
      convert mul_le_mul_of_nonneg_left hfit (by positivity : 0 ≤ 4*Nk^α) using 1 <;> ring
    _ = (8*Nk^α*Nk^(-t))*δ Nk depth := by ring
    _ ≤ 1*δ Nk depth := mul_le_mul_of_nonneg_right hbound hδ.le
    _ = _ := one_mul _

end Submission.Obl.k4_profile_adapted_degree_reduction
