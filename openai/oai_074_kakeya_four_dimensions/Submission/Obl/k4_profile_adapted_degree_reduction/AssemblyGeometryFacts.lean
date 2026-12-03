import Submission.Obl.k4_profile_adapted_degree_reduction.CoarseQueryScales

/-! The actual coarse support query is an admissible fine class query. -/

namespace Submission.Obl.k4_profile_adapted_degree_reduction.AssemblyGeometryFacts

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- All query-depth and class-room facts, with the rounding error retained. -/
theorem query_bounds {κ gain δ₀ e L sOld sFine rOld rFine clock : ℝ}
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hg : 0 < gain)
    (hδ : 0 ≤ δ₀) (hδg : δ₀ ≤ gain/100) (he : 0 < e) (he8 : e ≤ 1/8)
    (hge : gain ≤ e*κ^2/64) (hL : 0 < L)
    (hsOld0 : 1/4 ≤ sOld) (hsOld : sOld ≤ 1/2)
    (hgap : 4*gain/κ ≤ sFine-sOld) (hgap' : sFine-sOld ≤ 5*gain/κ)
    (hrOld : |rOld-sOld*L| ≤ δ₀*L) (hrFine : |rFine-sFine*L| ≤ δ₀*L)
    (hclock : (κ*sOld-δ₀)*L ≤ clock) :
    let depth := min L ((sFine+gain+δ₀)*L)
    let ag := (depth-rFine)/L
    depth = (sFine+gain+δ₀)*L ∧
    κ*L/5 ≤ clock ∧
    gain*L ≤ depth-rOld ∧ depth-rOld ≤ 100*gain*L/κ^2 ∧
    gain ≤ ag ∧ ag ≤ 1/8 ∧ rFine+2*ag*L ≤ L ∧
    rFine+ag*L = depth ∧ 0 ≤ depth ∧ depth ≤ L ∧ rFine ≤ L ∧
    depth ≤ rOld+e*clock := by
  have hκ2 : κ^2 ≤ κ := by nlinarith
  have heκ := mul_le_mul_of_nonneg_right he8 (sq_nonneg κ)
  have hgκ : gain ≤ κ/100 := by nlinarith only [hge,heκ,hκ2]
  have hg1 : gain ≤ 1/100 := by linarith only [hgκ,hκ1]
  have hδκ : δ₀ ≤ κ/10000 := by linarith only [hδg,hgκ]
  have hsκ := mul_le_mul_of_nonneg_left hsOld0 hκ.le
  have hclock5 : κ*L/5 ≤ clock := by
    have hh : κ/5 ≤ κ*sOld-δ₀ := by linarith only [hsκ,hδκ,hκ]
    have hhL := mul_le_mul_of_nonneg_right hh hL.le
    linarith only [hhL,hclock]
  have hbudget := coarse_query_depth_budget hκ hκ1 hg hgκ hδ hδg he he8 hge hL.le
    hsOld hgap hgap' hrOld hrFine hclock5
  let depth := (sFine+gain+δ₀)*L
  have hde : min L ((sFine+gain+δ₀)*L) = depth := min_eq_right hbudget.2.2.1
  change min L ((sFine+gain+δ₀)*L) = _ ∧ _
  rw [hde]
  have hratio : gain/κ ≤ 1/100 := (div_le_iff₀ hκ).mpr (by linarith only [hgκ])
  have hginv : gain ≤ gain/κ := (le_div_iff₀ hκ).mpr (by nlinarith only [hg,hκ1])
  have hsgap0 : 0 ≤ sFine-sOld := (by positivity : 0 ≤ 4*gain/κ).trans hgap
  have hsgap4 : 4*gain ≤ sFine-sOld := by
    have h1 := (div_le_iff₀ hκ).mp hgap
    have h2 := mul_le_mul_of_nonneg_left hκ1 hsgap0
    nlinarith only [h1,h2]
  have hFineBound : sFine ≤ 1/2+5/100 := by
    have hh : sFine-sOld ≤ 5*(gain/κ) := by simpa only [mul_div_assoc] using hgap'
    linarith only [hh,hratio,hsOld]
  have hrO := abs_le.mp hrOld
  have hrF := abs_le.mp hrFine
  have hdepthOld : gain*L ≤ depth-rOld := by
    dsimp only [depth]
    have hh := mul_le_mul_of_nonneg_right hsgap4 hL.le
    nlinarith only [hh,hrO.2,mul_nonneg hg.le hL.le]
  have hdepthUpper : depth-rOld ≤ 7*(gain/κ)*L := by
    have hh : sFine-sOld+gain+2*δ₀ ≤ 7*(gain/κ) := by
      have hhg : sFine-sOld ≤ 5*(gain/κ) := by simpa only [mul_div_assoc] using hgap'
      linarith only [hhg,hginv,hδg,hg]
    have hhL := mul_le_mul_of_nonneg_right hh hL.le
    dsimp only [depth]
    nlinarith only [hhL,hrO.1]
  have hupper : depth-rOld ≤ 100*gain*L/κ^2 := by
    apply hdepthUpper.trans
    apply (le_div_iff₀ (sq_pos_of_pos hκ)).mpr
    have heq : (7*(gain/κ)*L)*κ^2 = 7*gain*L*κ := by field_simp
    rw [heq]
    have hh := mul_le_mul_of_nonneg_left hκ1 (by positivity : 0 ≤ 7*gain*L)
    nlinarith only [hh,mul_nonneg hg.le hL.le]
  have hagL : ((depth-rFine)/L)*L = depth-rFine := div_mul_cancel₀ _ hL.ne'
  have hag : gain ≤ (depth-rFine)/L := by
    apply (le_div_iff₀ hL).mpr
    dsimp only [depth]
    nlinarith only [hrF.2]
  have hagUpper : (depth-rFine)/L ≤ gain+2*δ₀ := by
    apply (div_le_iff₀ hL).mpr
    dsimp only [depth]
    nlinarith only [hrF.1]
  have hag8 : (depth-rFine)/L ≤ 1/8 := by linarith only [hagUpper,hg1,hδg]
  have hroom : rFine+2*((depth-rFine)/L)*L ≤ L := by
    rw [show 2*((depth-rFine)/L)*L = 2*(depth-rFine) by rw [mul_assoc,hagL]]
    have hh : sFine+2*gain+3*δ₀ ≤ 1 := by linarith only [hFineBound,hg1,hδg]
    have hhL := mul_le_mul_of_nonneg_right hh hL.le
    dsimp only [depth]
    nlinarith only [hhL,hrF.1]
  have hd0 : 0 ≤ depth := by
    dsimp only [depth]
    have hsF : 0 ≤ sFine := by linarith only [hsgap0,hsOld0]
    positivity
  refine ⟨rfl,hclock5,hdepthOld,hupper,hag,hag8,hroom,?_,hd0,hbudget.2.2.1,
    hbudget.1.trans hbudget.2.2.1,?_⟩
  · linarith only [hagL]
  · have hh := hbudget.2.2.2
    have heκL : 0 ≤ e*κ*L/10 := by positivity
    dsimp only [depth]
    linarith only [hh,heκL]

/-- Monotonicity of the dyadic fit scale supplies the class tolerance
without an eventual rounding estimate. -/
theorem class_precision {N α precision query width : ℝ}
    (hN : 1 ≤ N) (hprecision : query ≤ precision)
    (hwidth : width ≤ 2*δ N query) :
    N^α*δ N precision+width ≤ (2+N^α)*δ N query := by
  have hδ := Submission.Obl.k4_clean_cover_graph_atlas.delta_antitone hN hprecision
  change δ N precision ≤ δ N query at hδ
  have hh := mul_le_mul_of_nonneg_left hδ (Real.rpow_nonneg (zero_le_one.trans hN) α)
  nlinarith only [hh,hwidth]

end
end Submission.Obl.k4_profile_adapted_degree_reduction.AssemblyGeometryFacts
