import Submission.Obl.k4_profile_adapted_degree_reduction.ReturnNumerics
import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalAmplitudeCell
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.CellCoefficientBounds

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
open OriginalAmplitude PolynomialCoreBand

noncomputable section

set_option maxHeartbeats 1800000 in
/-- The actual geometry's three budgets imply the literal original
return comparison, using the imported cell coefficient bound. -/
theorem actual_hkey_from_geometry_budgets {W : ℕ} (p : OriginalPath W)
    {N b α τp loss δ₀ L g Hq CB nwi fQ ζ d₁ Kworld K θ Cr thr dens nI : ℝ}
    {Dsignal : ℕ} {Uhidden E₀ A mhidden : ℝ}
    (hN : 1 ≤ N) (hb : 0 < b) (hα0 : 0 ≤ α) (hd₁ : d₁ ≤ 1)
    (hnI : nI ≤ N^b)
    (hκ1 : 1 ≤ p.κ) (hκ : p.κ ≤ N^b)
    (hKw0 : 0 ≤ Kworld) (hKw : Kworld ≤ N^b)
    (hK0 : 0 ≤ K) (hK : K ≤ N^b)
    (hθ : 0 < θ) (hθinv : θ⁻¹ ≤ N^b) (hδ0 : 0 ≤ δ₀*L)
    (hSlab : polynomialSlabConstant Dsignal p.κ Uhidden E₀ A mhidden ≤ N^b)
    (hCr0 : 0 < Cr) (hCr : Cr ≤ N^(CB*g))
    (hthr : thr = N^(-Hq*g)) (hdens : dens = N^(-fQ-ζ)) (hζ : ζ ≤ g)
    (hnw : nwi ≤ δ₀*L) (hτp : τp ≤ b) (hloss0 : 0 ≤ loss) (hloss : loss ≤ b)
    (hα : 4*α ≤ b/100) (hδ : 18*(δ₀*L) ≤ b/8)
    (hg0 : 0 ≤ g) (hCB : 0 ≤ CB) (hg : (Hq+3*CB+1)*g ≤ 3*b/2)
    (hDen : 0 < 1-(2 : ℝ)^(-((1-d₁)/2)))
    (hBig : 122500*65536000*16*5/(1-(2 : ℝ)^(-((1-d₁)/2))) < N^(4*b)) :
    nI*((1+2*24)*(2*N^α+2*24)^2)*
      (N^(-fQ+(τp+d₁*loss+4*(δ₀*L)))*
        ((sameAmplitudeCellCountConstant p N δ₀ L Kworld K θ*
          amplitudeBandConstant Dsignal p.κ (2*Cr) Uhidden E₀ A mhidden*
          N^(τp+4*(δ₀*L)+d₁*(b+loss)-32*b))/(1-(2 : ℝ)^(-((1-d₁)/2))))) <
      thr*dens*(16*p.κ^2*N^(-(nwi+δ₀*L)))/Cr := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hκ0 : 0 ≤ p.κ := zero_le_one.trans hκ1
  have hNb : 1 ≤ N^b := Real.one_le_rpow hN hb.le
  have hNa : 1 ≤ N^α := Real.one_le_rpow hN hα0
  have hZ : (1+2*24)*(2*N^α+2*24)^2 ≤ 122500*N^(4*α) := by
    calc
      _ ≤ 49*(50*N^α)^2 := by
        norm_num only
        gcongr
        linarith only [hNa]
      _ = 122500*(N^α)^2 := by ring
      _ = 122500*N^(α*2) := by
        rw [← Real.rpow_mul_natCast hN0.le]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hN (by linarith only [hα0])) (by norm_num)
  have hCc0 : 0 ≤ sameAmplitudeCellCountConstant p N δ₀ L Kworld K θ := by
    unfold sameAmplitudeCellCountConstant originalCoarseCellVolumeFactor originalCoarseCellRadius
    positivity
  have hCount := sameAmplitudeCellCountConstant_bound p hNb hκ0 hκ hKw0 hKw hK0 hK hθ hθinv
    (show 1 ≤ N^(2*δ₀*L) by
      apply Real.one_le_rpow hN
      nlinarith only [hδ0])
  have hCb0 : 0 ≤ amplitudeBandConstant Dsignal p.κ (2*Cr) Uhidden E₀ A mhidden :=
    hκ0.trans (le_max_left _ _)
  have hBand : amplitudeBandConstant Dsignal p.κ (2*Cr) Uhidden E₀ A mhidden ≤
      16*(1+(2*Cr)^2)*N^b := by
    unfold amplitudeBandConstant
    apply max_le
    · exact hκ.trans (by
        have hc : 1 ≤ 16*(1+(2*Cr)^2) := by nlinarith only [sq_nonneg (2*Cr)]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hN0.le b))
    · exact mul_le_mul_of_nonneg_left hSlab (by positivity)
  have hCount' : sameAmplitudeCellCountConstant p N δ₀ L Kworld K θ ≤
      65536000*(N^b)^19*(N^(2*(δ₀*L)))^4 := by
    simpa only [mul_assoc] using hCount
  exact hkey_from_bounds hN hb hd₁ hnI (by positivity) hZ hCc0 hCount' hCb0 hBand
    hCr0 hCr hthr hdens hζ hκ1 hnw hτp hloss0 hloss hα hδ hg0 hCB hg hDen hBig

end
end Submission.Obl.k4_profile_adapted_degree_reduction
