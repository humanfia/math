import Mathlib

/-!
# The scalar comparison of the original return (x1100)

`hkey_from_bounds`: with the budget `b = (1-d₁)ρ gain L/64`, every loss of the no-candidate cell
cap (marks, localization, cell count, band constant, profile errors, restoration and threshold
powers) costs at most `27.6 b`, against the decay `32 b`. So for `N ≥ N₀` the restored source
beats the cap. Pure real arithmetic.
-/

namespace Submission.Obl.k4_profile_adapted_degree_reduction

noncomputable section

set_option maxHeartbeats 2000000 in
/-- **The real comparison of the original return.** -/
theorem hkey_from_bounds {x b α' τp loss δL g Hq CB nwi fQ ζ d₁ : ℝ}
    {nI Z Cc Cb Cr κ thr dens r1 : ℝ}
    (hx : 1 ≤ x) (hb : 0 < b) (hd₁1 : d₁ ≤ 1)
    (hnI : nI ≤ x^b)
    (hZ0 : 0 ≤ Z) (hZ : Z ≤ 122500 * x^(4*α'))
    (hCc0 : 0 ≤ Cc) (hCc : Cc ≤ 65536000 * (x^b)^19 * (x^(2*δL))^4)
    (hCb0 : 0 ≤ Cb) (hCb : Cb ≤ 16*(1+(2*Cr)^2)*x^b)
    (hCr0 : 0 < Cr) (hCr : Cr ≤ x^(CB*g))
    (hthr : thr = x^(-Hq*g)) (hdens : dens = x^(-fQ-ζ)) (hζ : ζ ≤ g)
    (hκ : 1 ≤ κ) (hnw : nwi ≤ δL)
    (hτp : τp ≤ b) (hloss0 : 0 ≤ loss) (hloss : loss ≤ b)
    (hα' : 4*α' ≤ b/100) (hδL : 18*δL ≤ b/8)
    (hg0 : 0 ≤ g) (hCB : 0 ≤ CB) (hg : (Hq+3*CB+1)*g ≤ 3*b/2)
    (hr1 : 0 < r1)
    (hbig : 122500*65536000*16*5/r1 < x^(4*b)) :
    nI*Z*(x^(-fQ+(τp+d₁*loss+4*δL))*((Cc*Cb*x^(τp+4*δL+d₁*(b+loss)-32*b))/r1)) <
      thr*dens*(16*κ^2*x^(-(nwi+δL)))/Cr := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hpow : ∀ a c : ℝ, x^a*x^c = x^(a+c) := fun a c => (Real.rpow_add hx0 a c).symm
  have hmono : ∀ a c : ℝ, a ≤ c → x^a ≤ x^c := fun a c h => Real.rpow_le_rpow_of_exponent_le hx h
  have hpos : ∀ a : ℝ, 0 < x^a := fun a => Real.rpow_pos_of_pos hx0 a
  -- collect the powers
  have hb19 : (x^b)^19 = x^(19*b) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num; ring_nf
  have hδ4 : (x^(2*δL))^4 = x^(8*δL) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num; ring_nf
  have hCr2 : (2*Cr)^2 ≤ 4*x^(2*(CB*g)) := by
    have h := pow_le_pow_left₀ hCr0.le hCr 2
    have : (x^(CB*g))^2 = x^(2*(CB*g)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num; ring_nf
    nlinarith
  have hone : (1 : ℝ) ≤ x^(2*(CB*g)) := Real.one_le_rpow hx (by positivity)
  have hCb' : Cb ≤ 80*x^(2*(CB*g)+b) := by
    rw [← hpow]
    calc Cb ≤ 16*(1+(2*Cr)^2)*x^b := hCb
      _ ≤ 16*(5*x^(2*(CB*g)))*x^b := by gcongr; linarith
      _ = 80*(x^(2*(CB*g))*x^b) := by ring
  -- the left side
  set EL : ℝ := b+4*α'+(-fQ+(τp+d₁*loss+4*δL))+19*b+8*δL+(2*(CB*g)+b)+
    (τp+4*δL+d₁*(b+loss)-32*b) with hEL
  have hLHS : nI*Z*(x^(-fQ+(τp+d₁*loss+4*δL))*((Cc*Cb*x^(τp+4*δL+d₁*(b+loss)-32*b))/r1)) ≤
      (122500*65536000*80/r1)*x^EL := by
    have h1 : nI*Z ≤ x^b*(122500*x^(4*α')) := mul_le_mul hnI hZ hZ0 (hpos b).le
    have h2 : Cc*Cb ≤ (65536000*x^(19*b)*x^(8*δL))*(80*x^(2*(CB*g)+b)) := by
      rw [← hb19, ← hδ4]
      exact mul_le_mul hCc hCb' hCb0 (by positivity)
    have hA : 0 ≤ x^(-fQ+(τp+d₁*loss+4*δL)) := (hpos _).le
    have hB : 0 ≤ x^(τp+4*δL+d₁*(b+loss)-32*b) := (hpos _).le
    calc nI*Z*(x^(-fQ+(τp+d₁*loss+4*δL))*((Cc*Cb*x^(τp+4*δL+d₁*(b+loss)-32*b))/r1))
        = (nI*Z)*(Cc*Cb)*(x^(-fQ+(τp+d₁*loss+4*δL))*x^(τp+4*δL+d₁*(b+loss)-32*b))/r1 := by
          ring
      _ ≤ (x^b*(122500*x^(4*α')))*((65536000*x^(19*b)*x^(8*δL))*(80*x^(2*(CB*g)+b)))*
            (x^(-fQ+(τp+d₁*loss+4*δL))*x^(τp+4*δL+d₁*(b+loss)-32*b))/r1 := by
          apply div_le_div_of_nonneg_right _ hr1.le
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg hA hB)
          exact mul_le_mul h1 h2 (mul_nonneg hCc0 hCb0) (by positivity)
      _ = (122500*65536000*80/r1)*(x^b*x^(4*α')*x^(-fQ+(τp+d₁*loss+4*δL))*x^(19*b)*x^(8*δL)*
            x^(2*(CB*g)+b)*x^(τp+4*δL+d₁*(b+loss)-32*b)) := by ring
      _ = (122500*65536000*80/r1)*x^EL := by
          rw [hEL, hpow, hpow, hpow, hpow, hpow, hpow]
  -- the right side
  set ER : ℝ := -Hq*g+(-fQ-g)+(-(δL+δL))+(-(CB*g)) with hER
  have hRHS : 16*x^ER ≤ thr*dens*(16*κ^2*x^(-(nwi+δL)))/Cr := by
    rw [hthr, hdens]
    have hκ2 : 16 ≤ 16*κ^2 := by nlinarith
    have hnw' : x^(-(δL+δL)) ≤ x^(-(nwi+δL)) := hmono _ _ (by linarith)
    have hζ' : x^(-fQ-g) ≤ x^(-fQ-ζ) := hmono _ _ (by linarith)
    have hCr' : x^(-(CB*g)) ≤ 1/Cr := by
      rw [Real.rpow_neg hx0.le, one_div]
      exact inv_anti₀ hCr0 hCr
    calc 16*x^ER = 16*(x^(-Hq*g)*x^(-fQ-g)*x^(-(δL+δL))*x^(-(CB*g))) := by
          rw [hER, hpow, hpow, hpow]
      _ ≤ 16*(x^(-Hq*g)*x^(-fQ-ζ)*x^(-(nwi+δL))*(1/Cr)) := by
          gcongr
      _ ≤ x^(-Hq*g)*x^(-fQ-ζ)*(16*κ^2*x^(-(nwi+δL)))/Cr := by
          have h0 : 0 ≤ x^(-Hq*g)*x^(-fQ-ζ)*x^(-(nwi+δL))/Cr := by positivity
          calc 16*(x^(-Hq*g)*x^(-fQ-ζ)*x^(-(nwi+δL))*(1/Cr))
              = 16*(x^(-Hq*g)*x^(-fQ-ζ)*x^(-(nwi+δL))/Cr) := by ring
            _ ≤ (16*κ^2)*(x^(-Hq*g)*x^(-fQ-ζ)*x^(-(nwi+δL))/Cr) :=
                mul_le_mul_of_nonneg_right hκ2 h0
            _ = _ := by ring
  -- the exponents
  have hgap : EL - ER ≤ -(4*b) := by
    have hexp : EL - ER = -(11*b)+4*α'+2*τp+2*(d₁*loss)+d₁*b+18*δL+(Hq+3*CB+1)*g := by
      rw [hEL, hER]; ring
    have hdl : d₁*loss ≤ b := by
      calc d₁*loss ≤ 1*loss := mul_le_mul_of_nonneg_right hd₁1 hloss0
        _ ≤ b := by linarith
    have hdb : d₁*b ≤ b := by
      calc d₁*b ≤ 1*b := mul_le_mul_of_nonneg_right hd₁1 hb.le
        _ = b := one_mul b
    rw [hexp]
    linarith
  have hfinal : (122500*65536000*80/r1)*x^EL < 16*x^ER := by
    have h4 : x^EL = x^(EL-ER)*x^ER := by rw [hpow]; ring_nf
    rw [h4]
    have hsmall : x^(EL-ER) ≤ x^(-(4*b)) := hmono _ _ hgap
    have hinv : x^(-(4*b)) * x^(4*b) = 1 := by rw [hpow]; simp
    have hC : 122500*65536000*80/r1 * x^(-(4*b)) < 16 := by
      have h5 : 122500*65536000*80/r1 = 16*(122500*65536000*16*5/r1/16)*1 := by ring
      have h6 : 122500*65536000*16*5/r1/16 < x^(4*b) := by
        have : 122500*65536000*16*5/r1/16 ≤ 122500*65536000*16*5/r1 := by
          apply div_le_self (by positivity) (by norm_num)
        linarith
      calc 122500*65536000*80/r1 * x^(-(4*b))
          = 16*((122500*65536000*16*5/r1/16)*x^(-(4*b))) := by ring
        _ < 16*(x^(4*b)*x^(-(4*b))) := by
            apply mul_lt_mul_of_pos_left _ (by norm_num)
            exact mul_lt_mul_of_pos_right h6 (hpos _)
        _ = 16 := by rw [mul_comm (x^(4*b)), hinv, mul_one]
    calc (122500*65536000*80/r1)*(x^(EL-ER)*x^ER)
        = ((122500*65536000*80/r1)*x^(EL-ER))*x^ER := by ring
      _ ≤ ((122500*65536000*80/r1)*x^(-(4*b)))*x^ER := by
          apply mul_le_mul_of_nonneg_right _ (hpos _).le
          exact mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ < 16*x^ER := mul_lt_mul_of_pos_right hC (hpos _)
  linarith [hLHS, hRHS, hfinal]

/-- **The comparison in the shape used by the incoherent assembly.** -/
theorem hkey_assembly {x budget α τp loss δ₀ L gS Hq CB nwi fQ ζ d₁ κ Cr nI Cc Cb thr dens r1 : ℝ}
    (hx : 1 ≤ x) (hb : 0 < budget) (hd₁1 : d₁ ≤ 1)
    (hnI : nI ≤ x^budget) (hCc0 : 0 ≤ Cc)
    (hCc : Cc ≤ 65536000*(x^budget)^19*(x^(2*(δ₀*L)))^4)
    (hCb0 : 0 ≤ Cb) (hCb : Cb ≤ 16*(1+(2*Cr)^2)*x^budget)
    (hCr0 : 0 < Cr) (hCr : Cr ≤ x^(CB*gS))
    (hthr : thr = x^(-Hq*gS)) (hdens : dens = x^(-fQ-ζ)) (hζ : ζ ≤ gS) (hκ : 1 ≤ κ)
    (hnw : nwi ≤ δ₀*L) (hτp : τp ≤ budget) (hloss0 : 0 ≤ loss) (hloss : loss ≤ budget)
    (hα : 0 ≤ α) (hαb : α ≤ budget/1000) (hδLb : 18*(δ₀*L) ≤ budget/8)
    (hg0 : 0 ≤ gS) (hCB : 0 ≤ CB) (hHq : 0 ≤ Hq) (hHqstep : (Hq+2*CB+2)*gS ≤ budget)
    (hr1 : 0 < r1) (hbig : 122500*65536000*16*5/r1 < x^(4*budget)) :
    nI*((1+2*24)*(2*x^(2*α)+2*24)^2)*
      (x^(-fQ+(τp+d₁*loss+4*(δ₀*L)))*((Cc*Cb*x^(τp+4*(δ₀*L)+d₁*(budget+loss)-32*budget))/r1)) <
      thr*dens*(16*κ^2*x^(-(nwi+δ₀*L)))/Cr := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hZ : (1+2*24)*(2*x^(2*α)+2*24)^2 ≤ 122500*x^(4*α) := by
    have h1 : (1 : ℝ) ≤ x^(2*α) := Real.one_le_rpow hx (by positivity)
    have h2 : x^(4*α) = (x^(2*α))^2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num; ring_nf
    rw [h2]
    have h3 : 2*x^(2*α)+2*24 ≤ 50*x^(2*α) := by linarith
    have h4 : (2*x^(2*α)+2*24)^2 ≤ (50*x^(2*α))^2 :=
      pow_le_pow_left₀ (by positivity) h3 2
    nlinarith
  have hg : (Hq+3*CB+1)*gS ≤ 3*budget/2 := by
    have h3 : (Hq+3*CB+1)*gS ≤ (3/2)*((Hq+2*CB+2)*gS) := by
      have : (Hq+3*CB+1) ≤ (3/2)*(Hq+2*CB+2) := by linarith
      nlinarith
    linarith
  exact hkey_from_bounds hx hb hd₁1 hnI (by positivity) hZ hCc0 hCc hCb0 hCb hCr0 hCr hthr hdens
    hζ hκ hnw hτp hloss0 hloss (by linarith) hδLb hg0 hCB hg hr1 hbig

end

end Submission.Obl.k4_profile_adapted_degree_reduction
