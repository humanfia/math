import Submission.Obl.k4_profile_adapted_degree_reduction.DiscoveryVolumePowers
import Submission.Obl.k4_profile_adapted_degree_reduction.NativeVelocityPolynomial

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Filter

noncomputable section

def discoveryConditionCost (q : ℕ) : ℕ :=
  3*q*discoveryVolumeCost q+2*narrowPowerCost q+2*q+100

structure DiscoveryScalarConditioning (q : ℕ) (N α g Cmk A : ℝ) : Prop where
  hA4 : 4 ≤ A
  hnorm : 2*(1+4*N^α) ≤ A
  hfloor : A⁻¹ ≤ (N^α)⁻¹/2
  hdet : A⁻¹ ≤ (N^(-(narrowPowerCost q : ℝ)*g))^2/(4*(4*N^α)^2)
  hcap : (discoveryVolumeFloor N α g Cmk q)⁻¹ ≤ A
  hcoeff : ((q : ℝ)+1)^3*velocityNormConstant q*(2*(4*N^α))^q ≤ A
  hpotential : ∀ E : ℝ, 0 ≤ E → E ≤ 1 →
    (32*((q : ℝ)+1)/discoveryVolumeFloor N α g Cmk q)^(3*q)*(N^α+E) ≤ A
  hdisc : ∀ (eps E : ℝ), 0 ≤ eps → eps ≤ 1 → 0 ≤ E → E ≤ 1 →
    (32*((q : ℝ)+1)/discoveryVolumeFloor N α g Cmk q)^(3*q)*
      ((N^α+eps)^2+4*N^α*E) ≤ A

/-- Every conditioning requirement of the concrete factory is paid by
ONE degree-dependent gain power, before future atlas/source data. -/
theorem eventually_discovery_conditioning (q : ℕ) (hq : 2 ≤ q)
    (Cmk : ℝ) (hCmk : 0 < Cmk) {α g : ℝ} (hα : 0 ≤ α) (hg : 0 < g) (hαg : α ≤ g) :
    ∀ᶠ N : ℝ in atTop,
      DiscoveryScalarConditioning q N α g Cmk (N^((discoveryConditionCost q : ℝ)*g)) := by
  let D := discoveryVolumeCost q
  let H := discoveryConditionCost q
  let Ccoef := ((q : ℝ)+1)^3*velocityNormConstant q*8^q
  let Crem := 8*(32*((q : ℝ)+1))^(3*q)
  have hCn : 0 < velocityNormConstant q := zero_lt_one.trans_le (velocityNormConstant_one_le q)
  have hCcoef : 0 < Ccoef := by dsimp only [Ccoef]; positivity
  have hCrem : 0 < Crem := by dsimp only [Crem]; positivity
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hnarrow : (0 : ℝ) ≤ narrowPowerCost q := Nat.cast_nonneg _
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hHeq : (H : ℝ) = 3*(q : ℝ)*(D : ℝ)+2*(narrowPowerCost q : ℝ)+2*q+100 := by
    dsimp only [H,D,discoveryConditionCost]
    push_cast
    rfl
  have hprod : 0 ≤ 3*(q : ℝ)*(D : ℝ) := by positivity
  have hH2 : (2 : ℝ) ≤ H := by nlinarith only [hHeq,hprod,hnarrow,hqR]
  have hHD : (D : ℝ) ≤ H := by
    have hh : 0 ≤ (3*(q : ℝ)-1)*(D : ℝ) := mul_nonneg (by linarith only [hqR]) hD0
    nlinarith only [hHeq,hh,hnarrow,hqR]
  have hHdet : 2*(narrowPowerCost q : ℝ)+3 ≤ H := by nlinarith only [hHeq,hprod,hqR]
  have hHcoef : (q : ℝ)+1 ≤ H := by nlinarith only [hHeq,hprod,hnarrow,hqR]
  have hHglobal : 3*(q : ℝ)*(D : ℝ)+3 ≤ H := by nlinarith only [hHeq,hnarrow,hqR]
  have hconst100 := (tendsto_rpow_atTop hg).eventually_ge_atTop (100 : ℝ)
  have hconstCoef := (tendsto_rpow_atTop hg).eventually_ge_atTop Ccoef
  have hconstRem := (tendsto_rpow_atTop hg).eventually_ge_atTop Crem
  filter_upwards [eventually_ge_atTop (2 : ℝ),hconst100,hconstCoef,hconstRem,
    eventually_discovery_volume_cap q Cmk hCmk hα hg hαg]
    with N hN2 h100 hCoef hRem hVol
  have hN : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  let X := N^g
  let kap := N^α
  let Aeng := N^((H : ℝ)*g)
  let v := discoveryVolumeFloor N α g Cmk q
  let remez := (32*((q : ℝ)+1)/v)^(3*q)
  have hv : 0 < v := hVol.1
  have hrem0 : 0 ≤ remez := by dsimp only [remez]; positivity
  have hX : 100 ≤ X := h100
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hkap : 1 ≤ kap := Real.one_le_rpow hN hα
  have hkap0 : 0 < kap := by linarith
  have hkapX : kap ≤ X := Real.rpow_le_rpow_of_exponent_le hN hαg
  have hA0 : 0 < Aeng := Real.rpow_pos_of_pos hN0 _
  have hXsq : X^2 ≤ Aeng := by
    dsimp only [X,Aeng]
    rw [← Real.rpow_mul_natCast hN0.le]
    apply Real.rpow_le_rpow_of_exponent_le hN
    norm_num
    nlinarith only [hH2,hg]
  have hnorm : 2*(1+4*kap) ≤ Aeng := by nlinarith only [hXsq,hX,hkapX]
  have hcap : v⁻¹ ≤ Aeng := hVol.2.trans (Real.rpow_le_rpow_of_exponent_le hN (by
    exact mul_le_mul_of_nonneg_right hHD hg.le))
  have hdetLarge : 64*kap^2*N^(2*(narrowPowerCost q : ℝ)*g) ≤ Aeng := by
    calc
      _ ≤ X*X^2*N^(2*(narrowPowerCost q : ℝ)*g) := by gcongr; linarith
      _ = N^((2*(narrowPowerCost q : ℝ)+3)*g) := by
        dsimp only [X]
        rw [← Real.rpow_mul_natCast hN0.le,← Real.rpow_add hN0,← Real.rpow_add hN0]
        congr 1
        ring
      _ ≤ Aeng := Real.rpow_le_rpow_of_exponent_le hN (mul_le_mul_of_nonneg_right hHdet hg.le)
  have hdet : Aeng⁻¹ ≤ (N^(-(narrowPowerCost q : ℝ)*g))^2/(4*(4*kap)^2) := by
    have hL0 : 0 < 64*kap^2*N^(2*(narrowPowerCost q : ℝ)*g) := by positivity
    apply ((inv_le_inv₀ hA0 hL0).mpr hdetLarge).trans_eq
    have he : (N^(-(narrowPowerCost q : ℝ)*g))^2 = (N^(2*(narrowPowerCost q : ℝ)*g))⁻¹ := by
      rw [← Real.rpow_mul_natCast hN0.le,← Real.rpow_neg hN0.le]
      congr 1
      ring
    rw [he]
    field_simp
    <;> norm_num
  have hcoeff : ((q : ℝ)+1)^3*velocityNormConstant q*(2*(4*kap))^q ≤ Aeng := by
    calc
      _ = Ccoef*kap^q := by dsimp only [Ccoef]; rw [show 2*(4*kap) = 8*kap by ring,mul_pow]; ring
      _ ≤ X*X^q := by gcongr
      _ = N^(((q : ℝ)+1)*g) := by
        dsimp only [X]
        rw [← Real.rpow_mul_natCast hN0.le,← Real.rpow_add hN0]
        congr 1
        ring
      _ ≤ Aeng := Real.rpow_le_rpow_of_exponent_le hN (mul_le_mul_of_nonneg_right hHcoef hg.le)
  have hRemez : remez ≤ (32*((q : ℝ)+1))^(3*q)*N^((3*(q : ℝ)*(D : ℝ))*g) := by
    calc
      _ ≤ (32*((q : ℝ)+1)*N^((D : ℝ)*g))^(3*q) := by
        dsimp only [remez]
        apply pow_le_pow_left₀ (by positivity)
        change 32*((q : ℝ)+1)*v⁻¹ ≤ _
        exact mul_le_mul_of_nonneg_left hVol.2 (by positivity)
      _ = _ := by
        rw [mul_pow,← Real.rpow_mul_natCast hN0.le]
        congr 2
        push_cast
        ring
  have hGlobal : remez*(8*X^2) ≤ Aeng := by
    calc
      _ ≤ ((32*((q : ℝ)+1))^(3*q)*N^((3*(q : ℝ)*(D : ℝ))*g))*(8*X^2) :=
        mul_le_mul_of_nonneg_right hRemez (by positivity)
      _ = Crem*N^((3*(q : ℝ)*(D : ℝ)+2)*g) := by
        dsimp only [Crem,X]
        rw [← Real.rpow_mul_natCast hN0.le]
        rw [show (3*(q : ℝ)*(D : ℝ)+2)*g = (3*(q : ℝ)*(D : ℝ))*g+g*2 by ring,Real.rpow_add hN0]
        ring
      _ ≤ X*N^((3*(q : ℝ)*(D : ℝ)+2)*g) := mul_le_mul_of_nonneg_right hRem (by positivity)
      _ = N^((3*(q : ℝ)*(D : ℝ)+3)*g) := by
        dsimp only [X]
        rw [← Real.rpow_add hN0]
        congr 1
        ring
      _ ≤ Aeng := Real.rpow_le_rpow_of_exponent_le hN (mul_le_mul_of_nonneg_right hHglobal hg.le)
  refine {
    hA4 := by nlinarith only [hXsq,hX]
    hnorm := hnorm
    hfloor := ?_
    hdet := hdet
    hcap := hcap
    hcoeff := hcoeff
    hpotential := ?_
    hdisc := ?_
  }
  · change Aeng⁻¹ ≤ kap⁻¹/2
    have h2kap : 2*kap ≤ Aeng := by linarith
    have hh := (inv_le_inv₀ hA0 (show 0 < 2*kap by positivity)).mpr h2kap
    apply hh.trans_eq
    field_simp
  · intro E hE hE1
    change remez*(kap+E) ≤ Aeng
    apply le_trans _ hGlobal
    exact mul_le_mul_of_nonneg_left (by nlinarith only [hkapX,hX,hE1,sq_nonneg (X-1)] : kap+E ≤ 8*X^2) hrem0
  · intro eps E heps heps1 hE hE1
    change remez*((kap+eps)^2+4*kap*E) ≤ Aeng
    apply le_trans _ hGlobal
    apply mul_le_mul_of_nonneg_left _ hrem0
    have hs : (kap+eps)^2 ≤ (X+1)^2 :=
      pow_le_pow_left₀ (by linarith only [hkap0,heps]) (by linarith only [hkapX,heps1]) 2
    have hh : kap*E ≤ X := (mul_le_mul hkapX hE1 hE hX0.le).trans_eq (mul_one X)
    nlinarith only [hs,hh,hX1,sq_nonneg (X-1)]

end
end Submission.Obl.k4_profile_adapted_degree_reduction
