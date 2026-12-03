import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalAmplitudeCell
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.CellCoefficientBounds

/-! The fixed polynomial signal degree changes the accepted quadratic
cell numerics by one constant multiplier. All profile powers are imported. -/

namespace Submission.Obl.k4_profile_adapted_degree_reduction.PolynomialCellNumerics

open MeasureTheory Set
open scoped ENNReal
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
open Submission.Obl.k4_profile_adapted_degree_reduction.OriginalAmplitude
open Submission.Obl.k4_profile_adapted_degree_reduction.PolynomialCoreBand

noncomputable section
set_option autoImplicit false

def degreeMultiplier (D : ℕ) : ℝ :=
  max 1 ((Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.spatialBandMultiplicity D : ℝ)/(Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.spatialBandMultiplicity 2 : ℝ))

theorem degreeMultiplier_one_le (D : ℕ) : 1 ≤ degreeMultiplier D := le_max_left _ _

theorem amplitude_constant_le_quadratic (D : ℕ) {W : ℕ} (p : OriginalPath W)
    {Uclass Uhidden E₀ E₁ A mhidden : ℝ} (hκ : 0 ≤ p.κ) (hU : 0 ≤ Uhidden)
    (hE : E₀ ≤ E₁) (hE₁ : 0 ≤ E₁) (hA : 0 ≤ A) (hm : 0 < mhidden) :
    amplitudeBandConstant D p.κ Uclass Uhidden E₀ A mhidden ≤
      degreeMultiplier D*classBandMassConstant p Uclass Uhidden E₁ A mhidden := by
  let ratio := (Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.spatialBandMultiplicity D : ℝ)/(Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.spatialBandMultiplicity 2 : ℝ)
  have hratio : 0 ≤ ratio := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hmult : 1 ≤ degreeMultiplier D := degreeMultiplier_one_le D
  have hmult0 : 0 ≤ degreeMultiplier D := zero_le_one.trans hmult
  have hratioK : ratio ≤ degreeMultiplier D := le_max_right _ _
  let F₀ := 16*(1+Uclass^2)*regularCoreSlabConstant p.κ Uhidden E₀ A mhidden
  let F₁ := 16*(1+Uclass^2)*regularCoreSlabConstant p.κ Uhidden E₁ A mhidden
  have hF₁ : 0 ≤ F₁ := by unfold F₁ regularCoreSlabConstant; positivity
  have hFF : F₀ ≤ F₁ := by unfold F₀ F₁ regularCoreSlabConstant; gcongr
  have hright : F₀*ratio ≤ degreeMultiplier D*max p.κ F₁ := by
    calc _ ≤ F₁*degreeMultiplier D := mul_le_mul hFF hratioK hratio hF₁
         _ = degreeMultiplier D*F₁ := mul_comm _ _
         _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hmult0
  have hleft : p.κ ≤ degreeMultiplier D*max p.κ F₁ := by
    calc p.κ = 1*p.κ := (one_mul _).symm
         _ ≤ degreeMultiplier D*p.κ := mul_le_mul_of_nonneg_right hmult hκ
         _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) hmult0
  unfold amplitudeBandConstant polynomialSlabConstant classBandMassConstant
  have heq : 16*(1+Uclass^2)*
      (regularCoreSlabConstant p.κ Uhidden E₀ A mhidden*
        (Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.spatialBandMultiplicity D : ℝ)/(Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.spatialBandMultiplicity 2 : ℝ))=F₀*ratio := by
    dsimp [F₀,ratio]
    ring
  rw [heq]
  exact max_le hleft hright

theorem actual_amplitude_constant_le_quadratic (D : ℕ) {W : ℕ} (p : OriginalPath W)
    {N α Uquery Uclass A base : ℝ} (hN : 0 < N) (hκ : 1 ≤ p.κ)
    (hκα : p.κ ≤ N^α) (hU : 0 ≤ Uclass) (hquery : Uquery ≤ Uclass) (hA : 0 ≤ A) :
    amplitudeBandConstant D p.κ Uclass (2*p.κ) (16*p.κ^5+Uquery)
      (A*N^base) (1/(2*p.κ)) ≤
        degreeMultiplier D*classBandMassConstant p Uclass (2*p.κ)
          (packetCoreError p.κ N α Uclass) (A*N^base) (1/(2*p.κ)) := by
  have hκ0 : 0 < p.κ := zero_lt_one.trans_le hκ
  have hE : 16*p.κ^5+Uquery ≤ packetCoreError p.κ N α Uclass := by
    have hh := mul_le_mul_of_nonneg_right hκα (pow_nonneg hκ0.le 4)
    unfold packetCoreError
    nlinarith only [hh,hquery]
  exact amplitude_constant_le_quadratic D p hκ0.le (by positivity) hE
    (by unfold packetCoreError; positivity) (by positivity) (by positivity)

theorem total_factor_bound (D : ℕ) {W : ℕ} (p : OriginalPath W)
    {N δ₀ L Kworld K θ α Uquery Uclass A base ε d τ pad loss gain fclass : ℝ}
    (hN : 1 ≤ N) (hε : 0 ≤ ε) (hδ : 0 ≤ δ₀*L)
    (hκ1 : 1 ≤ p.κ) (hκ : p.κ ≤ N^ε) (hκα : p.κ ≤ N^α)
    (hKworld0 : 0 ≤ Kworld) (hKworld : Kworld ≤ N^ε) (hK0 : 0 ≤ K) (hK : K ≤ N^ε)
    (hθ : 0 < θ) (hθinv : θ⁻¹ ≤ N^ε)
    (hα : N^α ≤ N^ε) (hU0 : 0 ≤ Uclass) (hU : Uclass ≤ N^ε) (hquery : Uquery ≤ Uclass)
    (hA0 : 0 ≤ A) (hA : A ≤ N^ε) (hbase : N^base ≤ N^ε)
    (hd : d < 1) (hpad0 : 0 ≤ pad) (hloss0 : 0 ≤ loss)
    (hτ : τ ≤ ε) (hpad : pad ≤ ε) (hloss : loss ≤ ε) :
    N^(-fclass+τ+d*loss+4*δ₀*L)*
      ((sameAmplitudeCellCountConstant p N δ₀ L Kworld K θ*
        amplitudeBandConstant D p.κ Uclass (2*p.κ) (16*p.κ^5+Uquery)
          (A*N^base) (1/(2*p.κ))*
            N^(τ+4*δ₀*L+d*(pad+loss)-gain/2))/(1-(2 : ℝ)^(-((1-d)/2)))) ≤
      degreeMultiplier D*(packetCellPolynomialConstant/(1-(2 : ℝ)^(-((1-d)/2))))*
        N^(-fclass+16*δ₀*L+38*ε-gain/2) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hκ0 : 0 ≤ p.κ := zero_le_one.trans hκ1
  have hmon := actual_amplitude_constant_le_quadratic D p (base := base) hN0 hκ1 hκα hU0 hquery hA0
  have hcount : 0 ≤ sameAmplitudeCellCountConstant p N δ₀ L Kworld K θ := by
    unfold sameAmplitudeCellCountConstant originalCoarseCellVolumeFactor originalCoarseCellRadius
    positivity
  have hden : 0 < 1-(2 : ℝ)^(-((1-d)/2)) := by
    have hh := (amplitude_decay_ratio_lt_one (show 0 < (1-d)/2 by linarith only [hd])).2
    linarith only [hh]
  have hmono := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmon hcount)
        (Real.rpow_nonneg hN0.le (τ+4*δ₀*L+d*(pad+loss)-gain/2))) hden.le)
      (Real.rpow_nonneg hN0.le (-fclass+τ+d*loss+4*δ₀*L))
  have hquad := packet_cell_total_factor_bound p (gain := gain) (fclass := fclass) hN hε hδ hκ1 hκ hKworld0 hKworld hK0 hK hθ
    hθinv hα hU0 hU hA0 hA hbase hd hpad0 hloss0 hτ hpad hloss
  have hquad' := mul_le_mul_of_nonneg_left hquad
    (zero_le_one.trans (degreeMultiplier_one_le D))
  apply hmono.trans
  convert hquad' using 1 <;> ring

end
end Submission.Obl.k4_profile_adapted_degree_reduction.PolynomialCellNumerics
