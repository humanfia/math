/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/OriginalBroadNumerics.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/OriginalBroadNumerics.lean.
   Concrete original-law construction; no completion end theorem is used. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.OriginalBroadGroup

/-! All original time factors cancel in the broad group floor. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open scoped NNReal

noncomputable section

/-- The displayed MK3 fraction has exactly one physical-time cube in
both numerator and support denominator. -/
theorem broad_group_mass_identity {γ R δ h κ C V : ℝ}
    (hγ : γ ≠ 0) (hh : h ≠ 0) (hκ : κ ≠ 0) (hC : C ≠ 0) (hV : V ≠ 0) :
    (γ*R/4)*((δ/(120*(2*κ)^2))^3/2)/
      (((8*C*(4:ℝ)^3)^2*((γ*h/64)⁻¹)^3)*10*V) =
      R*γ^4*δ^3*h^3/(607985949695016960000*C^2*κ^6*V) := by
  field_simp
  <;> ring

/-- A single subpower envelope pays for all geometric constants,
source losses, strip filling and original joint support. -/
theorem broad_group_mass_envelope {K γ R δ h κ C V P : ℝ}
    (hK : 2000000 ≤ K) (hR : 0 ≤ R) (hh : 0 < h) (hκ : 0 < κ) (hC : 0 < C)
    (hV : 0 < V) (hP : 0 < P) (hκK : κ ≤ K) (hCK : C ≤ K)
    (hγK : (K^5)⁻¹ ≤ γ) (hδK : K⁻¹ ≤ δ) (hVol : V ≤ K^40*h^3*P) :
    R/(K^100*P) ≤
      (γ*R/4)*((δ/(120*(2*κ)^2))^3/2)/
        (((8*C*(4:ℝ)^3)^2*((γ*h/64)⁻¹)^3)*10*V) := by
  have hK1 : 1 ≤ K := by linarith
  have hK0 : 0 < K := by linarith
  have hγ : 0 < γ := (by positivity : 0 < (K^5)⁻¹).trans_le hγK
  have hδ : 0 < δ := (inv_pos.mpr hK0).trans_le hδK
  rw [broad_group_mass_identity hγ.ne' hh.ne' hκ.ne' hC.ne' hV.ne']
  have hconst : (607985949695016960000:ℝ) ≤ K^4 := by
    calc
      _ ≤ (2000000:ℝ)^4 := by norm_num
      _ ≤ K^4 := pow_le_pow_left₀ (by norm_num) hK 4
  have hden : 607985949695016960000*C^2*κ^6*V ≤ K^52*h^3*P := by
    calc
      _ ≤ K^4*K^2*K^6*(K^40*h^3*P) := by gcongr
      _ = _ := by ring
  have hpow : K^52 ≤ K^100*γ^4*δ^3 := by
    calc
      _ ≤ K^77 := pow_le_pow_right₀ hK1 (by norm_num)
      _ = K^100*((K^5)⁻¹)^4*(K⁻¹)^3 := by field_simp
      _ ≤ _ := by gcongr
  have hden' : 607985949695016960000*C^2*κ^6*V ≤ K^100*P*γ^4*δ^3*h^3 := by
    calc
      _ ≤ K^52*h^3*P := hden
      _ ≤ (K^100*γ^4*δ^3)*h^3*P := by gcongr
      _ = _ := by ring
  apply (div_le_div_iff₀ (by positivity : 0 < K^100*P)
    (by positivity : 0 < 607985949695016960000*C^2*κ^6*V)).mpr
  calc
    _ ≤ R*(K^100*P*γ^4*δ^3*h^3) := mul_le_mul_of_nonneg_left hden' hR
    _ = _ := by ring

/-- The original grid error has only a fixed single cost. -/
theorem broad_group_power_floor {N ρ Ξ L δ₀ d₁ ag τ gap : ℝ}
    (hN : 1 ≤ N) (hL : 0 ≤ L) (hρΞ : 0 ≤ ρ*Ξ*L)
    (hδ : δ₀ ≤ ρ*Ξ/100) (hτ : 0 ≤ τ) (hgap : gap=ag*L) :
    let K := N^(ρ*Ξ*L/1000)
    N^(-((d₁*ag+ρ*Ξ)*L)-τ) ≤ 1/(K^100*N^(d₁*gap+10*δ₀*L)) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  dsimp only
  have hpow : (N^(ρ*Ξ*L/1000))^100 = N^((ρ*Ξ*L/1000)*100) := by
    simpa only [Nat.cast_ofNat] using (Real.rpow_mul_natCast hN0.le (ρ*Ξ*L/1000) 100).symm
  rw [hpow,← Real.rpow_add hN0,one_div,← Real.rpow_neg hN0.le,hgap]
  apply Real.rpow_le_rpow_of_exponent_le hN
  have hδL := mul_le_mul_of_nonneg_right hδ hL
  nlinarith

section Actual
variable {W m Mp Dp : ℕ} {p : OriginalPath W} {Nk L κ₁ δ₀ σp : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σp)

include hp in
/-- The original isotropic determinant bounds and linear profile absorb
the entire support census. Raw polynomial heights do not appear. -/
theorem originalSupportVolume_envelope (hN : 1 ≤ Nk) {K : ℝ} (hK : 2000000 ≤ K)
    (hκK : p.κ ≤ K) (b : Fin p.C) (n : ℕ) (hn : p.lev b+n < m)
    {width : ℝ} (hwidth : 0 < width) (hfine : delta Nk (p.r (p.lev b+n)) ≤ width)
    {d₁ : ℝ} (hprofile : ∀ r, 0 ≤ r → r ≤ L → |f r-f 0-d₁*r| ≤ δ₀*L)
    (hrb : p.r (p.lev b) ≤ L) (hrn : p.r (p.lev b+n) ≤ L) :
    originalSupportVolume p Nk L δ₀ f b n width ≤
      K^40 * (((2:ℝ)^p.T (p.lev b))⁻¹)^3 *
        Nk^(d₁*(p.r (p.lev b+n)-p.r (p.lev b))+10*δ₀*L) := by
  have hN0 : 0 < Nk := zero_lt_one.trans_le hN
  have hκ1 : 1 ≤ p.κ := hp.one_le_slack
  have hκ0 : 0 ≤ p.κ := zero_le_one.trans hκ1
  have hK1 : 1 ≤ K := by linarith
  have hκ5 : 1 ≤ p.κ^5 := one_le_pow₀ hκ1
  have hκ35 : p.κ^3 ≤ p.κ^5 := pow_le_pow_right₀ hκ1 (by omega)
  have hκ13 : p.κ ≤ p.κ^3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hκ1 (by omega : 1 ≤ 3)
  have hb := hp.level_bounds (p.lev b) (hp.label_level b)
  have hbn := hp.level_bounds (p.lev b+n) hn
  have hnwb : |p.nw (p.lev b)| ≤ δ₀*L := by simpa using hb.2.2.2.2.1
  have hnwn : |p.nw (p.lev b+n)| ≤ δ₀*L := by simpa using hbn.2.2.2.2.1
  have hnwb' := abs_le.mp hnwb
  have hnwn' := abs_le.mp hnwn
  have hA : 1 ≤ Nk^(p.nw (p.lev b)+δ₀*L) :=
    Real.one_le_rpow hN (by linarith)
  have hdiff : f (p.r (p.lev b+n))-f (p.r (p.lev b)) ≤
      d₁*(p.r (p.lev b+n)-p.r (p.lev b))+2*δ₀*L := by
    have hb' := abs_le.mp (hprofile _ hb.2.1.le hrb)
    have hn' := abs_le.mp (hprofile _ hbn.2.1.le hrn)
    linarith
  have hratio : delta Nk (p.r (p.lev b+n))/width ≤ 1 :=
    (div_le_one hwidth).mpr hfine
  have hfirst : 2*((1+6*p.κ^3+18*p.κ^5)*delta Nk (p.r (p.lev b+n))/width)+2 ≤
      52*p.κ^5 := by
    have hpos : 0 ≤ 1+6*p.κ^3+18*p.κ^5 := by positivity
    have h := mul_le_mul_of_nonneg_left hratio hpos
    rw [← mul_div_assoc,mul_one] at h
    nlinarith
  have hsecond : 2*p.κ^3*Nk^(p.nw (p.lev b)+δ₀*L)+2*p.κ ≤
      4*p.κ^3*Nk^(p.nw (p.lev b)+δ₀*L) := by
    have hκ3A : p.κ ≤ p.κ^3*Nk^(p.nw (p.lev b)+δ₀*L) :=
      hκ13.trans (le_mul_of_one_le_right (by positivity) hA)
    linarith
  have hexp : 3*(p.nw (p.lev b)+δ₀*L)+
      ((f (p.r (p.lev b+n))-f (p.r (p.lev b)))+
        (p.nw (p.lev b+n)-p.nw (p.lev b))+2*(δ₀*L)) ≤
      d₁*(p.r (p.lev b+n)-p.r (p.lev b))+10*δ₀*L := by linarith
  calc
    originalSupportVolume p Nk L δ₀ f b n width ≤
      432*(52*p.κ^5)*
        (((2:ℝ)^p.T (p.lev b))⁻¹*(4*p.κ^3*Nk^(p.nw (p.lev b)+δ₀*L)))^3 * p.κ^2 *
          Nk^((f (p.r (p.lev b+n))-f (p.r (p.lev b)))+
            (p.nw (p.lev b+n)-p.nw (p.lev b))+2*(δ₀*L)) := by
      dsimp only [originalSupportVolume]
      gcongr
    _ = 1437696*(((2:ℝ)^p.T (p.lev b))⁻¹)^3*p.κ^16 *
      Nk^(3*(p.nw (p.lev b)+δ₀*L)+
        ((f (p.r (p.lev b+n))-f (p.r (p.lev b)))+
          (p.nw (p.lev b+n)-p.nw (p.lev b))+2*(δ₀*L))) := by
      conv_rhs => rw [show 3*(p.nw (p.lev b)+δ₀*L)+
          ((f (p.r (p.lev b+n))-f (p.r (p.lev b)))+
            (p.nw (p.lev b+n)-p.nw (p.lev b))+2*(δ₀*L)) =
          (p.nw (p.lev b)+δ₀*L)*3+
            ((f (p.r (p.lev b+n))-f (p.r (p.lev b)))+
              (p.nw (p.lev b+n)-p.nw (p.lev b))+2*(δ₀*L)) by ring,
        Real.rpow_add hN0,
        show Nk^((p.nw (p.lev b)+δ₀*L)*3)=(Nk^(p.nw (p.lev b)+δ₀*L))^3 from by
          simpa only [Nat.cast_ofNat] using
            Real.rpow_mul_natCast hN0.le (p.nw (p.lev b)+δ₀*L) 3]
      ring
    _ ≤ K*(((2:ℝ)^p.T (p.lev b))⁻¹)^3*K^16 *
      Nk^(d₁*(p.r (p.lev b+n)-p.r (p.lev b))+10*δ₀*L) := by
      gcongr <;> linarith
    _ ≤ K^40*(((2:ℝ)^p.T (p.lev b))⁻¹)^3 *
      Nk^(d₁*(p.r (p.lev b+n)-p.r (p.lev b))+10*δ₀*L) := by
      rw [show K*(((2:ℝ)^p.T (p.lev b))⁻¹)^3*K^16 =
        K^17*(((2:ℝ)^p.T (p.lev b))⁻¹)^3 by ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK1 (by norm_num : 17 ≤ 40))
          (by positivity)) (by positivity)

end Actual

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
