/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/OriginalBroadCandidate.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/OriginalBroadCandidate.lean.
   Concrete original-law construction; no completion end theorem is used. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.OriginalBroadNumerics
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.LocalGroupCandidate

/-! The actual broad mask gives the frozen direct candidate. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

section Actual
variable {W m Mp Dp : ℕ} {p : OriginalPath W} {Nk L κ₁ δ₀ σp : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σp)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid Nk L ω ν E B m s Ξ Mf Df 2 α e H)

include hp ha in
/-- All geometric suppliers of the broad exit are now actual: the
source's broad-mask floor is the branch condition. No full-reference
floor is assumed for a selected intercept group. -/
theorem exists_original_broad_candidate_mesh (hN : 2 ≤ Nk) (hL : 0 < L)
    (hν : ∀ w, IsProbabilityMeasure (ν w)) (hB : ∀ w, 0 < B w)
    {Cmk : ℝ} (hC : 0 < Cmk) (hMK : Submission.Lib.K4ContinuousKakeya.FiniteMK 3 Cmk)
    {ρ d₁ τ : ℝ} (hρΞ : 0 ≤ ρ*Ξ*L) (hδ₀ : δ₀ ≤ ρ*Ξ/100) (hτ : 0 ≤ τ)
    (hprofile : ∀ r, 0 ≤ r → r ≤ L → |f r-f 0-d₁*r| ≤ δ₀*L)
    {K : ℝ} (hK : 2000000 ≤ K) (hKupper : K ≤ Nk^(ρ*Ξ*L/1000))
    (hκK : p.κ ≤ K) (hCK : Cmk ≤ K)
    (v : Fin a.n) (b : Fin p.C) (hw : p.world (a.original v) = p.world b)
    (hlev : a.level ≤ p.lev b)
    {Mc : ℕ} (hMc : 3*Mf+9 ≤ Mc)
    (n : ℕ) (hn : p.lev b+n < m)
    (ag width : ℝ) (hag0 : 0 ≤ ag) (hgain : Ξ ≤ ag) (hag : ag ≤ 1/8)
    (hroom : p.r (p.lev b)+2*ag*L ≤ L)
    (hsupport : p.r (p.lev b+n)=p.r (p.lev b)+ag*L)
    (hwidth : 0 < width) (hwidth1 : width ≤ 1)
    (hfine : delta Nk (p.r (p.lev b+n)) ≤ width)
    (hpower : Nk^α ≤ Nk^(ρ*Ξ*L+τ))
    (hdepth : p.r a.level ≤ p.r (p.lev b)+ag*L)
    (hownfit : Nk^α*delta Nk (p.r a.level+e*
      (Real.log ((2:ℝ)^p.T a.level)/Real.log Nk)) ≤ width)
    (hfit : Nk^α*delta Nk (p.r a.level+e*
      (Real.log ((2:ℝ)^p.T a.level)/Real.log Nk))+width/2 ≤
        Nk^(ρ*Ξ*L+τ)*delta Nk (p.r (p.lev b)+ag*L))
    (S : Set Incidence) (hS : MeasurableSet S)
    (hSv : S ⊆ a.counted v) (hSb : S ⊆ p.counted b) (hSH : S ⊆ H (p.world b))
    (hSopen : ∀ z ∈ S, (p.bin b:ℝ)/(2:ℝ)^p.T (p.lev b) < z.2 ∧
      z.2 < ((p.bin b:ℝ)+1)/(2:ℝ)^p.T (p.lev b))
    (hSterm : ∀ z ∈ S, ∃ b', p.lev b'=m-1 ∧ p.world b'=p.world b ∧ z ∈ p.counted b') :
    ∃ bm : ℝ≥0, 0 < bm ∧ ∀ (δ γ : ℝ),
      K⁻¹ ≤ δ → δ ≤ 1 →
      (K^5)⁻¹ ≤ γ →
      γ*(((2:ℝ)^p.T (p.lev b))⁻¹*(ν (p.world b)).real (p.assigned b))/2 ≤
        (((ν (p.world b)).restrict (p.assigned b)).prod volume).real
          (originalBroadMask a (ν (p.world b)) v b S bm width δ) →
      DirectCandidate Nk L W ν B Mc d₁ ρ Ξ τ p.r p.T p.C p.lev p.world p.bin p.assigned H := by
  letI : ∀ w, IsProbabilityMeasure (ν w) := hν
  have hN1 : 1 ≤ Nk := by linarith
  have hN0 : 0 < Nk := by linarith
  have hκ : 0 < p.κ := zero_lt_one.trans_le hp.one_le_slack
  have hv := ha.2.2.2.2.2.2.2.2.1 v
  have hmdo : delta Nk (p.r (p.lev b+n)) ≤ delta Nk (p.r (p.lev (a.original v))) := by
    apply Submission.Obl.k4_clean_cover_graph_atlas.delta_antitone hN1
    rw [hv.1,hsupport]
    exact hdepth
  obtain ⟨bm,hbm,hbroad⟩ := exists_original_broad_group_mesh hp ha hN hC.le hMK v b hw
    (hB _) n hn S hS hSv hSb hSH hSopen hSterm hwidth hmdo hownfit
  refine ⟨bm,hbm,?_⟩
  intro δ γ hδK hδ1 hγK hmass
  have hK0 : 0 < K := by linarith
  have hδ : 0 < δ := (inv_pos.mpr hK0).trans_le hδK
  have hγ : 0 < γ := (by positivity : 0 < (K^5)⁻¹).trans_le hγK
  obtain ⟨g,hg⟩ := hbroad δ γ hδ hδ1 hγ hmass
  let R := ((2:ℝ)^p.T (p.lev b))⁻¹*(ν (p.world b)).real (p.assigned b)
  let Vol := originalSupportVolume p Nk L δ₀ f b n width
  let P := Nk^(d₁*(p.r (p.lev b+n)-p.r (p.lev b))+10*δ₀*L)
  have hVol : 0 < Vol := originalSupportVolume_pos hp hN0 b n hwidth
  have hP : 0 < P := by dsimp only [P]; positivity
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hrb : p.r (p.lev b) ≤ L := by nlinarith [mul_nonneg hag0 hL.le]
  have hrn : p.r (p.lev b+n) ≤ L := by rw [hsupport]; nlinarith [mul_nonneg hag0 hL.le]
  have hVolbd := originalSupportVolume_envelope hp hN1 hK hκK b n hn hwidth hfine
    hprofile hrb hrn
  have hnum := broad_group_mass_envelope hK hR (by positivity : 0 < ((2:ℝ)^p.T (p.lev b))⁻¹)
    hκ hC hVol hP hκK hCK hγK hδK hVolbd
  have hpow0 := broad_group_power_floor (d₁ := d₁) hN1 hL.le hρΞ hδ₀ hτ
    (show p.r (p.lev b+n)-p.r (p.lev b)=ag*L by rw [hsupport]; ring)
  have hpow : Nk^(-((d₁*ag+ρ*Ξ)*L)-τ) ≤ 1/(K^100*P) :=
    hpow0.trans (one_div_le_one_div_of_le (by positivity : 0 < K^100*P) (by gcongr))
  have hmassreal : Nk^(-((d₁*ag+ρ*Ξ)*L)-τ)*R ≤
      (γ*R/4)*((δ/(120*(2*p.κ)^2))^3/2)/
        (((8*Cmk*(4:ℝ)^3)^2*((γ*((2:ℝ)^p.T (p.lev b))⁻¹/64)⁻¹)^3)*10*Vol) := by
    apply le_trans ?_ hnum
    calc
      _ ≤ (1/(K^100*P))*R := mul_le_mul_of_nonneg_right hpow hR
      _ = R/(K^100*P) := by ring
  have href : ENNReal.ofReal (Nk^(-((d₁*ag+ρ*Ξ)*L)-τ)/(2:ℝ)^p.T (p.lev b))*
      ν (p.world b) (p.assigned b) =
        ENNReal.ofReal (Nk^(-((d₁*ag+ρ*Ξ)*L)-τ)*R) := by
    conv_lhs => rhs; rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp only [R,Measure.real]
    ring
  apply direct_candidate_of_local_heavy_group hp ha hN hν hB v b hw hlev hMc
    d₁ ρ τ ag width g hgain hag hroom hwidth hwidth1 hpower hdepth hfit
  rw [href]
  apply (ENNReal.ofReal_le_ofReal hmassreal).trans
  simpa only [NNReal.coe_inv,NNReal.coe_mk] using hg

end Actual

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
