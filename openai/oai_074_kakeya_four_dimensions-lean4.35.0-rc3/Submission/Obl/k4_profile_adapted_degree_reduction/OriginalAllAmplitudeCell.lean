import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalAmplitudeCell
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.AmplitudeBuckets

/-!
# The original cell cap over all amplitudes (x1100)

x1099's `OriginalAmplitude.same_amplitude_cell_cap` bounds the mass of a current source in one
deep coarse cell when all touching original packets share one amplitude window `N^γ`. Here
the packets are sorted into the canonical dyadic amplitude buckets of the accepted o290
`AmplitudeBuckets`. The window, the regular-core slab and the bucket menus are produced from
the per-packet amplitudes, and the bucket bounds are summed geometrically
(`all_amplitude_cell_cap`). The ratio `2^{-(1-d₁)/2}` comes from the decay `N^{-(1-d₁)γ/2}`.

Adapted from: the accepted o290 `OriginalSource.actual_all_amplitude_class_cell_cap`
(`Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.AllAmplitudeClassCell`).
Here it is applied to x1099's degree-free cell cap, with an independent polynomial sheet signal
and a quadratic physical test.
-/

namespace Submission.Obl.k4_profile_adapted_degree_reduction.OriginalAmplitude

open MeasureTheory Set Metric MvPolynomial
open scoped ENNReal
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
open Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
open Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing
open Submission.Obl.k4_uncapped_native_capping.UWE (coarseDepthGrid)
open Submission.Obl.k4_profile_adapted_degree_reduction.PolynomialCoreBand

noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 1600000 in
/-- **All-amplitude original cell cap.** -/
theorem all_amplitude_cell_cap {d : ProblemData} {S η : ℝ} (hd : d.Valid S η)
    {k m Mp Dp : ℕ} {p : OriginalPath (d.W k)} {κ₁ δ₀ σ : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f
      κ₁ m s δ₀ Mp Dp σ)
    {d₁ τ ag a loss pad Uclass : ℝ}
    (hd₁ : 0 ≤ d₁) (hd₁1 : d₁ < 1) (hτ : 0 ≤ τ)
    (hlinear : ∀ t, 0 ≤ t → t ≤ d.L → |d.f t-d.f 0-d₁*t| ≤ δ₀*d.L)
    (parent : Fin p.C) (j : ℕ) (hj : j < m) (hrjL : p.r j ≤ d.L)
    (hq : 0 ≤ p.r j+ag*d.L) (hqL : p.r j+ag*d.L ≤ d.L)
    (hloss : 0 < loss) (hpad : 0 ≤ pad) (hround : 2 ≤ d.N k ^ pad)
    (D : ℕ) (hD : 1 ≤ D)
    (hclock : (D : ℝ)*((2 : ℝ)^p.T j)⁻¹ = originalClockLength p parent)
    (code : Fin 3 → ℤ) {K θ : ℝ} (hK : 0 ≤ K) (hθ : 0 < θ)
    (hω : 0 < d.ω k (p.world parent))
    (old current : Measure Incidence)
    (hold : old ≤ ENNReal.ofReal (d.ω k (p.world parent)) •
      d.incidenceMeasure k (p.world parent)) (hcurrent : current ≤ old)
    (hcell : ∀ᵐ z ∂current, z ∈ originalCoarseCellEvent p parent D code K)
    (hpure : ∀ t ∈ coarseDepthGrid d.L loss, ∀ᵐ z ∂old,
      d.g k (p.world parent) t (observation (d.B k (p.world parent)) (delta (d.N k) t) z) ≤
        ENNReal.ofReal (d.N k ^ (-d.f t+τ)))
    (test signal : Poly) (htest : test.totalDegree ≤ 2)
    (Dsignal : ℕ) (hDsignal : 2 ≤ Dsignal) (hsignal : signal.totalDegree ≤ Dsignal)
    (hUclass : 0 < Uclass)
    (hfit : ∀ᵐ z ∂current,
      |eval (point z.1 z.2) test| ≤ Uclass*delta (d.N k) (p.r j+ag*d.L) ∧
      d.B k (p.world parent)/Uclass ≤ |eval (point z.1 z.2) (pderiv (3 : Fin 4) test)|)
    (Q : Finset (Fin p.C)) (parts events : Fin p.C → Set Incidence)
    (hparts : ∀ b ∈ Q, MeasurableSet (parts b))
    (hpartsSub : ∀ b ∈ Q, parts b ⊆ p.counted b)
    (hcover : ∀ᵐ z ∂current, ∃ b ∈ Q, z ∈ parts b)
    (hlevel : ∀ b ∈ Q, p.lev b = j) (hworld : ∀ b ∈ Q, p.world b = p.world parent)
    (hevents : ∀ b ∈ Q, MeasurableSet (events b))
    (hsub : ∀ b ∈ Q, events b ⊆ p.counted b)
    (hfloor : ∀ b ∈ Q, current (parts b) ≠ 0 →
      ENNReal.ofReal θ*originalReference p (d.ω k) (d.ν k) b ≤ old (events b))
    (hlight : ∀ b ∈ Q, current (parts b) ≤
      ENNReal.ofReal (d.N k ^ (-d₁*ag*d.L-a-τ))*originalReference p (d.ω k) (d.ν k) b)
    (amplitude : Fin p.C → ℝ) (Cwindow base : ℝ)
    (hCwindow : 0 ≤ Cwindow) (hbase : 0 ≤ base) (hbaseSmall : base ≤ a)
    (hwindowBudget : 2*Cwindow ≤ d.N k ^ base)
    (center : Base → ℝ) (hcenter : Measurable center)
    (hwindow : ∀ b ∈ Q, current (parts b) ≠ 0 → ∀ z ∈ events b,
      |d.B k (p.world parent)*point z.1 z.2 3-center (basePoint z)| ≤
        Cwindow*delta (d.N k) (p.r j)*max 1 (amplitude b/delta (d.N k) (p.r j)))
    (core : OriginalCoreCatalog p)
    (hgraph : ∀ b ∈ Q, current (parts b) ≠ 0 → (core.graph b).totalDegree ≤ 2)
    (hradius : ∀ b ∈ Q, current (parts b) ≠ 0 → 0 < core.radius b ∧ core.radius b ≤ 1)
    (hsign : ∀ b ∈ Q, current (parts b) ≠ 0 → (core.sign b)^2 = 1)
    (hsafe : ∀ b ∈ Q, current (parts b) ≠ 0 →
      DiscPosOn (core.graph b) (core.center b) (2*core.radius b))
    (E₀ mhidden Uhidden A offset : ℝ) (hE : 0 ≤ E₀) (hm : 0 < mhidden)
    (hU : 0 ≤ Uhidden) (hA : 0 < A)
    (hslab : ∀ b ∈ Q, current (parts b) ≠ 0 →
      ∀ᵐ z ∂current.restrict (parts b),
        quarterNativePoint p b (hp.chart b).1 (zero_lt_one.trans_le hp.one_le_slack)
          (core.center b) (core.radius b) z ∈
            regularCoreBand (core.graph b) (unitNativeTest p b 1 signal)
              (core.center b) (core.radius b) (core.sign b) (core.coordinate b) offset
              (E₀*delta (d.N k) (p.r (p.lev b))) mhidden Uhidden (amplitude b/A)) :
    current univ ≤
      classCubeScale (d.ω k (p.world parent)) (((2 : ℝ)^p.T j)⁻¹) (d.N k)
        (d.f (p.r j+ag*d.L)) (τ+d₁*loss+4*δ₀*d.L)*
      ENNReal.ofReal
        ((sameAmplitudeCellCountConstant p (d.N k) δ₀ d.L (d.K k) K θ*
          amplitudeBandConstant Dsignal p.κ Uclass Uhidden E₀ (A*d.N k ^ base) mhidden*
            d.N k ^ (τ+4*δ₀*d.L+d₁*(pad+loss)-(1-d₁)*a/2))/
              (1-(2 : ℝ)^(-((1-d₁)/2)))) := by
  classical
  have hN : 1 < d.N k := lt_of_lt_of_le (by norm_num) (hd.1 k)
  have hN0 : 0 < d.N k := zero_lt_one.trans hN
  have hδ : 0 < delta (d.N k) (p.r j) := Submission.Lib.K4XInterface.gδ_pos _ _
  have hκ : 0 < p.κ := zero_lt_one.trans_le hp.one_le_slack
  let bucket := amplitudeBucketSet Q parts amplitude (delta (d.N k) (p.r j))
  let menu := amplitudePacketMenu Q amplitude (delta (d.N k) (p.r j))
  let currentAt := fun n => current.restrict (bucket n)
  let V := classCubeScale (d.ω k (p.world parent)) (((2 : ℝ)^p.T j)⁻¹) (d.N k)
    (d.f (p.r j+ag*d.L)) (τ+d₁*loss+4*δ₀*d.L)
  let Ccount := sameAmplitudeCellCountConstant p (d.N k) δ₀ d.L (d.K k) K θ
  let Cband := amplitudeBandConstant Dsignal p.κ Uclass Uhidden E₀ (A*d.N k ^ base) mhidden
  let err := τ+4*δ₀*d.L+d₁*(pad+loss)
  let exponent := (1-d₁)/2
  let ratio := (2 : ℝ)^(-exponent)
  have hexponent : 0 < exponent := by dsimp [exponent]; linarith
  have hratio := amplitude_decay_ratio_lt_one hexponent
  have hCcount : 0 ≤ Ccount := by
    dsimp [Ccount, sameAmplitudeCellCountConstant, originalCoarseCellVolumeFactor,
      originalCoarseCellRadius]
    positivity
  have hCband : 0 ≤ Cband := hκ.le.trans (le_max_left _ _)
  have hcoefficient : 0 ≤ Ccount*Cband := mul_nonneg hCcount hCband
  have hbucket : ∀ n, MeasurableSet (bucket n) :=
    measurableSet_amplitudeBucketSet Q parts hparts amplitude _
  have hmenu {n : ℕ} {b : Fin p.C} (hb : b ∈ menu n) :
      b ∈ Q ∧ amplitudeIndex (amplitude b) (delta (d.N k) (p.r j)) = n :=
    Finset.mem_filter.mp hb
  have hpositive (n : ℕ) (b : Fin p.C) (hb : currentAt n (parts b) ≠ 0) :
      current (parts b) ≠ 0 := by
    intro hz
    apply hb
    apply le_antisymm
    · exact (Measure.restrict_le_self (μ := current) (s := bucket n) (parts b)).trans_eq hz
    · exact bot_le
  have hcoverAt (n : ℕ) : ∀ᵐ z ∂currentAt n, ∃ b ∈ menu n, z ∈ parts b := by
    filter_upwards [ae_restrict_mem (hbucket n)] with z hz
    obtain ⟨b, hb, hzb⟩ := mem_iUnion₂.mp hz
    exact ⟨b, hb, hzb⟩
  have hmass (n : ℕ) : current (bucket n) ≤ V*ENNReal.ofReal
      ((Ccount*Cband*d.N k ^ (err-exponent*a))*ratio^n) := by
    have hwindowAt : ∀ b ∈ menu n, currentAt n (parts b) ≠ 0 → ∀ z ∈ events b,
        |d.B k (p.world parent)*point z.1 z.2 3-center (basePoint z)| ≤
          delta (d.N k) (p.r j)*d.N k ^ amplitudeExponent (d.N k) base n := by
      intro b hb hpos z hz
      have hw := hwindow b (hmenu hb).1 (hpositive n b hpos) z hz
      have hn := amplitude_bucket_window (amplitude := amplitude b) hN hδ hCwindow hwindowBudget
      rw [(hmenu hb).2] at hn
      exact hw.trans hn
    have hslabAt : a < amplitudeExponent (d.N k) base n → ∀ b ∈ menu n,
        currentAt n (parts b) ≠ 0 → ∀ᵐ z ∂(currentAt n).restrict (parts b),
          quarterNativePoint p b (hp.chart b).1 (zero_lt_one.trans_le hp.one_le_slack)
            (core.center b) (core.radius b) z ∈
              regularCoreBand (core.graph b) (unitNativeTest p b 1 signal)
                (core.center b) (core.radius b) (core.sign b) (core.coordinate b) offset
                (E₀*delta (d.N k) (p.r (p.lev b))) mhidden Uhidden
                (delta (d.N k) (p.r (p.lev b))*
                  d.N k ^ amplitudeExponent (d.N k) base n/(A*d.N k ^ base)) := by
      intro hbig b hb hpos
      have hindex : amplitudeIndex (amplitude b) (delta (d.N k) (p.r j)) ≠ 0 := by
        intro hz
        have hnzero : n = 0 := (hmenu hb).2.symm.trans hz
        subst n
        have : a < base := by
          simpa only [amplitudeExponent, Nat.cast_zero, zero_mul, add_zero] using hbig
        exact this.not_ge hbaseSmall
      have hcut := amplitude_bucket_cutoff (base := base) (amplitude := amplitude b) hN hδ hA hindex
      rw [(hmenu hb).2] at hcut
      have hsrc := ae_mono (Measure.restrict_mono_measure
        (Measure.restrict_le_self (μ := current) (s := bucket n)) (parts b))
          (hslab b (hmenu hb).1 (hpositive n b hpos))
      filter_upwards [hsrc] with z hz
      refine ⟨hz.1, hz.2.1, ?_, hz.2.2.2⟩
      have hh := hcut.trans hz.2.2.1
      simpa only [hlevel b (hmenu hb).1] using hh
    have hh := same_amplitude_cell_cap hd hp (γ := amplitudeExponent (d.N k) base n)
      hd₁ hd₁1.le hτ hlinear parent j hj hrjL hq hqL hloss hpad
      (amplitudeExponent_nonneg hN hbase n) hround D hD hclock code hK hθ hω
      old (currentAt n) hold (Measure.restrict_le_self.trans hcurrent)
      (ae_restrict_of_ae hcell) hpure test signal htest Dsignal hDsignal hsignal hUclass
      (ae_restrict_of_ae hfit) (menu n) parts events
      (fun b hb => hparts b (hmenu hb).1) (fun b hb => hpartsSub b (hmenu hb).1) (hcoverAt n)
      (fun b hb => hlevel b (hmenu hb).1) (fun b hb => hworld b (hmenu hb).1)
      (fun b hb => hevents b (hmenu hb).1) (fun b hb => hsub b (hmenu hb).1)
      (fun b hb hpos => hfloor b (hmenu hb).1 (hpositive n b hpos))
      (fun b hb => (Measure.restrict_le_self (μ := current) (s := bucket n) (parts b)).trans
        (hlight b (hmenu hb).1))
      center hcenter hwindowAt core
      (fun b hb hpos => hgraph b (hmenu hb).1 (hpositive n b hpos))
      (fun b hb hpos => hradius b (hmenu hb).1 (hpositive n b hpos))
      (fun b hb hpos => hsign b (hmenu hb).1 (hpositive n b hpos))
      (fun b hb hpos => hsafe b (hmenu hb).1 (hpositive n b hpos))
      E₀ mhidden Uhidden (A*d.N k ^ base) offset hE hm hU (by positivity) hslabAt
    change current.restrict (bucket n) univ ≤ _ at hh
    rw [Measure.restrict_apply_univ] at hh
    apply hh.trans
    apply mul_le_mul' le_rfl
    apply ENNReal.ofReal_le_ofReal
    have hpw := amplitude_decay_power_le hN hbase hexponent.le err a n
    have hm' := mul_le_mul_of_nonneg_left hpw hcoefficient
    have hexp : τ+4*δ₀*d.L+d₁*(pad+loss)-(1-d₁)*a/2-
        (1-d₁)*amplitudeExponent (d.N k) base n/2 =
          err-exponent*a-exponent*amplitudeExponent (d.N k) base n := by
      dsimp [err, exponent]
      ring
    rw [hexp]
    simpa only [ratio, mul_assoc] using hm'
  have hcoverBuckets := amplitudeBucketSet_cover current Q parts amplitude
    (delta (d.N k) (p.r j)) hcover
  have hs := mass_of_weighted_geometric_buckets current bucket hcoverBuckets V
    (mul_nonneg hcoefficient (Real.rpow_nonneg hN0.le _)) hratio.1 hratio.2 hmass
  have hexp : τ+4*δ₀*d.L+d₁*(pad+loss)-(1-d₁)*a/2 = err-exponent*a := by
    dsimp [err, exponent]
    ring
  change current univ ≤ V*ENNReal.ofReal
    ((Ccount*Cband*d.N k ^ (τ+4*δ₀*d.L+d₁*(pad+loss)-(1-d₁)*a/2))/(1-ratio))
  rw [hexp]
  exact hs

end

end Submission.Obl.k4_profile_adapted_degree_reduction.OriginalAmplitude
