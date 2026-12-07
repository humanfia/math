import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.ClassCellCap
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.AmplitudeBuckets

/-! Actual original class-cell cap summed over all native gradient amplitudes.
The bucket, its packet menu, the zero-gradient exception and the geometric
sum are manufactured internally from the preclass amplitudes. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
open MeasureTheory Set Metric MvPolynomial
open scoped ENNReal
open Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing
open Submission.Obl.k4_uncapped_native_capping.UWE (coarseDepthGrid)
open Submission.Lib.K4ScalarCoreTools.Finalization (interceptCenter)
set_option autoImplicit false
noncomputable section

theorem actual_all_amplitude_class_cell_cap {d : ProblemData} {S η : ℝ}
    (hd : d.Valid S η) {k m Mp Dp : ℕ} {p : OriginalPath (d.W k)}
    {κ₁ δ₀ σp : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f
      κ₁ m s δ₀ Mp Dp σp)
    {a : AtlasData p} {Ξ α e ρgain d₁ τ : ℝ} {Mf Df : ℕ}
    {H : Fin (d.W k) → Set Incidence}
    (ha : a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) m s Ξ Mf Df 2 α e H)
    (hlight : a.multiLevelLight (d.N k) d.L ρgain Ξ d₁ τ α e (d.ν k) H)
    (hd₁ : 0 ≤ d₁) (hd₁1 : d₁ < 1) (hτ : 0 ≤ τ)
    (hlinear : ∀ r, 0 ≤ r → r ≤ d.L → |d.f r - d.f 0 - d₁ * r| ≤ δ₀ * d.L)
    (v : Fin a.n) (j : ℕ) (hj : j < m) (hdeep : a.level ≤ j) (hrjL : p.r j ≤ d.L)
    {ag width Uclass loss pad : ℝ} (classCode : ℤ)
    (hgain : Ξ ≤ ag) (hag : ag ≤ 1 / 8) (hroom : p.r j + 2 * ag * d.L ≤ d.L)
    (hwidth : 0 < width) (hwidth1 : width ≤ 1)
    (hdepth : p.r a.level ≤ p.r j + ag * d.L)
    (hrclass : 0 ≤ p.r j + ag * d.L) (hrclassL : p.r j + ag * d.L ≤ d.L)
    (hUclass : d.N k ^ α ≤ Uclass) (hUlight : Uclass ≤ d.N k ^ (ρgain * Ξ * d.L + τ))
    (hprecision : d.N k ^ α * delta (d.N k) (p.r a.level + e *
      (Real.log ((2 : ℝ) ^ p.T a.level) / Real.log (d.N k))) + width / 2 ≤
        Uclass * delta (d.N k) (p.r j + ag * d.L))
    (hloss : 0 < loss) (hpad : 0 ≤ pad) (hround : 2 ≤ d.N k ^ pad)
    (D : ℕ) (hD : 1 ≤ D)
    (hclock : (D : ℝ) * ((2 : ℝ) ^ p.T j)⁻¹ = originalClockLength p (a.original v))
    (cellCode : Fin 3 → ℤ) {K θ : ℝ} (hK : 0 ≤ K) (hθ : 0 < θ)
    (hω : 0 < d.ω k (p.world (a.original v)))
    (old current : Measure Incidence)
    (hold : old ≤ ENNReal.ofReal (d.ω k (p.world (a.original v))) •
      d.incidenceMeasure k (p.world (a.original v)))
    (hcurrent : current ≤ old)
    (hclass : ∀ᵐ z ∂current, z ∈ a.counted v ∧ a.interceptCode v width z.1 = classCode)
    (hH : ∀ᵐ z ∂current, z ∈ H (p.world (a.original v)))
    (hcell : ∀ᵐ z ∂current, z ∈ originalCoarseCellEvent p (a.original v) D cellCode K)
    (hpure : ∀ r ∈ coarseDepthGrid d.L loss, ∀ᵐ z ∂old,
      d.g k (p.world (a.original v)) r
        (observation (d.B k (p.world (a.original v))) (delta (d.N k) r) z) ≤
          ENNReal.ofReal (d.N k ^ (-d.f r + τ)))
    (Q : Finset (Fin p.C)) (parts : Fin p.C → Set Incidence)
    (hparts : ∀ b ∈ Q, MeasurableSet (parts b))
    (hpartsSub : ∀ b ∈ Q, parts b ⊆ p.counted b)
    (hcover : ∀ᵐ z ∂current, ∃ b ∈ Q, z ∈ parts b)
    (hlevel : ∀ b ∈ Q, p.lev b = j)
    (hworld : ∀ b ∈ Q, p.world b = p.world (a.original v))
    (events : Fin p.C → Set Incidence)
    (hevents : ∀ b ∈ Q, MeasurableSet (events b))
    (hsub : ∀ b ∈ Q, events b ⊆ p.counted b)
    (hfloor : ∀ b ∈ Q, current (parts b) ≠ 0 →
      ENNReal.ofReal θ * originalReference p (d.ω k) (d.ν k) b ≤ old (events b))
    (amplitude : Fin p.C → ℝ) (Cwindow base : ℝ)
    (hCwindow : 0 ≤ Cwindow) (hbase : 0 ≤ base) (hbaseSmall : base ≤ ρgain * Ξ * d.L)
    (hwindowBudget : 2 * Cwindow ≤ d.N k ^ base)
    (windowCenter : Base → ℝ) (hcenter : Measurable windowCenter)
    (hwindow : ∀ b ∈ Q, current (parts b) ≠ 0 → ∀ z ∈ events b,
      |d.B k (p.world (a.original v)) * point z.1 z.2 3 - windowCenter (basePoint z)| ≤
        Cwindow * delta (d.N k) (p.r j) *
          max 1 (amplitude b / delta (d.N k) (p.r j)))
    (core : OriginalCoreCatalog p)
    (hgraph : ∀ b ∈ Q, current (parts b) ≠ 0 → (core.graph b).totalDegree ≤ 2)
    (hradius : ∀ b ∈ Q, current (parts b) ≠ 0 → 0 < core.radius b ∧ core.radius b ≤ 1)
    (hsign : ∀ b ∈ Q, current (parts b) ≠ 0 → (core.sign b) ^ 2 = 1)
    (hsafe : ∀ b ∈ Q, current (parts b) ≠ 0 →
      DiscPosOn (core.graph b) (core.center b) (2 * core.radius b))
    (E₀ mhidden Uhidden A : ℝ) (hE : 0 ≤ E₀) (hm : 0 < mhidden)
    (hU : 0 ≤ Uhidden) (hA : 0 < A)
    (hslab : ∀ b ∈ Q, current (parts b) ≠ 0 →
      ∀ᵐ z ∂current.restrict (parts b),
        quarterNativePoint p b (hp.chart b).1 (zero_lt_one.trans_le hp.one_le_slack)
          (core.center b) (core.radius b) z ∈
            regularCoreBand (core.graph b) (unitNativeTest p b 1 (a.rulingResidual v))
              (core.center b) (core.radius b) (core.sign b) (core.coordinate b)
              (interceptCenter width classCode) (E₀ * delta (d.N k) (p.r (p.lev b)))
              mhidden Uhidden (amplitude b / A)) :
    current univ ≤
      classCubeScale (d.ω k (p.world (a.original v))) (((2 : ℝ) ^ p.T j)⁻¹) (d.N k)
        (d.f (p.r j + ag * d.L)) (τ + d₁ * loss + 4 * δ₀ * d.L) *
      ENNReal.ofReal
        ((sameAmplitudeCellCountConstant p (d.N k) δ₀ d.L (d.K k) K θ *
          classBandMassConstant p Uclass Uhidden E₀ (A * d.N k ^ base) mhidden *
            d.N k ^ (τ + 4 * δ₀ * d.L + d₁ * (pad + loss) -
              (1 - d₁) * (ρgain * Ξ * d.L) / 2)) /
                (1 - (2 : ℝ) ^ (-((1 - d₁) / 2)))) := by
  classical
  have hN : 1 < d.N k := lt_of_lt_of_le (by norm_num) (hd.1 k)
  have hN0 : 0 < d.N k := zero_lt_one.trans hN
  have hδ : 0 < delta (d.N k) (p.r j) := Submission.Lib.K4XInterface.gδ_pos _ _
  have hκ : 0 < p.κ := zero_lt_one.trans_le hp.one_le_slack
  let bucket := amplitudeBucketSet Q parts amplitude (delta (d.N k) (p.r j))
  let menu := amplitudePacketMenu Q amplitude (delta (d.N k) (p.r j))
  let currentAt := fun n => current.restrict (bucket n)
  let V := classCubeScale (d.ω k (p.world (a.original v))) (((2 : ℝ) ^ p.T j)⁻¹) (d.N k)
    (d.f (p.r j + ag * d.L)) (τ + d₁ * loss + 4 * δ₀ * d.L)
  let Ccount := sameAmplitudeCellCountConstant p (d.N k) δ₀ d.L (d.K k) K θ
  let Cband := classBandMassConstant p Uclass Uhidden E₀ (A * d.N k ^ base) mhidden
  let err := τ + 4 * δ₀ * d.L + d₁ * (pad + loss)
  let exponent := (1 - d₁) / 2
  let gain := ρgain * Ξ * d.L
  let ratio := (2 : ℝ) ^ (-exponent)
  have hexponent : 0 < exponent := by dsimp [exponent]; linarith
  have hratio := amplitude_decay_ratio_lt_one hexponent
  have hCcount : 0 ≤ Ccount := by
    dsimp [Ccount, sameAmplitudeCellCountConstant, originalCoarseCellVolumeFactor,
      originalCoarseCellRadius]
    positivity
  have hCband : 0 ≤ Cband := hκ.le.trans (le_max_left _ _)
  have hcoefficient : 0 ≤ Ccount * Cband := mul_nonneg hCcount hCband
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
  have hmass (n : ℕ) : current (bucket n) ≤ V * ENNReal.ofReal
      ((Ccount * Cband * d.N k ^ (err - exponent * gain)) * ratio ^ n) := by
    have hwindowAt : ∀ b ∈ menu n, currentAt n (parts b) ≠ 0 → ∀ z ∈ events b,
        |d.B k (p.world (a.original v)) * point z.1 z.2 3 - windowCenter (basePoint z)| ≤
          delta (d.N k) (p.r j) * d.N k ^ amplitudeExponent (d.N k) base n := by
      intro b hb hpos z hz
      have hw := hwindow b (hmenu hb).1 (hpositive n b hpos) z hz
      have hn := amplitude_bucket_window (amplitude := amplitude b) hN hδ hCwindow hwindowBudget
      rw [(hmenu hb).2] at hn
      exact hw.trans hn
    have hslabAt : gain < amplitudeExponent (d.N k) base n → ∀ b ∈ menu n,
        currentAt n (parts b) ≠ 0 → ∀ᵐ z ∂(currentAt n).restrict (parts b),
          quarterNativePoint p b (hp.chart b).1 (zero_lt_one.trans_le hp.one_le_slack)
            (core.center b) (core.radius b) z ∈
              regularCoreBand (core.graph b) (unitNativeTest p b 1 (a.rulingResidual v))
                (core.center b) (core.radius b) (core.sign b) (core.coordinate b)
                (interceptCenter width classCode) (E₀ * delta (d.N k) (p.r (p.lev b)))
                mhidden Uhidden (delta (d.N k) (p.r (p.lev b)) *
                  d.N k ^ amplitudeExponent (d.N k) base n / (A * d.N k ^ base)) := by
      intro hbig b hb hpos
      have hindex : amplitudeIndex (amplitude b) (delta (d.N k) (p.r j)) ≠ 0 := by
        intro hz
        have hnzero : n = 0 := (hmenu hb).2.symm.trans hz
        subst n
        have : gain < base := by simpa only [amplitudeExponent, Nat.cast_zero, zero_mul, add_zero] using hbig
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
    have hh := actual_same_amplitude_class_cell_cap hd hp ha hlight hd₁ hd₁1.le hτ hlinear
      v j hj hdeep hrjL (γ := amplitudeExponent (d.N k) base n) classCode hgain hag hroom
      hwidth hwidth1 hdepth hrclass hrclassL hUclass hUlight hprecision hloss hpad
      (amplitudeExponent_nonneg hN hbase n) hround D hD hclock cellCode hK hθ hω
      old (currentAt n) hold (Measure.restrict_le_self.trans hcurrent)
      (ae_restrict_of_ae hclass) (ae_restrict_of_ae hH) (ae_restrict_of_ae hcell) hpure
      (menu n) parts (fun b hb => hparts b (hmenu hb).1)
      (fun b hb => hpartsSub b (hmenu hb).1) (hcoverAt n)
      (fun b hb => hlevel b (hmenu hb).1) (fun b hb => hworld b (hmenu hb).1)
      events (fun b hb => hevents b (hmenu hb).1) (fun b hb => hsub b (hmenu hb).1)
      (fun b hb hpos => hfloor b (hmenu hb).1 (hpositive n b hpos)) windowCenter hcenter hwindowAt
      core (fun b hb hpos => hgraph b (hmenu hb).1 (hpositive n b hpos))
      (fun b hb hpos => hradius b (hmenu hb).1 (hpositive n b hpos))
      (fun b hb hpos => hsign b (hmenu hb).1 (hpositive n b hpos))
      (fun b hb hpos => hsafe b (hmenu hb).1 (hpositive n b hpos))
      E₀ mhidden Uhidden (A * d.N k ^ base) hE hm hU (by positivity) hslabAt
    change current.restrict (bucket n) univ ≤ _ at hh
    rw [Measure.restrict_apply_univ] at hh
    apply hh.trans
    apply mul_le_mul' le_rfl
    apply ENNReal.ofReal_le_ofReal
    have hp := amplitude_decay_power_le hN hbase hexponent.le err gain n
    have hm := mul_le_mul_of_nonneg_left hp hcoefficient
    have hexp : τ + 4 * δ₀ * d.L + d₁ * (pad + loss) -
        (1 - d₁) * (ρgain * Ξ * d.L) / 2 - (1 - d₁) * amplitudeExponent (d.N k) base n / 2 =
          err - exponent * gain - exponent * amplitudeExponent (d.N k) base n := by
      dsimp [err, exponent, gain]
      ring
    rw [hexp]
    simpa only [ratio, mul_assoc] using hm
  have hcoverBuckets := amplitudeBucketSet_cover current Q parts amplitude (delta (d.N k) (p.r j)) hcover
  have hs := Narrow.mass_of_weighted_geometric_buckets current bucket hcoverBuckets V
    (mul_nonneg hcoefficient (Real.rpow_nonneg hN0.le _)) hratio.1 hratio.2 hmass
  have hexp : τ + 4 * δ₀ * d.L + d₁ * (pad + loss) -
      (1 - d₁) * (ρgain * Ξ * d.L) / 2 = err - exponent * gain := by
    dsimp [err, exponent, gain]
    ring
  change current univ ≤ V * ENNReal.ofReal
    ((Ccount * Cband * d.N k ^ (τ + 4 * δ₀ * d.L + d₁ * (pad + loss) -
      (1 - d₁) * (ρgain * Ξ * d.L) / 2)) / (1 - ratio))
  rw [hexp]
  exact hs

end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
