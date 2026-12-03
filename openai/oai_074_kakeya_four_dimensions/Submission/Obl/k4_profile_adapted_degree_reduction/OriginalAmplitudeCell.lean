import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.ClassCellCap
import Submission.Obl.k4_profile_adapted_degree_reduction.PolynomialCoreBand

/-! Original-packet amplitude estimates independent of the degree of the input atlas.
The quadratic used for the density bound and the arbitrary-degree polynomial used
for the sheet signal can differ. Full original references appear in both the floor and lightness inputs. -/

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

def amplitudeBandConstant (D : ℕ) (κ Uclass Uhidden E₀ A mhidden : ℝ) : ℝ :=
  max κ (16*(1+Uclass^2)*polynomialSlabConstant D κ Uhidden E₀ A mhidden)

/-- A fixed coarse depth grid controls the base projection of any physical quadratic
band at its actual finer query. No atlas degree hypothesis enters this assertion. -/
theorem quadratic_grid_base_cap {d : ProblemData} {S η : ℝ} (hd : d.Valid S η)
    (k : ℕ) (w : Fin (d.W k)) {query loss d₁ δ₀ τ U : ℝ}
    (hq : 0 ≤ query) (hqL : query ≤ d.L) (hloss : 0 < loss) (hd₁ : 0 ≤ d₁)
    (hU : 0 < U)
    (hlinear : ∀ t, 0 ≤ t → t ≤ d.L → |d.f t-d.f 0-d₁*t| ≤ δ₀*d.L)
    (μ : Measure Incidence)
    (hμ : μ ≤ ENNReal.ofReal (d.ω k w) • d.incidenceMeasure k w)
    (T : Poly) (hT : T.totalDegree ≤ 2)
    (hfit : ∀ᵐ z ∂μ, |eval (point z.1 z.2) T| ≤ U*delta (d.N k) query ∧
      d.B k w/U ≤ |eval (point z.1 z.2) (pderiv (3 : Fin 4) T)|)
    (hpure : ∀ t ∈ coarseDepthGrid d.L loss, ∀ᵐ z ∂μ,
      d.g k w t (observation (d.B k w) (delta (d.N k) t) z) ≤
        ENNReal.ofReal (d.N k ^ (-d.f t+τ))) :
    μ.map basePoint ≤ ((ENNReal.ofReal (d.ω k w)*
      ENNReal.ofReal (d.N k ^ (-d.f query+τ+d₁*loss+2*δ₀*d.L)))*
        ENNReal.ofReal (16*(1+U^2))) • volume := by
  have hN : 1 ≤ d.N k := (by norm_num : (1 : ℝ) ≤ 2).trans (hd.1 k)
  obtain ⟨t, ht, htq, hgap⟩ :=
    Submission.Obl.k4_uncapped_native_capping.UWE.exists_coarseDepthGrid hloss hq hqL
  have ht0 := (Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid_bounds
    hd.2.2.2.1.le hloss ht).1
  have hfit' : ∀ᵐ z ∂μ, |eval (point z.1 z.2) T| ≤ U*delta (d.N k) t ∧
      d.B k w/U ≤ |eval (point z.1 z.2) (pderiv (3 : Fin 4) T)| := by
    filter_upwards [hfit] with z hz
    exact ⟨hz.1.trans (mul_le_mul_of_nonneg_left
      (Submission.Obl.k4_clean_cover_graph_atlas.delta_antitone hN htq) hU.le),hz.2⟩
  have hcap := actual_original_quadratic_band_base_cap hd k w ht0 (htq.trans hqL) τ μ hμ
    T hT hU hfit' (hpure t ht)
  have hdiff := profile_increment_le hlinear ht0 (htq.trans hqL) hq hqL
  have hpow : d.N k ^ (-d.f t+τ) ≤ d.N k ^ (-d.f query+τ+d₁*loss+2*δ₀*d.L) := by
    apply Real.rpow_le_rpow_of_exponent_le hN
    nlinarith [mul_le_mul_of_nonneg_left hgap.le hd₁]
  apply hcap.trans
  gcongr

/-- A candidate exclusion bound measured against the full original prior becomes a
bound at the finer query by the original isotropic profile estimate. -/
theorem light_reference_profile_cap {W m Mp Dp : ℕ} {p : OriginalPath W}
    {N L κ₁ δ₀ σ : ℝ} {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 N L ω ν E B f κ₁ m s δ₀ Mp Dp σ)
    (hN : 1 ≤ N) {d₁ ag a τ : ℝ}
    (hlinear : ∀ t, 0 ≤ t → t ≤ L → |f t-f 0-d₁*t| ≤ δ₀*L)
    (b : Fin p.C) (hrjL : p.r (p.lev b) ≤ L)
    (hq : 0 ≤ p.r (p.lev b)+ag*L) (hqL : p.r (p.lev b)+ag*L ≤ L)
    (mass : ENNReal)
    (hlight : mass ≤ ENNReal.ofReal (N ^ (-d₁*ag*L-a-τ))*originalReference p ω ν b) :
    mass ≤ ENNReal.ofReal (ω (p.world b))*ENNReal.ofReal
      (p.κ*(originalClockLength p b)^3*N ^ (-f (p.r (p.lev b)+ag*L)-a-τ+4*δ₀*L)) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hκ : 0 < p.κ := zero_lt_one.trans_le hp.one_le_slack
  have hqj : 0 < originalClockLength p b := originalClockLength_pos p b
  have hj := (hp.level_bounds (p.lev b) (hp.label_level b)).2.1.le
  have hdiff := profile_increment_le hlinear hj hrjL hq hqL
  have hpower : N ^ (-d₁*ag*L-a-τ)*N ^ (-f (p.r (p.lev b))+2*δ₀*L) ≤
      N ^ (-f (p.r (p.lev b)+ag*L)-a-τ+4*δ₀*L) := by
    rw [← Real.rpow_add hN0]
    apply Real.rpow_le_rpow_of_exponent_le hN
    nlinarith
  calc
    mass ≤ ENNReal.ofReal (N ^ (-d₁*ag*L-a-τ))*originalReference p ω ν b := hlight
    _ ≤ ENNReal.ofReal (N ^ (-d₁*ag*L-a-τ))*(ENNReal.ofReal (ω (p.world b))*
      ENNReal.ofReal (p.κ*N ^ (-f (p.r (p.lev b))+2*δ₀*L)*(originalClockLength p b)^3)) :=
        mul_le_mul' le_rfl (original_reference_isotropic_upper hp hN b)
    _ = ENNReal.ofReal (ω (p.world b))*ENNReal.ofReal
      (p.κ*(originalClockLength p b)^3*
        (N ^ (-d₁*ag*L-a-τ)*N ^ (-f (p.r (p.lev b))+2*δ₀*L))) := by
      rw [show p.κ*(originalClockLength p b)^3*
        (N ^ (-d₁*ag*L-a-τ)*N ^ (-f (p.r (p.lev b))+2*δ₀*L)) =
          N ^ (-d₁*ag*L-a-τ)*(p.κ*N ^ (-f (p.r (p.lev b))+2*δ₀*L)*
            (originalClockLength p b)^3) by ring,
        ENNReal.ofReal_mul (Real.rpow_nonneg hN0.le _)]
      ac_rfl
    _ ≤ _ := mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hpower (by positivity)))

/-- Same-amplitude mass decay for a current original source. The quadratic `test`
controls its fine-query density, while the arbitrary-degree `signal` controls variation on the original
safe cores. The reference floors concern preclass events, and the lightness bound
concerns the current parts, so no floor on a selected window is assumed. -/
theorem same_amplitude_cell_cap {d : ProblemData} {S η : ℝ} (hd : d.Valid S η)
    {k m Mp Dp : ℕ} {p : OriginalPath (d.W k)} {κ₁ δ₀ σ : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f
      κ₁ m s δ₀ Mp Dp σ)
    {d₁ τ ag a loss pad γ Uclass : ℝ}
    (hd₁ : 0 ≤ d₁) (hd₁1 : d₁ ≤ 1) (hτ : 0 ≤ τ)
    (hlinear : ∀ t, 0 ≤ t → t ≤ d.L → |d.f t-d.f 0-d₁*t| ≤ δ₀*d.L)
    (parent : Fin p.C) (j : ℕ) (hj : j < m) (hrjL : p.r j ≤ d.L)
    (hq : 0 ≤ p.r j+ag*d.L) (hqL : p.r j+ag*d.L ≤ d.L)
    (hloss : 0 < loss) (hpad : 0 ≤ pad) (hγ : 0 ≤ γ) (hround : 2 ≤ d.N k ^ pad)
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
    (center : Base → ℝ) (hcenter : Measurable center)
    (hwindow : ∀ b ∈ Q, current (parts b) ≠ 0 → ∀ z ∈ events b,
      |d.B k (p.world parent)*point z.1 z.2 3-center (basePoint z)| ≤
        delta (d.N k) (p.r j)*d.N k ^ γ)
    (core : OriginalCoreCatalog p)
    (hgraph : ∀ b ∈ Q, current (parts b) ≠ 0 → (core.graph b).totalDegree ≤ 2)
    (hradius : ∀ b ∈ Q, current (parts b) ≠ 0 → 0 < core.radius b ∧ core.radius b ≤ 1)
    (hsign : ∀ b ∈ Q, current (parts b) ≠ 0 → (core.sign b)^2 = 1)
    (hsafe : ∀ b ∈ Q, current (parts b) ≠ 0 →
      DiscPosOn (core.graph b) (core.center b) (2*core.radius b))
    (E₀ mhidden Uhidden A offset : ℝ) (hE : 0 ≤ E₀) (hm : 0 < mhidden)
    (hU : 0 ≤ Uhidden) (hA : 0 < A)
    (hslab : a < γ → ∀ b ∈ Q, current (parts b) ≠ 0 →
      ∀ᵐ z ∂current.restrict (parts b),
        quarterNativePoint p b (hp.chart b).1 (zero_lt_one.trans_le hp.one_le_slack)
          (core.center b) (core.radius b) z ∈
            regularCoreBand (core.graph b) (unitNativeTest p b 1 signal)
              (core.center b) (core.radius b) (core.sign b) (core.coordinate b) offset
              (E₀*delta (d.N k) (p.r (p.lev b))) mhidden Uhidden
              (delta (d.N k) (p.r (p.lev b))*d.N k ^ γ/A)) :
    current univ ≤
      classCubeScale (d.ω k (p.world parent)) (((2 : ℝ)^p.T j)⁻¹) (d.N k)
        (d.f (p.r j+ag*d.L)) (τ+d₁*loss+4*δ₀*d.L)*
      ENNReal.ofReal
        (sameAmplitudeCellCountConstant p (d.N k) δ₀ d.L (d.K k) K θ*
          amplitudeBandConstant Dsignal p.κ Uclass Uhidden E₀ A mhidden*
            d.N k ^ (τ+4*δ₀*d.L+d₁*(pad+loss)-(1-d₁)*a/2-(1-d₁)*γ/2)) := by
  classical
  have hN : 1 ≤ d.N k := (by norm_num : (1 : ℝ) ≤ 2).trans (hd.1 k)
  have hN0 : 0 < d.N k := zero_lt_one.trans_le hN
  have hκ : 0 < p.κ := zero_lt_one.trans_le hp.one_le_slack
  let active := Q.filter (fun b => current (parts b) ≠ 0)
  let qj : ℝ := ((2 : ℝ)^p.T j)⁻¹
  let query := p.r j+ag*d.L
  let V := classCubeScale (d.ω k (p.world parent)) qj (d.N k) (d.f query)
    (τ+d₁*loss+4*δ₀*d.L)
  let C := amplitudeBandConstant Dsignal p.κ Uclass Uhidden E₀ A mhidden
  let Ccount := sameAmplitudeCellCountConstant p (d.N k) δ₀ d.L (d.K k) K θ
  have hqj : 0 < qj := by dsimp [qj]; positivity
  have hactive {b : Fin p.C} (hb : b ∈ active) : b ∈ Q ∧ current (parts b) ≠ 0 :=
    Finset.mem_filter.mp hb
  have hcount : (active.card : ℝ) ≤ Ccount*
      d.N k ^ (d₁*γ+(τ+4*δ₀*d.L+d₁*(pad+loss))) := by
    convert actual_original_uniform_amplitude_band_count hd k (p.world parent) hp hd₁ hlinear
      parent j hj hrjL D hD hclock code hK hγ hpad hloss hround τ old hold active events
      (fun b hb => hlevel b (hactive hb).1) (fun b hb => hworld b (hactive hb).1)
      (fun b hb => hevents b (hactive hb).1) (fun b hb => hsub b (hactive hb).1)
      (fun b hb => actual_cell_packet_anchor hp parent b D code K current hcell
        (fun hz => (hactive hb).2 (measure_mono_null (hpartsSub b (hactive hb).1) hz)))
      hθ hω (fun b hb => hfloor b (hactive hb).1 (hactive hb).2) center hcenter
      (fun b hb => hwindow b (hactive hb).1 (hactive hb).2)
      (fun t ht => ae_restrict_of_ae (hpure t ht)) using 1 <;> congr 2 <;> ring
  have hfine := quadratic_grid_base_cap hd k (p.world parent) hq hqL hloss hd₁ hUclass
    hlinear current (hcurrent.trans hold) test htest hfit
    (fun t ht => ae_mono hcurrent (hpure t ht))
  have hCκ : p.κ ≤ C := le_max_left _ _
  have hCslab : 16*(1+Uclass^2)*polynomialSlabConstant Dsignal p.κ Uhidden E₀ A mhidden ≤ C :=
    le_max_right _ _
  have hC0 : 0 ≤ C := hκ.le.trans hCκ
  have herr : 4*δ₀*d.L-τ ≤ τ+d₁*loss+4*δ₀*d.L := by
    nlinarith [mul_nonneg hd₁ hloss.le]
  have hmasssum := mass_le_sum_positive_parts current parts Q hcover
  have light_band (b : Fin p.C) (hb : b ∈ active) :
      current (parts b) ≤ V*ENNReal.ofReal (C*d.N k ^ (-a)) := by
    have hbQ := (hactive hb).1
    have hl := hlevel b hbQ
    have hw := hworld b hbQ
    have hh := light_reference_profile_cap hp hN hlinear b (by simpa only [hl] using hrjL)
      (by simpa only [hl] using hq) (by simpa only [hl] using hqL) _ (hlight b hbQ)
    simp only [hw,hl,originalClockLength] at hh
    have hn := classCubeScale_light_bound hN hqj.le hκ.le hCκ
      (d.ω k (p.world parent)) (d.f query) a (4*δ₀*d.L-τ)
      (τ+d₁*loss+4*δ₀*d.L) herr
    apply hh.trans
    dsimp [qj,query,V] at hn ⊢
    convert hn using 1 <;> congr 2 <;> ring
  have light_mass : current univ ≤ (active.card : ENNReal)*V*ENNReal.ofReal (C*d.N k ^ (-a)) := by
    have hh := hmasssum.trans (Finset.sum_le_sum light_band)
    simpa only [Finset.sum_const,nsmul_eq_mul,mul_assoc] using hh
  have slab_mass (hbig : a < γ) :
      current univ ≤ (active.card : ENNReal)*V*ENNReal.ofReal (C*d.N k ^ (-γ)) := by
    have band (b : Fin p.C) (hb : b ∈ active) :
        current (parts b) ≤ V*ENNReal.ofReal (C*d.N k ^ (-γ)) := by
      have hbQ := (hactive hb).1
      have hbpos := (hactive hb).2
      have hl := hlevel b hbQ
      have hcap : (current.restrict (parts b)).map basePoint ≤ _ :=
        (Measure.map_mono Measure.restrict_le_self
          Submission.Obl.k4_clean_cover_graph_atlas.measurable_obsBase).trans hfine
      have hs := original_core_band_power_cap hp hN b (current.restrict (parts b)) _ hcap
        Dsignal hDsignal (core.graph b) (unitNativeTest p b 1 signal) (hgraph b hbQ hbpos)
        ((unitNativeTest_degree _ _ _ _).trans hsignal) (core.center b)
        (hradius b hbQ hbpos).1 (hradius b hbQ hbpos).2 (hsign b hbQ hbpos)
        (hsafe b hbQ hbpos) (core.coordinate b) offset E₀ mhidden Uhidden A γ hE hm hU hA
        (hslab hbig b hbQ hbpos)
      rw [Measure.restrict_apply_univ] at hs
      simp only [originalClockLength,hl] at hs
      have hn := classCubeScale_slab_bound hN0 hqj.le (d.ω k (p.world parent))
        (d.f query) (τ+d₁*loss+2*δ₀*d.L) (2*δ₀*d.L) (16*(1+Uclass^2))
        (polynomialSlabConstant Dsignal p.κ Uhidden E₀ A mhidden) γ (by positivity)
      have he : (τ+d₁*loss+2*δ₀*d.L)+2*δ₀*d.L = τ+d₁*loss+4*δ₀*d.L := by ring
      rw [he] at hn
      dsimp [qj,query] at hn
      have he' : -d.f (p.r j+ag*d.L)+τ+d₁*loss+2*δ₀*d.L =
          -d.f (p.r j+ag*d.L)+(τ+d₁*loss+2*δ₀*d.L) := by ring
      rw [he'] at hs
      apply hs.trans ((le_of_eq hn).trans ?_)
      exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hCslab (Real.rpow_nonneg hN0.le _)))
    have hh := hmasssum.trans (Finset.sum_le_sum band)
    simpa only [Finset.sum_const,nsmul_eq_mul,mul_assoc] using hh
  have hCcount0 : 0 ≤ Ccount := by
    dsimp [Ccount,sameAmplitudeCellCountConstant,originalCoarseCellVolumeFactor,originalCoarseCellRadius]
    positivity
  exact mass_decay_from_count_routes hN hd₁ hd₁1 hCcount0 hC0 (current univ) V
    active.card hcount light_mass slab_mass

end
end Submission.Obl.k4_profile_adapted_degree_reduction.OriginalAmplitude
