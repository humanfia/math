import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.ClassCellNumerics
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.ClassCoreSlab
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.LightClassMass
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.CurrentCellSupport
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.UniformBandCount
import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.DyadicWindowBalance

/-! Actual SAME-amplitude coarse-cell mass. The old marked source supplies
full-reference floors, the current law supplies actual touching anchors,
and the literal class supplies its finer base cap and direct lightness.
Only actual safe-graph and retained-partial geometry remains as input. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set Metric MvPolynomial
open scoped ENNReal
open Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing
open Submission.Obl.k4_uncapped_native_capping.UWE (coarseDepthGrid)
open Submission.Lib.K4ScalarCoreTools.Finalization (interceptCenter)

set_option autoImplicit false

noncomputable section

/-- Core geometry chosen on each original packet before its intercept
class is selected. A graph can be the original root or its affine center. -/
structure OriginalCoreCatalog {W : ℕ} (p : OriginalPath W) where
  graph : Fin p.C → Poly
  center : Fin p.C → Base
  radius : Fin p.C → ℝ
  sign : Fin p.C → ℝ
  coordinate : Fin p.C → Fin 3

def sameAmplitudeCellCountConstant {W : ℕ} (p : OriginalPath W)
    (N δ₀ L Kworld K θ : ℝ) : ℝ :=
  64 * p.κ ^ 2 * Kworld ^ 2 * originalCoarseCellVolumeFactor N δ₀ L p.κ K / θ

def classBandMassConstant {W : ℕ} (p : OriginalPath W)
    (Uclass Uhidden E₀ A mhidden : ℝ) : ℝ :=
  max p.κ (16 * (1 + Uclass ^ 2) * regularCoreSlabConstant p.κ Uhidden E₀ A mhidden)

theorem actual_same_amplitude_class_cell_cap {d : ProblemData} {S η : ℝ}
    (hd : d.Valid S η) {k m Mp Dp : ℕ} {p : OriginalPath (d.W k)}
    {κ₁ δ₀ σp : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f
      κ₁ m s δ₀ Mp Dp σp)
    {a : AtlasData p} {Ξ α e ρgain d₁ τ : ℝ} {Mf Df : ℕ}
    {H : Fin (d.W k) → Set Incidence}
    (ha : a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) m s Ξ Mf Df 2 α e H)
    (hlight : a.multiLevelLight (d.N k) d.L ρgain Ξ d₁ τ α e (d.ν k) H)
    (hd₁ : 0 ≤ d₁) (hd₁1 : d₁ ≤ 1) (hτ : 0 ≤ τ)
    (hlinear : ∀ r, 0 ≤ r → r ≤ d.L → |d.f r - d.f 0 - d₁ * r| ≤ δ₀ * d.L)
    (v : Fin a.n) (j : ℕ) (hj : j < m) (hdeep : a.level ≤ j) (hrjL : p.r j ≤ d.L)
    {ag width Uclass loss pad γ : ℝ} (classCode : ℤ)
    (hgain : Ξ ≤ ag) (hag : ag ≤ 1 / 8) (hroom : p.r j + 2 * ag * d.L ≤ d.L)
    (hwidth : 0 < width) (hwidth1 : width ≤ 1)
    (hdepth : p.r a.level ≤ p.r j + ag * d.L)
    (hrclass : 0 ≤ p.r j + ag * d.L) (hrclassL : p.r j + ag * d.L ≤ d.L)
    (hUclass : d.N k ^ α ≤ Uclass) (hUlight : Uclass ≤ d.N k ^ (ρgain * Ξ * d.L + τ))
    (hprecision : d.N k ^ α * delta (d.N k) (p.r a.level + e *
      (Real.log ((2 : ℝ) ^ p.T a.level) / Real.log (d.N k))) + width / 2 ≤
        Uclass * delta (d.N k) (p.r j + ag * d.L))
    (hloss : 0 < loss) (hpad : 0 ≤ pad) (hγ : 0 ≤ γ) (hround : 2 ≤ d.N k ^ pad)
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
    (windowCenter : Base → ℝ) (hcenter : Measurable windowCenter)
    (hwindow : ∀ b ∈ Q, current (parts b) ≠ 0 → ∀ z ∈ events b,
      |d.B k (p.world (a.original v)) * point z.1 z.2 3 - windowCenter (basePoint z)| ≤
        delta (d.N k) (p.r j) * d.N k ^ γ)
    (core : OriginalCoreCatalog p)
    (hgraph : ∀ b ∈ Q, current (parts b) ≠ 0 → (core.graph b).totalDegree ≤ 2)
    (hradius : ∀ b ∈ Q, current (parts b) ≠ 0 → 0 < core.radius b ∧ core.radius b ≤ 1)
    (hsign : ∀ b ∈ Q, current (parts b) ≠ 0 → (core.sign b) ^ 2 = 1)
    (hsafe : ∀ b ∈ Q, current (parts b) ≠ 0 →
      DiscPosOn (core.graph b) (core.center b) (2 * core.radius b))
    (E₀ mhidden Uhidden A : ℝ) (hE : 0 ≤ E₀) (hm : 0 < mhidden)
    (hU : 0 ≤ Uhidden) (hA : 0 < A)
    (hslab : ρgain * Ξ * d.L < γ → ∀ b ∈ Q, current (parts b) ≠ 0 →
      ∀ᵐ z ∂current.restrict (parts b),
        quarterNativePoint p b (hp.chart b).1 (zero_lt_one.trans_le hp.one_le_slack)
          (core.center b) (core.radius b) z ∈
            regularCoreBand (core.graph b) (unitNativeTest p b 1 (a.rulingResidual v))
              (core.center b) (core.radius b) (core.sign b) (core.coordinate b)
              (interceptCenter width classCode) (E₀ * delta (d.N k) (p.r (p.lev b)))
              mhidden Uhidden (delta (d.N k) (p.r (p.lev b)) * d.N k ^ γ / A)) :
    current univ ≤
      classCubeScale (d.ω k (p.world (a.original v))) (((2 : ℝ) ^ p.T j)⁻¹) (d.N k)
        (d.f (p.r j + ag * d.L)) (τ + d₁ * loss + 4 * δ₀ * d.L) *
      ENNReal.ofReal
        (sameAmplitudeCellCountConstant p (d.N k) δ₀ d.L (d.K k) K θ *
          classBandMassConstant p Uclass Uhidden E₀ A mhidden *
            d.N k ^ (τ + 4 * δ₀ * d.L + d₁ * (pad + loss) -
              (1 - d₁) * (ρgain * Ξ * d.L) / 2 - (1 - d₁) * γ / 2)) := by
  classical
  have hN : 1 ≤ d.N k := (by norm_num : (1 : ℝ) ≤ 2).trans (hd.1 k)
  have hN0 : 0 < d.N k := zero_lt_one.trans_le hN
  have hκ : 0 < p.κ := zero_lt_one.trans_le hp.one_le_slack
  let active := Q.filter (fun b => current (parts b) ≠ 0)
  let qj : ℝ := ((2 : ℝ) ^ p.T j)⁻¹
  let rclass := p.r j + ag * d.L
  let V := classCubeScale (d.ω k (p.world (a.original v))) qj (d.N k)
    (d.f rclass) (τ + d₁ * loss + 4 * δ₀ * d.L)
  let C := classBandMassConstant p Uclass Uhidden E₀ A mhidden
  let Ccount := sameAmplitudeCellCountConstant p (d.N k) δ₀ d.L (d.K k) K θ
  have hqj : 0 < qj := by dsimp [qj]; positivity
  have hactive {b : Fin p.C} (hb : b ∈ active) : b ∈ Q ∧ current (parts b) ≠ 0 :=
    Finset.mem_filter.mp hb
  have hcount : (active.card : ℝ) ≤ Ccount *
      d.N k ^ (d₁ * γ + (τ + 4 * δ₀ * d.L + d₁ * (pad + loss))) := by
    convert actual_original_uniform_amplitude_band_count hd k (p.world (a.original v)) hp
      hd₁ hlinear (a.original v) j hj hrjL D hD hclock cellCode hK hγ hpad hloss hround τ
      old hold active events
      (fun b hb => hlevel b (hactive hb).1) (fun b hb => hworld b (hactive hb).1)
      (fun b hb => hevents b (hactive hb).1) (fun b hb => hsub b (hactive hb).1)
      (fun b hb => actual_cell_packet_anchor hp (a.original v) b D cellCode K current hcell
        (fun hz => (hactive hb).2 (measure_mono_null (hpartsSub b (hactive hb).1) hz)))
      hθ hω (fun b hb => hfloor b (hactive hb).1 (hactive hb).2)
      windowCenter hcenter (fun b hb => hwindow b (hactive hb).1 (hactive hb).2)
      (fun r hr => ae_restrict_of_ae (hpure r hr)) using 1 <;> congr 2 <;> ring
  have hdom : current ≤ ENNReal.ofReal (d.ω k (p.world (a.original v))) •
      d.incidenceMeasure k (p.world (a.original v)) := hcurrent.trans hold
  have hdomprod : current ≤ ENNReal.ofReal (d.ω k (p.world (a.original v))) •
      ((d.ν k (p.world (a.original v))).prod volume) := by
    apply hdom.trans
    apply smul_le_smul_left
    exact Measure.restrict_le_self
  have hfine := ha.geometric_class_grid_base_cap hd v hwidth classCode hrclass hrclassL
    hloss hd₁ hUclass hlinear hprecision τ current hdom hclass
    (fun r hr => ae_mono hcurrent (hpure r hr))
  have hprecisionLight := hprecision.trans (mul_le_mul_of_nonneg_right hUlight
    (Submission.Lib.K4XInterface.gδ_pos _ _).le)
  have hCκ : p.κ ≤ C := le_max_left _ _
  have hCslab : 16 * (1 + Uclass ^ 2) * regularCoreSlabConstant p.κ Uhidden E₀ A mhidden ≤ C :=
    le_max_right _ _
  have hC0 : 0 ≤ C := hκ.le.trans hCκ
  have herr : 4 * δ₀ * d.L - τ ≤ τ + d₁ * loss + 4 * δ₀ * d.L := by
    nlinarith [mul_nonneg hd₁ hloss.le]
  have hmasssum := mass_le_sum_positive_parts current parts Q hcover
  have light_band (b : Fin p.C) (hb : b ∈ active) :
      current (parts b) ≤ V * ENNReal.ofReal (C * d.N k ^ (-(ρgain * Ξ * d.L))) := by
    have hbQ := (hactive hb).1
    have hl := hlevel b hbQ
    have hw := hworld b hbQ
    have hsup : ∀ᵐ z ∂current.restrict (parts b), z ∈ a.localGroupEvent H v b width classCode := by
      filter_upwards [ae_restrict_of_ae hclass, ae_restrict_of_ae hH,
        ae_restrict_mem (hparts b hbQ)] with z hc hh hz
      exact ⟨⟨⟨hc.1, hpartsSub b hbQ hz⟩, hw ▸ hh⟩, hc.2⟩
    have hbm := AtlasData.multiLevelLight.local_class_profile_mass_le (hp := hp) (hlight := hlight)
      hN hlinear v b hw.symm (hl ▸ hdeep) classCode hgain hag (by simpa only [hl] using hroom)
      hwidth hwidth1 (by simpa only [hl] using hdepth) (by simpa only [hl] using hrjL)
      (by simpa only [hl] using hrclass) (by simpa only [hl] using hrclassL)
      (by simpa only [hl] using hprecisionLight) (current.restrict (parts b))
      (by simpa only [hw] using (Measure.restrict_le_self.trans hdomprod)) hsup
    rw [Measure.restrict_apply_univ] at hbm
    simp only [hw, hl, originalClockLength] at hbm
    have hn := classCubeScale_light_bound hN hqj.le hκ.le hCκ
      (d.ω k (p.world (a.original v))) (d.f rclass) (ρgain * Ξ * d.L)
      (4 * δ₀ * d.L - τ) (τ + d₁ * loss + 4 * δ₀ * d.L) herr
    apply hbm.trans
    dsimp [qj, rclass, V] at hn ⊢
    convert hn using 1 <;> congr 2 <;> ring
  have light_mass : current univ ≤ (active.card : ENNReal) * V *
      ENNReal.ofReal (C * d.N k ^ (-(ρgain * Ξ * d.L))) := by
    have hh := hmasssum.trans (Finset.sum_le_sum light_band)
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_assoc] using hh
  have slab_mass (hbig : ρgain * Ξ * d.L < γ) : current univ ≤ (active.card : ENNReal) * V *
      ENNReal.ofReal (C * d.N k ^ (-γ)) := by
    have band (b : Fin p.C) (hb : b ∈ active) :
        current (parts b) ≤ V * ENNReal.ofReal (C * d.N k ^ (-γ)) := by
      have hbQ := (hactive hb).1
      have hbpos := (hactive hb).2
      have hl := hlevel b hbQ
      have hcap : (current.restrict (parts b)).map basePoint ≤ _ :=
        (Measure.map_mono Measure.restrict_le_self
          Submission.Obl.k4_clean_cover_graph_atlas.measurable_obsBase).trans hfine
      have hs := original_regular_core_band_power_cap hp hN b (current.restrict (parts b)) _ hcap
        (core.graph b) (unitNativeTest p b 1 (a.rulingResidual v)) (hgraph b hbQ hbpos)
        ((unitNativeTest_degree _ _ _ _).trans (ha.rulingResidual_degree v))
        (core.center b) (hradius b hbQ hbpos).1 (hradius b hbQ hbpos).2
        (hsign b hbQ hbpos) (hsafe b hbQ hbpos) (core.coordinate b)
        (interceptCenter width classCode) E₀ mhidden Uhidden A γ hE hm hU hA (hslab hbig b hbQ hbpos)
      rw [Measure.restrict_apply_univ] at hs
      simp only [originalClockLength, hl] at hs
      have hn := classCubeScale_slab_bound hN0 hqj.le (d.ω k (p.world (a.original v)))
        (d.f rclass) (τ + d₁ * loss + 2 * δ₀ * d.L) (2 * δ₀ * d.L)
        (16 * (1 + Uclass ^ 2)) (regularCoreSlabConstant p.κ Uhidden E₀ A mhidden) γ (by positivity)
      have he : (τ + d₁ * loss + 2 * δ₀ * d.L) + 2 * δ₀ * d.L = τ + d₁ * loss + 4 * δ₀ * d.L := by ring
      rw [he] at hn
      dsimp [qj, rclass] at hn
      have hexp : -d.f (p.r j + ag * d.L) + τ + d₁ * loss + 2 * δ₀ * d.L =
          -d.f (p.r j + ag * d.L) + (τ + d₁ * loss + 2 * δ₀ * d.L) := by ring
      rw [hexp] at hs
      apply hs.trans
      apply (le_of_eq hn).trans
      exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hCslab (Real.rpow_nonneg hN0.le _)))
    have hh := hmasssum.trans (Finset.sum_le_sum band)
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_assoc] using hh
  have hCcount0 : 0 ≤ Ccount := by
    dsimp [Ccount, sameAmplitudeCellCountConstant, originalCoarseCellVolumeFactor,
      originalCoarseCellRadius]
    positivity
  exact Narrow.mass_decay_from_count_routes hN hd₁ hd₁1 hCcount0 hC0 (current univ) V
    active.card hcount light_mass slab_mass

end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
