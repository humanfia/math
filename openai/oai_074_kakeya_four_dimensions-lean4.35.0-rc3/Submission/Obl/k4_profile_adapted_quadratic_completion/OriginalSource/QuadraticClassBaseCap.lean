import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.RulingRoots
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.NativePacketBaseCap
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.WindowNumerics
import Submission.Obl.k4_uncapped_native_capping.UWE.DepthGrid
import Submission.Obl.k4_uncapped_native_capping.UWE.NativeBaseCeiling

/-!
The slab SUPPORT is measured using the actual CLASS density at its finer
query precision. Using the old band's coarser base density would introduce an
unwanted profile increment. The literal class polynomial and its original
hidden derivative supply bounded quadratic-bin support at the finer query.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set MvPolynomial
open scoped ENNReal
open Submission.Obl.k4_clean_cover_graph_atlas
open Submission.Obl.k4_uncapped_native_capping.UWE (coarseDepthGrid)

noncomputable section

/-- Any genuine regular quadratic band has an exact-base cap at the SAME
original observation query. No polynomial coefficient bound is needed. -/
theorem actual_original_quadratic_band_base_cap {d : ProblemData} {S η : ℝ}
    (hd : d.Valid S η) (k : ℕ) (w : Fin (d.W k)) {r : ℝ}
    (hr : 0 ≤ r) (hrL : r ≤ d.L) (τ : ℝ)
    (ρ : Measure Incidence)
    (hρ : ρ ≤ ENNReal.ofReal (d.ω k w) • d.incidenceMeasure k w)
    (Q : Poly) (hQ : Q.totalDegree ≤ 2) {U : ℝ} (hU : 0 < U)
    (hfit : ∀ᵐ z ∂ρ, |eval (point z.1 z.2) Q| ≤ U * delta (d.N k) r ∧
      d.B k w / U ≤ |eval (point z.1 z.2) (pderiv (3 : Fin 4) Q)|)
    (hgood : ∀ᵐ z ∂ρ, d.g k w r (observation (d.B k w) (delta (d.N k) r) z) ≤
      ENNReal.ofReal (d.N k ^ (-d.f r + τ))) :
    ρ.map basePoint ≤ ((ENNReal.ofReal (d.ω k w) *
      ENNReal.ofReal (d.N k ^ (-d.f r + τ))) * ENNReal.ofReal (16 * (1 + U ^ 2))) • volume := by
  obtain ⟨M, D, hdata⟩ := hd.2.2.2.2.2.2.2.2.1
  have hB : 0 < d.B k w := ((hdata k).2.2.2.1 w).2.1
  have hδ : 0 < delta (d.N k) r := Submission.Lib.K4XInterface.gδ_pos _ _
  have hg := hd.2.2.2.2.2.2.2.2.2.1 k w r hr hrL
  let c := ENNReal.ofReal (d.ω k w)
  let O := observation (d.B k w) (delta (d.N k) r)
  have hO : Measurable O := Submission.Obl.k4_clean_cover_graph_atlas.measurable_obs _ _
  have hlaw : (c • d.incidenceMeasure k w).map O =
      (volume.prod Measure.count).withDensity (fun o => c * d.g k w r o) := by
    rw [Measure.map_smul c hO.aemeasurable]
    have hlaw0 : (d.incidenceMeasure k w).map O =
        (volume.prod Measure.count).withDensity (d.g k w r) := hg.2
    rw [hlaw0]
    exact (withDensity_smul c hg.1).symm
  apply Submission.Obl.k4_uncapped_native_capping.UWE.base_ceiling_of_counted_observation
    (c • d.incidenceMeasure k w) ρ hρ volume O hO
    (fun o => c * d.g k w r o) (measurable_const.mul hg.1) hlaw
    (polynomialBinSupport Q (U * delta (d.N k) r) (d.B k w / U) (delta (d.N k) r / d.B k w))
    (measurableSet_polynomialBinSupport Q _ _ _) _ _
    (count_candidate_support Q hQ hδ hB hU)
  filter_upwards [hfit, hgood] with z hz hg
  exact ⟨original_obs_mem_candidate_support Q hδ hB z hz.1 hz.2,
    mul_le_mul' le_rfl hg⟩

section ActualClass

variable {d : ProblemData} {S η : ℝ} (hd : d.Valid S η) {k m : ℕ}
    {p : OriginalPath (d.W k)} {a : AtlasData p} {s : ℕ → ℝ}
    {gain α e : ℝ} {Mf Df : ℕ} {H : Fin (d.W k) → Set Incidence}
    (ha : a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k)
      m s gain Mf Df 2 α e H)

include hd ha in
/-- The literal atlas class supplies BOTH the regular quadratic test and
its actual original derivative floor, at every finer admissible query. -/
theorem AtlasData.Valid.geometric_class_query_base_cap
    (v : Fin a.n) {width : ℝ} (hw : 0 < width) (code : ℤ)
    {r U : ℝ} (hr : 0 ≤ r) (hrL : r ≤ d.L) (hU : d.N k ^ α ≤ U)
    (hprecision : d.N k ^ α * delta (d.N k) (p.r a.level + e *
      (Real.log ((2 : ℝ) ^ p.T a.level) / Real.log (d.N k))) + width / 2 ≤ U * delta (d.N k) r)
    (τ : ℝ) (ρ : Measure Incidence)
    (hρ : ρ ≤ ENNReal.ofReal (d.ω k (p.world (a.original v))) •
      d.incidenceMeasure k (p.world (a.original v)))
    (hsupport : ∀ᵐ z ∂ρ, z ∈ a.counted v ∧ a.interceptCode v width z.1 = code)
    (hgood : ∀ᵐ z ∂ρ, d.g k (p.world (a.original v)) r
      (observation (d.B k (p.world (a.original v))) (delta (d.N k) r) z) ≤
        ENNReal.ofReal (d.N k ^ (-d.f r + τ))) :
    ρ.map basePoint ≤ ((ENNReal.ofReal (d.ω k (p.world (a.original v))) *
      ENNReal.ofReal (d.N k ^ (-d.f r + τ))) * ENNReal.ofReal (16 * (1 + U ^ 2))) • volume := by
  have hN0 : 0 < d.N k := lt_of_lt_of_le (by norm_num) (hd.1 k)
  have hα : 0 < d.N k ^ α := Real.rpow_pos_of_pos hN0 _
  have hU0 : 0 < U := hα.trans_le hU
  obtain ⟨M, D, hdata⟩ := hd.2.2.2.2.2.2.2.2.1
  have hB : 0 < d.B k (p.world (a.original v)) := ((hdata k).2.2.2.1 _).2.1
  apply actual_original_quadratic_band_base_cap hd k (p.world (a.original v)) hr hrL τ ρ hρ
    (a.groupResidual v width code) (ha.groupResidual_degree v width code) hU0 ?_ hgood
  filter_upwards [hsupport] with z hz
  refine ⟨(ha.groupResidual_counted_fit v z hz.1 hw code hz.2).trans hprecision, ?_⟩
  rw [AtlasData.groupResidual_hidden_derivative]
  have hc := (ha.2.2.2.2.2.2.2.2.1 v).2.1
  have hsource := hc.2.2.2.2.2.2.2.2.2.2.1 z hz.1
  exact (div_le_div_of_nonneg_left hB.le hα hU).trans hsource.2.2.2

include hd ha in
/-- A single FIXED density grid supplies the fine-class base cap for all
class queries. It is the CLASS density scale, even inside an older packet. -/
theorem AtlasData.Valid.geometric_class_grid_base_cap
    (v : Fin a.n) {width : ℝ} (hw : 0 < width) (code : ℤ)
    {r U loss d₁ δ₀ : ℝ} (hr : 0 ≤ r) (hrL : r ≤ d.L)
    (hloss : 0 < loss) (hd₁ : 0 ≤ d₁) (hU : d.N k ^ α ≤ U)
    (hlinear : ∀ t, 0 ≤ t → t ≤ d.L → |d.f t - d.f 0 - d₁ * t| ≤ δ₀ * d.L)
    (hprecision : d.N k ^ α * delta (d.N k) (p.r a.level + e *
      (Real.log ((2 : ℝ) ^ p.T a.level) / Real.log (d.N k))) + width / 2 ≤ U * delta (d.N k) r)
    (τ : ℝ) (ρ : Measure Incidence)
    (hρ : ρ ≤ ENNReal.ofReal (d.ω k (p.world (a.original v))) •
      d.incidenceMeasure k (p.world (a.original v)))
    (hsupport : ∀ᵐ z ∂ρ, z ∈ a.counted v ∧ a.interceptCode v width z.1 = code)
    (hpure : ∀ t ∈ coarseDepthGrid d.L loss, ∀ᵐ z ∂ρ,
      d.g k (p.world (a.original v)) t
        (observation (d.B k (p.world (a.original v))) (delta (d.N k) t) z) ≤
          ENNReal.ofReal (d.N k ^ (-d.f t + τ))) :
    ρ.map basePoint ≤ ((ENNReal.ofReal (d.ω k (p.world (a.original v))) *
      ENNReal.ofReal (d.N k ^ (-d.f r + τ + d₁ * loss + 2 * δ₀ * d.L))) *
        ENNReal.ofReal (16 * (1 + U ^ 2))) • volume := by
  have hN : 1 ≤ d.N k := (by norm_num : (1 : ℝ) ≤ 2).trans (hd.1 k)
  have hN0 : 0 < d.N k := zero_lt_one.trans_le hN
  have hU0 : 0 < U := (Real.rpow_pos_of_pos hN0 α).trans_le hU
  obtain ⟨r₀, hmem, hr₀r, hgap⟩ :=
    Submission.Obl.k4_uncapped_native_capping.UWE.exists_coarseDepthGrid hloss hr hrL
  have hr₀0 := (Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid_bounds
    hd.2.2.2.1.le hloss hmem).1
  have hprec := hprecision.trans (mul_le_mul_of_nonneg_left
    (Submission.Obl.k4_clean_cover_graph_atlas.delta_antitone hN hr₀r) hU0.le)
  have hcap := ha.geometric_class_query_base_cap hd v hw code hr₀0 (hr₀r.trans hrL)
    hU hprec τ ρ hρ hsupport (hpure r₀ hmem)
  have hdiff := profile_increment_le hlinear hr₀0 (hr₀r.trans hrL) hr hrL
  have hpow : d.N k ^ (-d.f r₀ + τ) ≤ d.N k ^ (-d.f r + τ + d₁ * loss + 2 * δ₀ * d.L) := by
    apply Real.rpow_le_rpow_of_exponent_le hN
    nlinarith [mul_le_mul_of_nonneg_left hgap.le hd₁]
  apply hcap.trans
  gcongr

end ActualClass
end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
