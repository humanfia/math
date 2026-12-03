import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.GroupFormats
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.DensitySource
import Submission.Obl.k4_original_observation_atlas_encoding.Source

/-!
Quantitative averaging is applied to full geometric intercept classes before
intersecting an arbitrary measurable `H`. The original prior is retained. The
class format has two additional quadratic tests, uniformly in the code and in
the intercept precision, so its averaging mesh can be chosen before these data.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open scoped ENNReal
open Submission.Lib.K4XInterface
open Submission.Obl.k4_native_base_flattening
open Submission.Obl.k4_original_observation_atlas_encoding
open Submission.Obl.k4_horizon_light_cell_mass (Raw rawChart)

noncomputable section

def AtlasData.geometricInterceptClass {W : ℕ} {p : OriginalPath W} (a : AtlasData p)
    (v : Fin a.n) (width : ℝ) (code : ℤ) : Set Incidence :=
  a.counted v ∩ {z | a.interceptCode v width z.1 = code}

section Atlas

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {Nk L κ₁ δ₀ σ : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σ)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid Nk L ω ν E B m s Ξ Mf Df 2 α e H)

include ha in
theorem AtlasData.Valid.geometricInterceptClass_measurable (v : Fin a.n)
    (width : ℝ) (code : ℤ) : MeasurableSet (a.geometricInterceptClass v width code) :=
  (ha.counted_measurable v).inter (measurableSet_eq_fun
    ((a.interceptCode_measurable v width).comp measurable_fst) measurable_const)

include hp ha in
/-- Only two quadratic sign tests are added to the original counted-event
format. No regularity of `H` or later analytical cuts enters this bound. -/
theorem AtlasData.Valid.fmt_geometricInterceptClass (hNk : 2 ≤ Nk)
    (v : Fin a.n) {width : ℝ} (hw : 0 < width) (code : ℤ) (i : ℕ) :
    gfmt 7 (Nk ^ (Mf + 2)) (max Df 2)
      {x : Fin 7 → ℝ | ((i, fun j : Fin 6 => x j.castSucc), x 6) ∈
        a.geometricInterceptClass v width code} := by
  have hv := ha.2.2.2.2.2.2.2.2.1 v
  have hc := hv.2.1
  have hfmt := (hc.2.2.2.2.2.2.2.2.1 i).2
  have hcode := fmt_interceptCode_incidence a v
    (hp.chart (a.original v)).2.2.2.2.1 hv.2.2.2.2.2.2.1 hw code i
  have hbound : Nk ^ Mf + 2 ≤ Nk ^ (Mf + 2) := by
    have hpw : (1 : ℝ) ≤ Nk ^ Mf := one_le_pow₀ (by linarith : 1 ≤ Nk)
    have hsq : (4 : ℝ) ≤ Nk ^ 2 := by nlinarith
    rw [pow_add]
    nlinarith
  exact gfmt_mono hbound le_rfl (gfmt_inter hfmt hcode)

include hp ha in
theorem AtlasData.Valid.geometricInterceptClass_time (v : Fin a.n)
    (width : ℝ) (code : ℤ) :
    a.geometricInterceptClass v width code ⊆ univ ×ˢ Icc (0 : ℝ) 1 := by
  have hv := ha.2.2.2.2.2.2.2.2.1 v
  have hbin : p.bin (a.original v) < 2 ^ p.T a.level := by
    rw [← hv.1]
    exact hp.label_bin (a.original v)
  exact fun z hz => chart_time_subset ⟨p.bin (a.original v), hbin⟩ hv.2.1 hz.1

end Atlas

/-- An exact raw density of an original finite law on the unit time slab is
integrable. This uses the full original mass before any later `H` restriction. -/
theorem raw_density_integrable (ν : Measure Trajectory) [IsFiniteMeasure ν]
    (E : Set Incidence) (hE : E ⊆ univ ×ˢ Icc (0 : ℝ) 1)
    (F : Raw → ℝ) (hF : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hlaw : ((ν.prod volume).restrict E).map rawChart =
      volume.withDensity (fun x => ENNReal.ofReal (F x))) : Integrable F volume := by
  refine ⟨hF.stronglyMeasurable.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hF0)).mpr ?_⟩
  have hmass : (∫⁻ x, ENNReal.ofReal (F x)) = (ν.prod volume) E := by
    have h := congrArg (fun μ : Measure Raw => μ univ) hlaw
    simpa only [Measure.map_apply
      Submission.Obl.k4_horizon_light_cell_mass.rawChart_measurable MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] using h.symm
  rw [hmass]
  apply lt_of_le_of_lt (measure_mono hE)
  simpa only [Measure.prod_prod, measure_univ, Real.volume_Icc, sub_zero,
    ENNReal.ofReal_one, mul_one] using measure_lt_top ν univ

/-- The actual input's finite prior format yields exact polynomial-format
raw densities for every full geometric intercept class, uniformly in all path,
atlas, code and precision choices. -/
theorem geometric_intercept_class_density {d : ProblemData} {S η : ℝ}
    (hd : d.Valid S η) :
    ∃ Mν Dν : ℕ, ∀ (k m Mp Dp Mf Df : ℕ) (κ₁ δ₀ σ : ℝ) (s : ℕ → ℝ)
      (p : OriginalPath (d.W k)) (a : AtlasData p)
      (H : Fin (d.W k) → Set Incidence) (Ξ α e : ℝ),
      p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f
        κ₁ m s δ₀ Mp Dp σ →
      a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k)
        m s Ξ Mf Df 2 α e H →
      ∀ (v : Fin a.n) (width : ℝ), 0 < width → ∀ code : ℤ,
      ∃ F : Raw → ℝ,
        NativeMixtureFormat (d.N k) (max Mν (Mf + 2)) (max Dν (max Df 2)) F ∧
        Measurable F ∧ (∀ x, 0 ≤ F x) ∧
        (∀ x, |F x| ≤ d.N k ^ (2 * max Mν (Mf + 2))) ∧
        (((d.ν k (p.world (a.original v))).prod volume).restrict
          (a.geometricInterceptClass v width code)).map rawChart =
          volume.withDensity (fun x => ENNReal.ofReal (F x)) := by
  obtain ⟨Mν, Dν, hdata⟩ := hd.2.2.2.2.2.2.2.2.1
  refine ⟨Mν, Dν, ?_⟩
  intro k m Mp Dp Mf Df κ₁ δ₀ σ s p a H Ξ α e hp ha v width hw code
  have hn : 2 ≤ d.N k := hd.1 k
  have hn₁ : 1 ≤ d.N k := by linarith
  let M := max Mν (Mf + 2)
  let D := max Dν (max Df 2)
  have hprior : PriorFormat (d.N k) Mν Dν (d.ν k (p.world (a.original v))) :=
    ((hdata k).2.2.2.1 (p.world (a.original v))).2.2.2.2.2.2.1
  have hprior' : PriorFormat (d.N k) M D (d.ν k (p.world (a.original v))) :=
    hprior.mono hn₁ (le_max_left _ _) (le_max_left _ _)
  apply Submission.Obl.k4_horizon_light_cell_mass.exists_formatted_source
    (d.N k) M D hn _ _ hprior'
      (ha.geometricInterceptClass_measurable v width code)
      (ha.geometricInterceptClass_time hp v width code)
  intro i
  exact gfmt_mono (pow_le_pow_right₀ hn₁ (le_max_right _ _)) (le_max_right _ _)
    (ha.fmt_geometricInterceptClass hp hn v hw code i)

/-- One fixed polynomial mesh quantitatively averages EVERY actual full
geometric class. The mesh precedes the resolution, path, atlas and precision;
in particular it does not depend on the eventual loss parameter `τ` or on `H`.
The original class density and its raw law identity are part of the output. -/
theorem uniform_geometric_class_flattening {d : ProblemData} {S η : ℝ}
    (hd : d.Valid S η) :
    ∃ Mν : ℕ, ∀ Mf Df errorPower : ℕ, ∃ meshPower : ℕ,
    ∀ (k m Mp Dp : ℕ) (κ₁ δ₀ σ : ℝ) (s : ℕ → ℝ)
      (p : OriginalPath (d.W k)) (a : AtlasData p)
      (H : Fin (d.W k) → Set Incidence) (Ξ α e : ℝ),
      p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f
        κ₁ m s δ₀ Mp Dp σ →
      a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k)
        m s Ξ Mf Df 2 α e H →
      ∀ (v : Fin a.n) (width : ℝ), 0 < width → ∀ code : ℤ,
      ∃ F g : Raw → ℝ,
        Measurable F ∧ (∀ x, 0 ≤ F x) ∧ Integrable F volume ∧
        (((d.ν k (p.world (a.original v))).prod volume).restrict
          (a.geometricInterceptClass v width code)).map rawChart =
          volume.withDensity (fun x => ENNReal.ofReal (F x)) ∧
        Measurable g ∧ (∀ x, 0 ≤ g x ∧ g x ≤ d.N k ^ (2 * max Mν (Mf + 2))) ∧
        (∀ x y, (∀ i ∉ baseCoordinates, x i = y i) →
          (∀ i ∈ baseCoordinates, ⌊d.N k ^ meshPower * x i⌋ =
            ⌊d.N k ^ meshPower * y i⌋) → g x = g y) ∧
        Submission.Lib.K4ModelReduction.supportedInCube g
          (d.N k ^ (max Mν (Mf + 2) + 3)) ∧
        Submission.Lib.K4ModelReduction.densityL1Distance volume g F ≤
          ENNReal.ofReal ((d.N k ^ errorPower)⁻¹) := by
  obtain ⟨Mν, Dν, hclasses⟩ := geometric_intercept_class_density hd
  obtain ⟨Mdata, Ddata, hdata⟩ := hd.2.2.2.2.2.2.2.2.1
  refine ⟨Mν, ?_⟩
  intro Mf Df errorPower
  obtain ⟨meshPower, hmesh⟩ := uniform_native_flattening
    (max Mν (Mf + 2)) (max Dν (max Df 2)) errorPower
  refine ⟨meshPower, ?_⟩
  intro k m Mp Dp κ₁ δ₀ σ s p a H Ξ α e hp ha v width hw code
  obtain ⟨F, hformat, hF, hF0, _, hlaw⟩ :=
    hclasses k m Mp Dp Mf Df κ₁ δ₀ σ s p a H Ξ α e hp ha v width hw code
  have : IsProbabilityMeasure (d.ν k (p.world (a.original v))) :=
    ((hdata k).2.2.2.1 _).1
  have hFi := raw_density_integrable _ _
    (ha.geometricInterceptClass_time hp v width code) F hF hF0 hlaw
  obtain ⟨g, hg, hgb, hcell, hs, herr⟩ := hmesh (d.N k) (hd.1 k) F hformat
  exact ⟨F, g, hF, hF0, hFi, hlaw, hg, hgb, hcell, hs, herr⟩

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
