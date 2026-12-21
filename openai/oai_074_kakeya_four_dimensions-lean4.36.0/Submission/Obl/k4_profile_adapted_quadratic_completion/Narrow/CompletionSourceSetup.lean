import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.EventualEnvelope
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.EnvelopedPreclassSource
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.NarrowClassScales

/-! All original sources and clocks at one eventual index, chosen uniformly over paths. -/
namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
open MeasureTheory Set Filter
open Submission.Lib.K4ChartLifting (Trajectory)
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
open Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing
open Submission.Obl.k4_uncapped_native_capping.UWE (coarseDepthGrid coarseDepthGrid_bounds)
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

section Data
variable {d : ProblemData} {k m Mp Dp : ℕ} {p : OriginalPath (d.W k)}
    {κ₁ δ₀ σ : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σ)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ} {H : Fin (d.W k) → Set Incidence}
    (ha : a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) m s Ξ Mf Df 2 α e H)

set_option maxRecDepth 16384 in
structure CompletionSourceData (S ρ lam d₁ CT1 εOut Nout : ℝ) (J : ℕ) where
  scales : NarrowClassScales p a (d.N k) d.L ρ Ξ α e lam κ₁ m s
  envelope : completionEnvelopeConstant d₁ CT1 m ≤ d.N k ^ lam
  worldBound : d.K k ≤ d.N k ^ lam
  clockLarge : 128 ≤ d.N k ^ (Ξ * d.L)
  widthLarge : 8 ≤ d.N k ^ (d.L / 16)
  lightLarge : 4 ≤ d.N k ^ (ρ * Ξ * d.L / 2)
  terminalLarge : 2 ≤ d.N k ^ (εOut / 8)
  outputLarge : Nout ≤ d.N k
  alpha_envelope : α ≤ lam
  alpha_width : α ≤ d.L / 32
  alpha_light : 2 * α ≤ ρ * Ξ * d.L / 2
  q : PreparedDensitySource d k p a H m α S lam (coarseDepthGrid d.L lam) ∅
  r_pos : 0 < ((d.N k ^ lam) ^ 100)⁻¹
  t_pos : 0 < preclassRefineMesh (d.N k ^ lam) J
  source : FixedPreclassSource hp ha q r_pos t_pos
    (ENNReal.ofReal ((d.N k ^ lam) ^ 310)⁻¹)
    (((d.N k ^ lam) ^ preclassMarkedPower J)⁻¹)
    ((d.N k ^ lam) ^ preclassMarkedPower J) J scales.level
  mass : ENNReal.ofReal ((d.N k ^ lam) ^ 4)⁻¹ ≤ source.final univ
  safe : ∀ b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α),
    p.lev b.1 = scales.level → q.packetLaw b.2 b.1 univ ≠ 0 →
    originalLowCurvature p (d.N k) (d.B k) b.1 → ∀ z ∈ p.counted b.1,
      gridLabel (((d.N k ^ lam) ^ 100)⁻¹)
        (unitBasePoint p b.1 (hp.chart b.1).1 (zero_lt_one.trans_le hp.one_le_slack) z) ∈
        nativeSafeCoreMenu (unitNativeTest p b.1 (d.B k (p.world b.1)) (p.test b.1))
          (((d.N k ^ lam) ^ 100)⁻¹)
end Data

set_option maxRecDepth 4096 in
/-- The finite density grid is fixed before its exceptional exponents. One
choice of the path and atlas tolerances works at every sufficiently large
index, for every literal path, atlas and measurable retained H. -/
theorem eventual_completion_source_data {d : ProblemData} {S η : ℝ} (hd : d.Valid S η)
    {κ₁ ρ Ξ δ₀ u e : ℝ} {m : ℕ} {s : ℕ → ℝ}
    (hg : Grid κ₁ ρ m s Ξ δ₀ u) (hκ : 0 < κ₁) (hκ1 : κ₁ ≤ 1)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (he : 0 < e) (he1 : e ≤ 1 / 8)
    (hfit : 2 * Ξ ≤ e * κ₁ ^ 2 / 64)
    {lam εOut : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (hlamΞ : lam ≤ Ξ * d.L / 2) (hε : 0 < εOut)
    (d₁ CT1 Nout : ℝ) (Mp Dp Mf Df D J : ℕ) (hD : 578 ≤ D) (hjet : JetBound D J) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∃ σ : ℝ, 0 < σ ∧ σ ≤ lam ∧ ∀ᶠ k in atTop,
      ∀ α' : ℝ, 0 < α' → α' ≤ α →
      ∀ (p : OriginalPath (d.W k)) (a : AtlasData p) (H : Fin (d.W k) → Set Incidence),
      ∀ hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σ,
      (∀ w, MeasurableSet (H w)) →
      ∀ ha : a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) m s Ξ Mf Df 2 α' e H,
      Nonempty (CompletionSourceData hp ha S ρ lam d₁ CT1 εOut Nout J) := by
  have hL : 0 < d.L := hd.2.2.2.1
  have hΞ : 0 < Ξ := hg.2.1
  have hgroup : 0 < groupToleranceBound d.L ρ (2 * Ξ) :=
    groupToleranceBound_pos hL hρ (by positivity)
  obtain ⟨aPrep,haPrep,σPrep,hσPrep,hprep⟩ := eventual_prepared_density_source hd
    (coarseDepthGrid d.L lam) ∅
    (fun r hr => coarseDepthGrid_bounds hL.le hlam hr) (by simp) hlam
  let α := min lam (min aPrep (min (groupToleranceBound d.L ρ (2 * Ξ))
    (min (d.L / 32) (ρ * Ξ * d.L / 4))))
  let σ := min σPrep lam
  have hα : 0 < α := lt_min hlam (lt_min haPrep (lt_min hgroup (lt_min (by positivity) (by positivity))))
  have hαlam : α ≤ lam := min_le_left _ _
  have hαPrep : α ≤ aPrep := (min_le_right _ _).trans (min_le_left _ _)
  have hαgroup : α ≤ groupToleranceBound d.L ρ (2 * Ξ) :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hαwidth : α ≤ d.L / 32 :=
    (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hαlight : α ≤ ρ * Ξ * d.L / 4 :=
    (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hσ : 0 < σ := lt_min hσPrep hlam
  have hσlam : σ ≤ lam := min_le_right _ _
  have hσPrep' : σ ≤ σPrep := min_le_left _ _
  refine ⟨α,hα,hαlam.trans hlam1,σ,hσ,hσlam,?_⟩
  have henv := eventual_completion_envelope hd hlam hε hρ hΞ d₁ CT1 Nout m
  filter_upwards [hprep,henv] with k hpk hek
  intro α' hα' hα'α p a H hp hHm ha
  have hN : 2 ≤ d.N k := hd.1 k
  have hN1 : 1 ≤ d.N k := by linarith
  have hN0 : 0 < d.N k := by linarith
  have hHP := path_valid_mono_exponent hp hN1 hσPrep'
  obtain ⟨q⟩ := hpk m Mp Dp κ₁ δ₀ s p a H Ξ Mf Df 2 α' e hHP ha
    (hα'α.trans hαPrep) hg.1.1 hHm
  obtain ⟨sc⟩ := exists_narrow_class_scales hp ha hN hL hg hκ hκ1 he he1 hfit
    hρ.le hρ1 hlam hlamΞ (hα'α.trans hαgroup)
  obtain ⟨hH1936,hHsafe,hmH,hCH,hconstH⟩ := completionEnvelope_bounds hek.1
  have hκH : p.κ ≤ d.N k ^ lam := hp.slack_le.trans
    (Real.rpow_le_rpow_of_exponent_le hN1 hσlam)
  have hα'H : d.N k ^ α' ≤ d.N k ^ lam :=
    Real.rpow_le_rpow_of_exponent_le hN1 (hα'α.trans hαlam)
  have hrjL : p.r sc.level ≤ d.L := by
    have hh : 0 ≤ sc.gain * d.L := mul_nonneg (hΞ.le.trans sc.gain_lower) hL.le
    linarith only [sc.class_depth,sc.class_upper,hh]
  obtain ⟨src,hmass,hsafe⟩ := q.exists_enveloped_preclass_source hd hp ha hlam sc.level hrjL hD hjet
    hH1936 hHsafe hg.1.1 hmH hκH hα'H le_rfl le_rfl
  refine ⟨{
    scales := sc
    envelope := hek.1
    worldBound := hek.2.1
    clockLarge := hek.2.2.1
    widthLarge := hek.2.2.2.1
    lightLarge := hek.2.2.2.2.1
    terminalLarge := hek.2.2.2.2.2.1
    outputLarge := hek.2.2.2.2.2.2
    alpha_envelope := hα'α.trans hαlam
    alpha_width := hα'α.trans hαwidth
    alpha_light := by linarith only [hα'α,hαlight]
    q := q
    r_pos := by have : 0 < d.N k ^ lam := Real.rpow_pos_of_pos hN0 _; positivity
    t_pos := (preclass_mesh_bounds (by linarith : 729 ≤ d.N k ^ lam) J).1
    source := src
    mass := hmass
    safe := hsafe }⟩
end
end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
