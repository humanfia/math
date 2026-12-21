import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.CompletionSourceSetup
import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.CompletionMesh
import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.ActualWidthData
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.NarrowGlue
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.LightTolerance

/-! The remaining per-index construction and the full frozen quantifier closure. -/
namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
open MeasureTheory Set Filter
open Submission.Lib.K4ChartLifting (Trajectory)
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- Scalar budgets chosen in the order: format, averaging loss, T1 duration,
source loss. The fixed profile cost stays separate. -/
structure CompletionNumerics {d : ProblemData} {S η : ℝ} (hd : d.Valid S η)
    (ρ Ξ δ₀ d₁ : ℝ) (Mp Mf Df J : ℕ) (εOut εT1 ζ lam : ℝ) where
  epsilon_pos : 0 < εOut
  epsilon_le : εOut ≤ 1 / 8
  t1_pos : 0 < εT1
  t1_le : εT1 ≤ 1
  zeta_nonneg : 0 ≤ ζ
  lam_pos : 0 < lam
  lam_le : lam ≤ 1 / 100
  lam_gain : lam ≤ ((1 - d₁) * (ρ * Ξ * d.L)) / 1000
  mesh_cost : (completionFinePower hd Mp Mf Df : ℝ) * εT1 ≤ ζ
  duration : 6 * lam ≤ shadedT1Eta εT1 t1_pos
  coefficient_cost : (preclassS2Cost J : ℝ) * lam ≤ ((1 - d₁) * (ρ * Ξ * d.L)) / 1000
  profile_cost : δ₀ * d.L ≤ ((1 - d₁) * (ρ * Ξ * d.L)) / 1000
  sparse_cost : 2 * δ₀ * d.L + 33 * lam + ζ < ((1 - d₁) * (ρ * Ξ * d.L)) / 4
  output_cost : 100 * lam + 2 * ζ ≤ εOut / 4

/-- Actual source data and the scalar budgets manufacture the actual
finite plank family with its original-observation lists. -/
def CompletionStage : Prop :=
  ∀ {d : ProblemData} {S η : ℝ} (hd : d.Valid S η)
    {κ₁ ρ Ξ δ₀ u d₁ e : ℝ} {m : ℕ} {s : ℕ → ℝ},
    Grid κ₁ ρ m s Ξ δ₀ u → 0 < κ₁ → κ₁ ≤ 1 → 0 < ρ → ρ ≤ 1 →
    0 ≤ d₁ → d₁ < 1 → 0 < e → e ≤ 1 / 8 →
    (∀ r, 0 ≤ r → r ≤ d.L → |d.f r - d.f 0 - d₁ * r| ≤ δ₀ * d.L) →
    ∀ Mp Dp Mf Df Djet J : ℕ, 578 ≤ Djet → JetBound Djet J →
    ∀ (εOut εT1 ζ lam : ℝ) (num : CompletionNumerics hd ρ Ξ δ₀ d₁ Mp Mf Df J εOut εT1 ζ lam)
      (Nout : ℝ) (k : ℕ) {σ : ℝ},
    ∀ (p : OriginalPath (d.W k)) (a : AtlasData p) (H : Fin (d.W k) → Set Incidence),
    ∀ hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σ,
    ∀ {α : ℝ} (ha : a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) m s Ξ Mf Df 2 α e H),
    0 < α → (∀ w, MeasurableSet (H w) ∧ H w ⊆ {z | ∃ b : Fin p.C,
      p.lev b = m - 1 ∧ p.world b = w ∧ z ∈ p.counted b}) →
    a.multiLevelLight (d.N k) d.L ρ Ξ d₁ lam α e (d.ν k) H → σ ≤ lam →
    CompletionSourceData hp ha S ρ lam d₁ (shadedT1Constant εT1 num.t1_pos) εOut Nout J →
    Nonempty (ActualWidthData hd hp ha (completionFormatPower hd Mp Mf Df) (max Df 2) εOut)

/-- Once the actual per-index construction is supplied, all frozen
quantifiers, formats and eventual thresholds close in their required order. -/
theorem multiLevelLightnessToWidth_of_completionStage (hstage : CompletionStage) :
    MultiLevelLightnessToWidth := by
  intro hmk cc hcc d₁ κ₁ S η ρ hd₁ hd₁1 hκ hκ1 hS hη hρ hρhalf hsum
  refine ⟨578,?_⟩
  intro Djet hDjet J hJ hjet e he he1
  have hθ : 0 < (1 - d₁) * ρ / 1000000 := by positivity
  refine ⟨min (1 / 16) (e * κ₁ ^ 2 / 128), (1 - d₁) * ρ / 1000000,
    lt_min (by norm_num) (by positivity),hθ,by linarith,?_⟩
  intro m s Ξ δ₀ u hg hδ hΞsmall hΞe d hd hprofile Mp Dp Mf Df
  have hL : 0 < d.L := hd.2.2.2.1
  have hΞ : 0 < Ξ := hg.2.1
  have hfit : 2 * Ξ ≤ e * κ₁ ^ 2 / 64 := by
    have hh := hΞsmall.trans (min_le_right _ _)
    linarith only [hh]
  have hρ1 : ρ ≤ 1 := by linarith
  obtain ⟨Mν,Dν,htemp⟩ := temperedLaw_of_valid hd
  obtain ⟨M₀,D₀,hMfmt,hDfmt,hWidth⟩ := ActualWidthData.toWidth d.L hL Mν Dν
    (completionFormatPower hd Mp Mf Df) (max Df 2)
  refine ⟨M₀,D₀,?_⟩
  intro Mi Di hMi hDi τ hτ
  let εOut := min (τ / 8) (1 / 16)
  have hεOut : 0 < εOut := lt_min (by positivity) (by norm_num)
  have hεOutτ : εOut ≤ τ / 4 := (min_le_left _ _).trans (by linarith)
  have hεOut1 : εOut ≤ 1 / 8 := (min_le_right _ _).trans (by norm_num)
  let gain := (1 - d₁) * (ρ * Ξ * d.L)
  obtain ⟨hgain,hδgain⟩ := profile_gap_budget hd₁1 hρ hΞ hL hδ
  change 0 < gain at hgain
  change δ₀ * d.L ≤ gain / 1000 at hδgain
  obtain ⟨ζ,εT1,hζ,hζOut,hζgain,hεT1,hεT1one,hmeshCost,hchoose⟩ :=
    completion_loss_choice hεOut hgain (completionFinePower hd Mp Mf Df) (preclassS2Cost J)
  obtain ⟨lam,hlam,hlamSmall,hlamGain,hDuration,hCost,hOutput,hSparse⟩ :=
    hchoose (shadedT1Eta εT1 hεT1) (shadedT1Eta_pos εT1 hεT1)
  have hlam1 : lam ≤ 1 := by linarith
  have hgainXi : gain ≤ Ξ * d.L := by
    have hh : 0 ≤ d₁ * ρ := mul_nonneg hd₁ hρ.le
    have hc : (1 - d₁) * ρ ≤ 1 := by nlinarith only [hh,hρ1]
    calc gain = ((1 - d₁) * ρ) * (Ξ * d.L) := by dsimp only [gain]; ring
         _ ≤ 1 * (Ξ * d.L) := mul_le_mul_of_nonneg_right hc (by positivity)
         _ = _ := one_mul _
  have hlamΞ : lam ≤ Ξ * d.L / 2 := by nlinarith only [hlamGain,hgainXi,hgain]
  obtain ⟨Nout,hNout,hWidthN⟩ := hWidth τ hτ
  obtain ⟨α,hα,hα1,σ,hσ,hσlam,hdata⟩ := eventual_completion_source_data hd hg hκ hκ1 hρ hρ1
    he he1 hfit hlam hlam1 hlamΞ hεOut d₁ (shadedT1Constant εT1 hεT1) Nout
    Mp Dp Mf Df Djet J hDjet hjet
  refine ⟨α,hα,hα1,σ,hσ,?_⟩
  filter_upwards [hdata] with k hk
  intro α' hα' hα'α p a H hp hH hHmass ha hlight
  obtain ⟨data⟩ := hk α' hα' hα'α p a H hp (fun w => (hH w).1) ha
  let num : CompletionNumerics hd ρ Ξ δ₀ d₁ Mp Mf Df J εOut εT1 ζ lam := {
    epsilon_pos := hεOut
    epsilon_le := hεOut1
    t1_pos := hεT1
    t1_le := hεT1one
    zeta_nonneg := hζ.le
    lam_pos := hlam
    lam_le := hlamSmall
    lam_gain := hlamGain
    mesh_cost := hmeshCost
    duration := hDuration
    coefficient_cost := hCost
    profile_cost := hδgain
    sparse_cost := by nlinarith only [hSparse,hδgain]
    output_cost := hOutput }
  have hlamτ : lam ≤ τ := by
    have hh : 100 * lam ≤ εOut / 4 := by linarith only [hOutput,hζ]
    linarith only [hh,hεOutτ,hlam]
  have hlightLam := hlight.mono_tolerance (show 1 ≤ d.N k by linarith [hd.1 k]) hlamτ
  obtain ⟨wdata⟩ := hstage hd hg hκ hκ1 hρ hρ1 hd₁ hd₁1 he he1 hprofile
    Mp Dp Mf Df Djet J hDjet hjet εOut εT1 ζ lam num Nout k p a H hp ha hα' hH
    hlightLam hσlam data
  exact Or.inl (hWidthN hd rfl data.outputLarge (htemp k) hp ha hεOutτ wdata Mi Di hMi hDi)
end
end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
