-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/UniformFullProfilePrefixInformation.lean; existing attribution follows.
import Submission.Obl.br3_ren_wang.WeightedChart.CountError
import Submission.Obl.br3_ren_wang.WeightedChart.FullProfilePrefixInformation

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
open MI SupercriticalChart.Chart
open scoped Classical

/-- An actual original source supplies ONE mildly dominated old law
with the full ball/tube gain at an intermediate ORIGINAL point prefix.
The requested domination exponent and error precede both grids. -/
theorem uniform_full_profile_prefix_information_small_error {γ sH sC β ε ℓ ζ : ℝ}
    (hγ : 0 < γ) (hsH : 0 < sH) (hsH1 : sH < 1)
    (hsC : 0 < sC) (hsC1 : sC < 1) (hβ : 0 < β) (hβ1 : β < 1)
    (hbase : Supercritical.GlobalRate γ) (hend : EndpointFamily)
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hζ : 0 < ζ) :
    ∃ (η : ℝ) (J : ℕ), 0 < η ∧ 0 < J ∧
      ∀ N : ℕ, 0 < N → ∃ Δ : ℝ, 0 < Δ ∧
      ∀ ρ σ : ℝ, 0 < ρ → ρ < Δ → ρ < 1 → 0 < σ → ρ / 4 ≤ σ → σ ≤ ρ ^ ℓ →
      ∃ v : ℕ, mesh J v ≤ (8 * σ) / 4 ∧ (8 * σ) / 4 < mesh J (v - 1) ∧
      ∀ n : ℕ, mesh N n ≤ ρ / 4 →
      ∀ (s₀ d : ℝ) (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      0 ≤ s₀ → s₀ ≤ 1 → d ≤ 2 → Supercritical.Source ρ η s₀ d N n P m T →
      ∀ (_ : Nonempty (IΩ P T)) (a₀ k qL t : ℕ),
      qL ≤ n → ρ ≤ mesh N qL → a₀ + k ≤ qL →
      ρ / (4 * twidth N a₀ k) ≤ σ → ρ ≤ twidth N a₀ k → t ≤ v → 8 * σ ≤ mesh J t →
      mesh N qL ≤ twidth N a₀ k * mesh J t →
      (∀ x ∈ P, ∀ j ≤ a₀,
        (((T x).image (blockGrid N 0)).card : ℝ) ≤
          ρ ^ (-η) * (mesh N j) ^ sH * ((T x).image (blockGrid N j)).card) →
      (∀ x ∈ P, ∀ j ≤ k,
        (((T x).image (blockGrid N 0)).card : ℝ) ≤
          ρ ^ (-η) * (mesh N j) ^ sC * ((T x).image (blockGrid N j)).card) →
      (∀ x ∈ P, ∀ u : ℕ, k ≤ u → a₀ + u ≤ qL →
        (((T x).image (blockGrid N k)).card : ℝ) ≤
          ρ ^ (-η) * (mesh N (u - k)) ^ β * ((T x).image (blockGrid N u)).card) →
      let H := fun j => Real.log (((P.image (blockGrid N (chartParentLevel N a₀ k qL J j))).card : ℝ)) -
        Real.log (((P.image (blockGrid N a₀)).card : ℝ)) +
        originalWindowProfile N P (sC / 2 - γ) (chartParentLevel N a₀ k qL J j) k
      ∃ q : IΩ P T → ℝ, (∀ ω, 0 ≤ q ω) ∧ (∑ ω, q ω = 1) ∧
        (∀ ω, q ω ≤ ρ ^ (-ζ) * unif P m) ∧
        originalWindowProfile N P (sH / 2 - γ) 0 a₀ +
          inheritedWindowProfile J H (β / 2 - γ) 0 t - ε * Real.log (1 / ρ) ≤
            mutualInformation (tableMeasure q) (lineLab P T) (cLab N qL P T) := by
  have heps : 0 < ε / 20 := by positivity
  obtain ⟨η₀, ζH, ηF, hη₀, hζH, hηF, hfamily⟩ :=
    uniform_full_profile_prefix_information hγ hsH hsH1 hsC hsC1 hβ hβ1 hbase hend heps heps heps heps
  let θ : ℝ := 1 / (32 * (⌊10 / (ε / 20)⌋₊ + 1 : ℕ))
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  let u := min 1 (min (ζH / 100) (min (ηF / 100) (min (ε / 1000) (ζ / 100))))
  have hu : 0 < u := by dsimp only [u]; positivity
  have hu1 : u ≤ 1 := min_le_left _ _
  have huζ : u ≤ ζH / 100 := (min_le_right _ _).trans (min_le_left _ _)
  have huF : u ≤ ηF / 100 := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have huε : u ≤ ε / 1000 := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have huζcap : u ≤ ζ / 100 := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let χ₀ := ℓ * ηF / 16
  have hχ₀ : 0 < χ₀ := by dsimp only [χ₀]; positivity
  have hC : 0 < 5 / ℓ := by positivity
  obtain ⟨J, hJ, hchoice⟩ := hfamily (5 / ℓ) u u ℓ χ₀ χ₀ (ηF / 4)
    hC hu hu1 hu hℓ hχ₀.le hχ₀ (by positivity)
    (by
      have hh : ℓ * (5 / ℓ) = 5 := by field_simp
      exact hh.ge)
    (by linarith only [huζ, hζH])
    (by dsimp only [χ₀]; nlinarith only [mul_pos hℓ hηF])
    (by linarith only [huF, hηF])
  obtain ⟨Ddensity, hDdensity, hdensity⟩ := exists_original_count_budgets
    (ζ := 1) (χ := 1) (κ := u) (ℓ := ℓ) (a := u + 2 * u) (ζ₀ := ζ) (θ := θ)
    (by norm_num) (by norm_num) hu hℓ (by positivity)
    (by linarith only [huζcap, hζ]) hθ
  obtain ⟨Derror, hDerror, _, herror⟩ := exists_full_profile_count_error
    (εH := ε / 20) (εP := ε / 20) (εF := ε / 20) (εbin := ε / 20) (θ := θ / 567)
    (a := u + 2 * u) (ε := ε) (by positivity) heps.le (by positivity)
    (by linarith only [huε, hε])
  let η := min η₀ χ₀
  have hη : 0 < η := lt_min hη₀ hχ₀
  have hη₀' : η ≤ η₀ := min_le_left _ _
  have hηχ₀ : η ≤ χ₀ := min_le_right _ _
  refine ⟨η, J, hη, hJ, ?_⟩
  intro N hN
  obtain ⟨Δ, hΔ, hcount⟩ := hchoice N hN
  refine ⟨min Δ (min Derror Ddensity), lt_min hΔ (lt_min hDerror hDdensity), ?_⟩
  intro ρ σ hρ hρΔ hρ1 hσ hσlow hσhigh
  have hρΔ₀ := hρΔ.trans_le (min_le_left _ _)
  have hρError := hρΔ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hρDensity := hρΔ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨v, hmesh, hprev, hsource⟩ := hcount ρ σ hρ hρΔ₀ hρ1 hσ hσlow hσhigh
  refine ⟨v, hmesh, hprev, ?_⟩
  intro n hscale s₀ d P m T hs₀ hs₀1 hd src hΩ a₀ k qL t hqn hρq hlength
    hchart hwidth ht hδt hprefixFit hhead hcoarse htail
  haveI := hΩ
  have htol₀ : ρ ^ (-η) ≤ ρ ^ (-η₀) :=
    Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith only [hη₀'])
  have htolTail : ρ ^ (-η) ≤ ρ ^ (-χ₀) :=
    Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith only [hηχ₀])
  have hhead₀ : ∀ x ∈ P, ∀ j ≤ a₀,
      (((T x).image (blockGrid N 0)).card : ℝ) ≤
        ρ ^ (-η₀) * (mesh N j) ^ sH * ((T x).image (blockGrid N j)).card := by
    intro x hx j hj
    exact (hhead x hx j hj).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right htol₀ (Real.rpow_nonneg (mesh_pos N j).le _)) (Nat.cast_nonneg _))
  have hcoarse₀ : ∀ x ∈ P, ∀ j ≤ k,
      (((T x).image (blockGrid N 0)).card : ℝ) ≤
        ρ ^ (-η₀) * (mesh N j) ^ sC * ((T x).image (blockGrid N j)).card := by
    intro x hx j hj
    exact (hcoarse x hx j hj).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right htol₀ (Real.rpow_nonneg (mesh_pos N j).le _)) (Nat.cast_nonneg _))
  have htail₀ : ∀ x ∈ P, ∀ j : ℕ, k ≤ j → a₀ + j ≤ qL →
      (((T x).image (blockGrid N k)).card : ℝ) ≤
        ρ ^ (-χ₀) * (mesh N (j - k)) ^ β * ((T x).image (blockGrid N j)).card := by
    intro x hx j hkj hjn
    exact (htail x hx j hkj hjn).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right htolTail (Real.rpow_nonneg (mesh_pos N (j - k)).le _)) (Nat.cast_nonneg _))
  have hraw := hsource n hscale s₀ d P m T hs₀ hs₀1 hd (src.mono_eta hρ hρ1.le hη₀') hΩ
    a₀ k qL t hqn hρq hlength hchart hwidth ht hδt hprefixFit hhead₀ hcoarse₀ htail₀
  obtain ⟨q, hq, hq1, hqdom, hinfo⟩ := hraw
  have hDens := (hdensity ρ σ hρ hρDensity hρ1 hσ hσlow hσhigh).2.2.1
  have hKpos : 0 < σ ^ (-(u + 2 * u)) / θ := by positivity
  have hKone : (1 : ℝ) ≤ σ ^ (-(u + 2 * u)) / θ := by
    calc
      _ = ∑ ω, q ω := hq1.symm
      _ ≤ ∑ ω : IΩ P T, (σ ^ (-(u + 2 * u)) / θ) * unif P m :=
        sum_le_sum (fun ω _ => hqdom ω)
      _ = σ ^ (-(u + 2 * u)) / θ := by
        rw [← mul_sum, sum_unif src.cfg.1 src.cfg.2.2.2.2.1
          (fun x hx => (src.cfg.2.2.2.2.2 x hx).1), mul_one]
  refine ⟨q, hq, hq1, ?_, ?_⟩
  · intro ω
    exact (hqdom ω).trans (mul_le_mul_of_nonneg_right hDens
      (unif_pos src.cfg.1 src.cfg.2.2.2.2.1).le)
  · have herr := herror ρ σ hρ hρError hσ hσlow
    have heq : σ ^ (-(u + 2 * u)) / (θ / 567) =
        (σ ^ (-(u + 2 * u)) / θ) * 567 := by field_simp
    rw [heq, Real.log_mul hKpos.ne' (by norm_num : (567 : ℝ) ≠ 0)] at herr
    have hlogK := Real.log_nonneg hKone
    have hlog567 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 567)
    dsimp only [θ] at herr hlogK
    linarith only [hinfo, herr, hlogK, hlog567]

end Submission.Obl.br3_ren_wang.WeightedChart
