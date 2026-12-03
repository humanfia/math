import Submission.Obl.br3_affine_block_law_closure_rules.DirectionCompactness
import Submission.Obl.br3_affine_block_law_closure_rules.EntropyBridge

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Filter Set Finset
open scoped Topology
open Submission.Lib.BR3Homogenization
open Submission.Obl.br3_isotropic_uniform_rate_gap

/-- Refining an observation increases its sampled surprise, with the full
pin fixed. The assertion is only used at positive original samples. -/
theorem observation_surprise_mono {Ω P C E : Type*}
    [Fintype Ω] [Fintype P] [Fintype C] [Fintype E]
    [DecidableEq P] [DecidableEq C] [DecidableEq E]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (X : Ω → P) (Y : Ω → C) (Z : Ω → E)
    (hnest : ∀ a b, Z a = Z b → Y a = Y b)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (ω : Ω) (hω : 0 < p ω) :
    FiniteObservations.surprise ρ p X Y ω ≤ FiniteObservations.surprise ρ p X Z ω := by
  classical
  have hmass := Obs.fiberMass_le_of_factor hp (fun a => (X a, Z a)) (fun a => (X a, Y a))
    (by
      intro a b hab
      exact Prod.ext (congrArg (fun v : P × E => v.1) hab)
        (hnest b a (congrArg (fun v : P × E => v.2) hab))) ω
  have hX := Obs.fiberMass_pos hp X hω
  have hXZ := Obs.fiberMass_pos hp (fun a => (X a, Z a)) hω
  have hratio := div_le_div_of_nonneg_right hmass hX.le
  have hlog := Real.log_le_log (div_pos hXZ hX) hratio
  unfold FiniteObservations.surprise Homogenization.conditionalSurprise
  rw [FiniteObservations.table_row, FiniteObservations.table_row]
  apply div_le_div_of_nonneg_right _
    (Real.log_pos ((one_lt_div hρ).mpr hρ1)).le
  simpa only [FiniteObservations.table, informationFiberMass_eq_transport] using neg_le_neg hlog

theorem directionDepth_mono {L : ℝ} (hL : 0 ≤ L) : Monotone (directionDepth L) := by
  intro d e hde
  exact Nat.floor_mono (mul_le_mul_of_nonneg_right (max_le_max hde le_rfl) hL)

theorem direction_surprise_mono {Ω P : Type*} [Fintype Ω] [Fintype P] [DecidableEq P]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (D : Ω → ProjectiveDirection) (X : Ω → P)
    {L ρ : ℝ} (hL : 0 ≤ L) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (ω : Ω) (hω : 0 < p ω) :
    Monotone (fun d => FiniteObservations.surprise ρ p X
      (fun a => ProjectiveDirection.dyadicCode (directionDepth L d) (D a)) ω) := by
  intro d e hde
  exact observation_surprise_mono p hp X _ _
    (fun a b hab => ProjectiveDirection.prefix_nested (directionDepth_mono hL hde) _ _ hab)
    hρ hρ1 ω hω

/-- Monotone finite prefixes extend rational uniform bins to every real
depth using the same limiting profile and the same selected support. -/
theorem uniform_real_bins_of_rational {Ω : ℕ → Type*} (S : ∀ n, Set (Ω n))
    (v : ∀ n, Ω n → ℝ → ℝ) (F : ℝ → ℝ) (hF : LipschitzWith 1 F)
    (hv : ∀ n ω, ω ∈ S n → Monotone (v n ω))
    (hbins : ∀ q : ℚ, ∀ η : ℝ, 0 < η →
      ∀ᶠ n in atTop, ∀ ω ∈ S n, |v n ω q - F q| ≤ η) :
    ∀ d η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ ω ∈ S n, |v n ω d - F d| ≤ η := by
  intro d η hη
  obtain ⟨q, hq, hqd⟩ := exists_rat_btwn (show d - η / 2 < d by linarith)
  obtain ⟨r, hdr, hr⟩ := exists_rat_btwn (show d < d + η / 2 by linarith)
  have hqdist : |(q : ℝ) - d| < η / 2 := by rw [abs_of_neg (sub_neg.mpr hqd)]; linarith
  have hrdist : |(r : ℝ) - d| < η / 2 := by rw [abs_of_pos (sub_pos.mpr hdr)]; linarith
  have hqF := hF.dist_le_mul (q : ℝ) d
  have hrF := hF.dist_le_mul (r : ℝ) d
  simp only [Real.dist_eq, NNReal.coe_one, one_mul] at hqF hrF
  filter_upwards [hbins q (η / 2) (half_pos hη), hbins r (η / 2) (half_pos hη)]
    with n hnq hnr
  intro ω hω
  have hqv := hv n ω hω hqd.le
  have hrv := hv n ω hω hdr.le
  obtain ⟨hqlo, hqhi⟩ := abs_le.mp (hnq ω hω)
  obtain ⟨hrlo, hrhi⟩ := abs_le.mp (hnr ω hω)
  obtain ⟨hqFlo, hqFhi⟩ := abs_le.mp hqF
  obtain ⟨hrFlo, hrFhi⟩ := abs_le.mp hrF
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Both pin profiles are extracted on one precision subsequence. -/
theorem exists_two_direction_profile_limits {Ω P : ℕ → Type*}
    [∀ n, Fintype (Ω n)] [∀ n, DecidableEq (P n)]
    (L : ℕ → ℝ) (hL : ∀ n, 1 ≤ L n) (hLlim : Tendsto L atTop atTop)
    (p : ∀ n, Ω n → ℝ) (hp : ∀ n ω, 0 ≤ p n ω) (hp1 : ∀ n, ∑ ω, p n ω = 1)
    (D : ∀ n, Ω n → ProjectiveDirection) (X : ∀ n, Fin 2 → Ω n → P n) :
    ∃ F : Fin 2 → ℝ → ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ i, LipschitzWith 1 (F i)) ∧ (∀ i, F i 0 = 0) ∧
      ∀ i d, Tendsto
        (fun n => finiteDirectionProfile (L (φ n)) (p (φ n)) (D (φ n)) (X (φ n) i) d)
        atTop (𝓝 (F i d)) := by
  obtain ⟨F₀, φ₀, hφ₀, hF₀, hz₀, hlim₀⟩ := exists_direction_profile_limit L hL hLlim
    p hp hp1 D (fun n => X n 0)
  obtain ⟨F₁, φ₁, hφ₁, hF₁, hz₁, hlim₁⟩ := exists_direction_profile_limit
    (fun n => L (φ₀ n)) (fun n => hL (φ₀ n)) (hLlim.comp hφ₀.tendsto_atTop)
    (fun n => p (φ₀ n)) (fun n => hp (φ₀ n)) (fun n => hp1 (φ₀ n))
    (fun n => D (φ₀ n)) (fun n => X (φ₀ n) 1)
  refine ⟨![F₀, F₁], φ₀ ∘ φ₁, hφ₀.comp hφ₁, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hF₀
    · exact hF₁
  · intro i
    fin_cases i
    · exact hz₀
    · exact hz₁
  · intro i d
    fin_cases i
    · exact (hlim₀.tendstoLocallyUniformlyOn.tendsto_at (mem_univ d)).comp hφ₁.tendsto_atTop
    · exact hlim₁.tendstoLocallyUniformlyOn.tendsto_at (mem_univ d)

end Submission.Obl.br3_affine_block_law_closure_rules
