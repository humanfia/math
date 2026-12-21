import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.GlobalWindowCount
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.WindowDepth

/-!
Uniform SAME-amplitude band count on one actual coarse cell. The depth is
chosen internally from the fixed prepared grid; large windows automatically
use the actual world polynomial at depth zero. References are full original
marked references, completed before the final class selection.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open scoped ENNReal BigOperators
open Submission.Obl.k4_uncapped_native_capping.UWE (coarseDepthGrid)

noncomputable section

theorem actual_original_uniform_amplitude_band_count {d : ProblemData} {S η : ℝ}
    (hd : d.Valid S η) (k : ℕ) (w : Fin (d.W k))
    {m Mp Dp : ℕ} {p : OriginalPath (d.W k)} {κ₁ δ₀ σ : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f
      κ₁ m s δ₀ Mp Dp σ)
    {d₁ : ℝ} (hd₁ : 0 ≤ d₁)
    (hlinear : ∀ r, 0 ≤ r → r ≤ d.L → |d.f r - d.f 0 - d₁ * r| ≤ δ₀ * d.L)
    (parent : Fin p.C) (j : ℕ) (hj : j < m) (hrL : p.r j ≤ d.L)
    (D : ℕ) (hD : 1 ≤ D)
    (hclock : (D : ℝ) * ((2 : ℝ) ^ p.T j)⁻¹ = originalClockLength p parent)
    (code : Fin 3 → ℤ) {K : ℝ} (hK : 0 ≤ K)
    {γ pad ε : ℝ} (hγ : 0 ≤ γ) (hpad : 0 ≤ pad) (hε : 0 < ε)
    (hround : 2 ≤ d.N k ^ pad) (τ : ℝ)
    (ρ : Measure Incidence)
    (hρ : ρ ≤ ENNReal.ofReal (d.ω k w) • d.incidenceMeasure k w)
    (Q : Finset (Fin p.C)) (events : Fin p.C → Set Incidence)
    (hlevel : ∀ b ∈ Q, p.lev b = j) (hworld : ∀ b ∈ Q, p.world b = w)
    (hevents : ∀ b ∈ Q, MeasurableSet (events b))
    (hsub : ∀ b ∈ Q, events b ⊆ p.counted b)
    (hanchors : ∀ b ∈ Q, ∃ z ∈ p.packet b, z.1 ∈ p.assigned parent ∧
      ‖planarVelocity z.1‖ ≤ K ∧ ∀ i : Fin 3,
        ⌊(D : ℝ) * (originalPlankFrame p parent).obsBase (basePoint z) i⌋ = code i)
    {θ : ℝ} (hθ : 0 < θ) (hω : 0 < d.ω k w)
    (hfloor : ∀ b ∈ Q, ENNReal.ofReal θ *
      originalReference p (d.ω k) (d.ν k) b ≤ ρ (events b))
    (center : Base → ℝ) (hcenter : Measurable center)
    (hwindow : ∀ b ∈ Q, ∀ z ∈ events b,
      |d.B k w * point z.1 z.2 3 - center (basePoint z)| ≤ delta (d.N k) (p.r j) * d.N k ^ γ)
    (hpure : ∀ r ∈ coarseDepthGrid d.L ε,
      ∀ᵐ z ∂ρ.restrict (⋃ b ∈ Q, events b),
        d.g k w r (observation (d.B k w) (delta (d.N k) r) z) ≤
          ENNReal.ofReal (d.N k ^ (-d.f r + τ))) :
    (Q.card : ℝ) ≤
      (64 * p.κ ^ 2 * (d.K k) ^ 2 * originalCoarseCellVolumeFactor (d.N k) δ₀ d.L p.κ K / θ) *
        d.N k ^ (d₁ * γ + τ + 4 * δ₀ * d.L + d₁ * (pad + ε)) := by
  have hN : 1 ≤ d.N k := (by norm_num : (1 : ℝ) ≤ 2).trans (hd.1 k)
  have hN0 : 0 < d.N k := zero_lt_one.trans_le hN
  have hr0 : 0 ≤ p.r j := (hp.level_bounds j hj).2.1.le
  have hC : 0 ≤ originalCoarseCellVolumeFactor (d.N k) δ₀ d.L p.κ K := by
    dsimp [originalCoarseCellVolumeFactor, originalCoarseCellRadius]
    positivity
  have hcoef : 0 ≤ 3 * p.κ ^ 2 * originalCoarseCellVolumeFactor (d.N k) δ₀ d.L p.κ K / θ := by positivity
  have hcoef' : 0 ≤ 64 * p.κ ^ 2 * (d.K k) ^ 2 *
      originalCoarseCellVolumeFactor (d.N k) δ₀ d.L p.κ K / θ := by positivity
  have hK1 : 1 ≤ d.K k := hd.2.2.1.1 k
  rcases coarse_window_depth_choice hN hr0 hrL hγ hpad hε hround with hgrid | hlarge
  · obtain ⟨r₀, hmem, hr₀0, hr₀r, hgap, hwidth⟩ := hgrid
    have hr₀L := hr₀r.trans hrL
    have hcount := actual_original_coarse_cell_window_cardinality hd k w hp
      parent j D hD hclock code hK hr₀0 hr₀L τ ρ hρ Q events hlevel hworld hevents hsub hanchors
      hθ hω hfloor center hcenter (fun b hb z hz => (hwindow b hb z hz).trans hwidth)
      (hpure r₀ hmem)
    have hpower := coarse_window_profile_power (τ := τ) hN hd₁ hlinear hr0 hrL hr₀0 hr₀L hgap.le
    apply hcount.trans
    apply (mul_le_mul_of_nonneg_left hpower hcoef).trans
    apply mul_le_mul_of_nonneg_right ?_ (by positivity)
    apply div_le_div_of_nonneg_right ?_ hθ.le
    have hm : 3 ≤ 64 * (d.K k) ^ 2 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg p.κ) hC]
  · obtain ⟨r₀, hmem, hr₀0, _⟩ :=
      Submission.Obl.k4_uncapped_native_capping.UWE.exists_coarseDepthGrid hε le_rfl hd.2.2.2.1.le
    have hnonneg := (Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid_bounds
      hd.2.2.2.1.le hε hmem).1
    have hr₀eq : r₀ = 0 := le_antisymm hr₀0 hnonneg
    have hzero : 0 ∈ coarseDepthGrid d.L ε := hr₀eq ▸ hmem
    have hδ : delta (d.N k) 0 = 1 := by
      simp [delta, Submission.Obl.k4_quadratic_finite_greedy_cover.δ]
    have hpure0 : ∀ᵐ z ∂ρ.restrict (⋃ b ∈ Q, events b),
        d.g k w 0 (observation (d.B k w) 1 z) ≤
          ENNReal.ofReal (d.N k ^ (-d.f 0 + τ)) := by simpa only [hδ] using hpure 0 hzero
    have hcount := actual_original_coarse_cell_zero_depth_cardinality hd k w hp
      parent j D hD hclock code hK τ ρ hρ Q events hlevel hworld hevents hsub hanchors hθ hω hfloor hpure0
    have hpower := zero_window_profile_power (τ := τ) hN hd.2.2.2.1.le hd₁ hlinear hr0 hrL hlarge.le
    apply hcount.trans
    apply mul_le_mul_of_nonneg_left (hpower.trans ?_) hcoef'
    apply Real.rpow_le_rpow_of_exponent_le hN
    nlinarith

end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
