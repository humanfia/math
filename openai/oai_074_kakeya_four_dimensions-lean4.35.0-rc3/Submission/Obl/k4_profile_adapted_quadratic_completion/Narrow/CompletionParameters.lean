import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.ShadedPlankFamily
import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.SparseComparison
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.S2Envelope

/-! Choose the fine averaging exponent before T1's returned duration loss. -/
namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
open MeasureTheory Set
open Submission.Lib.K4ChartLifting (Trajectory)
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
  (OriginalPath AtlasData Incidence)
noncomputable section
set_option autoImplicit false

theorem completion_loss_choice {εOut gain : ℝ} (hε : 0 < εOut) (hg : 0 < gain)
    (MD cost : ℕ) :
    ∃ ζ εT1 : ℝ, 0 < ζ ∧ ζ ≤ εOut / 100 ∧ ζ ≤ gain / 1000 ∧
      0 < εT1 ∧ εT1 ≤ 1 ∧ (MD : ℝ) * εT1 ≤ ζ ∧
      ∀ η : ℝ, 0 < η → ∃ lam : ℝ, 0 < lam ∧ lam ≤ 1 / 100 ∧
        lam ≤ gain / 1000 ∧ 6 * lam ≤ η ∧
        (cost : ℝ) * lam ≤ gain / 1000 ∧
        100 * lam + 2 * ζ ≤ εOut / 4 ∧
        2 * (gain / 1000) + 33 * lam + ζ < gain / 4 := by
  let ζ := min (εOut / 100) (gain / 1000)
  have hζ : 0 < ζ := lt_min (by positivity) (by positivity)
  let εT1 := min 1 (ζ / ((MD : ℝ) + 1))
  have hMD : 0 < (MD : ℝ) + 1 := by positivity
  have heT1 : 0 < εT1 := lt_min zero_lt_one (div_pos hζ hMD)
  have hεratio : εT1 ≤ ζ / ((MD : ℝ) + 1) := min_le_right _ _
  have hmesh : (MD : ℝ) * εT1 ≤ ζ := by
    have hh := (le_div_iff₀ hMD).mp hεratio
    nlinarith only [hh,heT1]
  refine ⟨ζ,εT1,hζ,min_le_left _ _,min_le_right _ _,heT1,min_le_left _ _,hmesh,?_⟩
  intro η hη
  let lam := min (1 / 100) (min (gain / (1000 * ((cost : ℝ) + 1)))
    (min (η / 6) (εOut / 1000)))
  have hcost1 : 0 < (cost : ℝ) + 1 := by positivity
  have hlam : 0 < lam := lt_min (by norm_num)
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hl1 : lam ≤ 1 / 100 := min_le_left _ _
  have hlcost : lam ≤ gain / (1000 * ((cost : ℝ) + 1)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hlη : lam ≤ η / 6 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hlε : lam ≤ εOut / 1000 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hc := (le_div_iff₀ (by positivity : 0 < 1000 * ((cost : ℝ) + 1))).mp hlcost
  have hlcostg : (cost : ℝ) * lam ≤ gain / 1000 := by nlinarith only [hc,hlam]
  have hlg : lam ≤ gain / 1000 := by
    have hcost0 : 0 ≤ (cost : ℝ) := Nat.cast_nonneg _
    nlinarith only [hc,hlam,hcost0]
  have hζε : ζ ≤ εOut / 100 := min_le_left _ _
  have hζg : ζ ≤ gain / 1000 := min_le_right _ _
  refine ⟨lam,hlam,hl1,hlg,by linarith,hlcostg,by linarith,?_⟩
  linarith

theorem integer_fine_mesh_upper {N : ℝ} (hN : 2 ≤ N) (h : ℕ) :
    ((⌈N⌉₊ ^ h : ℕ) : ℝ) ≤ N ^ (2 * h) := by
  have hN0 : 0 ≤ N := by linarith
  have hceil : (⌈N⌉₊ : ℝ) ≤ N ^ 2 := by
    have hc := (Nat.ceil_lt_add_one hN0).le
    nlinarith only [hc,hN]
  rw [Nat.cast_pow,pow_mul]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hceil h

theorem fine_mesh_power_cost {N ζ ε : ℝ} {D MD : ℕ}
    (hN : 1 ≤ N) (hD : 0 < D) (hε : 0 ≤ ε)
    (hmesh : (D : ℝ) ≤ N ^ MD) (hcost : (MD : ℝ) * ε ≤ ζ) :
    (D : ℝ) ^ ε ≤ N ^ ζ := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  calc _ ≤ (N ^ MD) ^ ε := Real.rpow_le_rpow (by positivity) hmesh hε
       _ = N ^ ((MD : ℝ) * ε) := by rw [← Real.rpow_natCast N MD,← Real.rpow_mul hN0.le]
       _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN hcost

theorem fine_mesh_duration {N η lam : ℝ} {D : ℕ}
    (hN : 0 < N) (hη : 0 ≤ η) (hmesh : N ≤ (D : ℝ)) (hsmall : 6 * lam ≤ η)
    (hN1 : 1 ≤ N) :
    (D : ℝ) ^ (-η) ≤ ((N ^ lam) ^ 6)⁻¹ := by
  have hh : (D : ℝ) ^ (-η) ≤ N ^ (-η) :=
    Real.rpow_le_rpow_of_nonpos hN hmesh (by linarith)
  apply hh.trans
  rw [subpower_inverse_pow hN lam 6]
  norm_num only [Nat.cast_ofNat]
  exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)

theorem class_density_format_floor {N L d₁ δ₀ f0 fclass rc prep : ℝ}
    (hN : 1 ≤ N) (hL : 0 ≤ L) (hd : 0 ≤ d₁) (hd1 : d₁ ≤ 1)
    (hδ : δ₀ ≤ 1) (hrc : 0 ≤ rc) (hrcL : rc ≤ L) (hp : prep ≤ 1)
    (hprofile : |fclass - f0 - d₁ * rc| ≤ δ₀ * L) :
    (N ^ ⌈max (f0 + 2 * L + 1) 0⌉₊)⁻¹ ≤ N ^ (-fclass - prep) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hδL : δ₀ * L ≤ L := mul_le_of_le_one_left hL hδ
  have hdrc : d₁ * rc ≤ L := (mul_le_of_le_one_left hrc hd1).trans hrcL
  have hprof := (abs_le.mp hprofile).2
  have hf : fclass + prep ≤ f0 + 2 * L + 1 := by linarith only [hδL,hdrc,hprof,hp]
  have hceil : fclass + prep ≤ (⌈max (f0 + 2 * L + 1) 0⌉₊ : ℝ) :=
    hf.trans ((le_max_left _ _).trans (Nat.le_ceil _))
  rw [← Real.rpow_natCast,← Real.rpow_neg hN0.le]
  exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)

/-- Only the slack inequality of a path depends on its ambient tolerance. -/
theorem path_valid_mono_exponent {W m Mp Dp : ℕ} {p : OriginalPath W}
    {N L κ₁ δ₀ σ σ' ell : ℝ} {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {Ev : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid ell N L ω ν Ev B f κ₁ m s δ₀ Mp Dp σ)
    (hN : 1 ≤ N) (hσ : σ ≤ σ') :
    p.Valid ell N L ω ν Ev B f κ₁ m s δ₀ Mp Dp σ' :=
  ⟨hp.1,hp.2.1.trans (Real.rpow_le_rpow_of_exponent_le hN hσ),hp.2.2⟩
end
end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
